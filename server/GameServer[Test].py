#!/usr/bin/env python3

# Overview
# A standalone server implementation for handling HCR2 client
# connections, protocol communication, game sessions, and
# player data persistence.
#
# Features
# Client connection and session handling
# Game protocol message processing
# TLS and plain TCP connection support
# Persistent player data storage
# Configurable server region and time offset
# Automatic TLS certificate generation
# Customizable host and port settings
#
# Stability
# This project is experimental and remains under active development.
# Some features may be incomplete, and compatibility is not guaranteed.
#
# Credits
# Original development and implementation by fmmouse.
# Discord: @fmmouss
# Telegram: t.me/fmmouse
#
# Disclaimer
# This is an unofficial community project and is not affiliated with
# or endorsed by Fingersoft.

from __future__ import annotations

import argparse
import asyncio
import base64
import datetime
import json
import logging
import os
import secrets
import shutil
import ssl
import struct
import subprocess
import time
from typing import Any, Dict, List, Optional, Tuple

logging.basicConfig(level=logging.INFO, format="%(asctime)s [%(levelname)s] %(message)s")
log = logging.getLogger("hcr2_gameserver")

MAX_FRAME = 16 * 1024 * 1024
IDLE_TIMEOUT = 3600.0

F_TYPE, F_RESP, F_NUM, F_SESSION = 1, 2, 3, 4
F_PLAYER_ID, F_PLATFORM = 6, 7
F_GAME_PARAMS = 19
F_FLAG = 29
F_GAME_STATUS = 50
F_HANDSHAKE_RESP = 52
HANDSHAKE_OK = 3

MSG_HANDSHAKE = 0
MSG_GAME_PARAMS = 11
MSG_FLAG = 20
MSG_STORE_GAME_STATUS = 39
MSG_REQ_GAME_STATUS = 40
MSG_GET_TIME = 55


def _varint(v: int) -> bytes:
    v &= 0xFFFFFFFFFFFFFFFF
    out = bytearray()
    while True:
        b = v & 0x7F
        v >>= 7
        if v:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)


def _read_varint(buf: bytes, pos: int) -> Tuple[int, int]:
    val = shift = 0
    while pos < len(buf):
        b = buf[pos]
        pos += 1
        val |= (b & 0x7F) << shift
        if not (b & 0x80):
            return val, pos
        shift += 7
    raise ValueError("truncated varint")


def pb_varint(fid: int, v: int) -> bytes:
    return _varint((fid << 3) | 0) + _varint(v)


def pb_bytes(fid: int, data: bytes) -> bytes:
    return _varint((fid << 3) | 2) + _varint(len(data)) + data


def pb_str(fid: int, s: str) -> bytes:
    return pb_bytes(fid, s.encode("utf-8"))


def decode_fields(buf: bytes) -> Dict[int, List[Tuple[int, Any]]]:
    fields: Dict[int, List[Tuple[int, Any]]] = {}
    pos, n = 0, len(buf)
    while pos < n:
        tag, pos = _read_varint(buf, pos)
        fid, wt = tag >> 3, tag & 7
        if fid == 0:
            raise ValueError("field 0")
        if wt == 0:
            val, pos = _read_varint(buf, pos)
        elif wt == 1:
            if pos + 8 > n:
                raise ValueError("truncated 64-bit")
            val = buf[pos:pos + 8]
            pos += 8
        elif wt == 2:
            ln, pos = _read_varint(buf, pos)
            if pos + ln > n:
                raise ValueError("truncated bytes")
            val = buf[pos:pos + ln]
            pos += ln
        elif wt == 5:
            if pos + 4 > n:
                raise ValueError("truncated 32-bit")
            val = buf[pos:pos + 4]
            pos += 4
        else:
            raise ValueError(f"unsupported wire type {wt}")
        fields.setdefault(fid, []).append((wt, val))
    return fields


def get_int(fields: Dict[int, List[Tuple[int, Any]]], fid: int, default: int = 0) -> int:
    for wt, v in fields.get(fid, ()):
        if wt == 0:
            return int(v)
    return default


def get_bytes(fields: Dict[int, List[Tuple[int, Any]]], fid: int) -> bytes:
    for wt, v in fields.get(fid, ()):
        if wt == 2:
            return bytes(v)
    return b""


def get_str(fields: Dict[int, List[Tuple[int, Any]]], fid: int) -> str:
    b = get_bytes(fields, fid)
    return b.decode("utf-8", "replace") if b else ""


class JsonStore:
    def __init__(self, path: Optional[str]) -> None:
        self.path = path
        self.players: Dict[str, Dict[str, str]] = {}
        if path and os.path.exists(path):
            try:
                with open(path, "r", encoding="utf-8") as f:
                    data = json.load(f)
                if isinstance(data, dict) and isinstance(data.get("players"), dict):
                    self.players = data["players"]
            except Exception as exc:
                log.warning("Could not load %s (%s); starting fresh", path, exc)

    def _flush(self) -> None:
        if not self.path:
            return
        tmp = f"{self.path}.tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump({"players": self.players}, f, indent=2)
        os.replace(tmp, self.path)

    def get_flag(self, pid: str, default_flag: str) -> str:
        return self.players.get(pid, {}).get("flag") or default_flag

    def get_game_status(self, pid: str) -> bytes:
        b64 = self.players.get(pid, {}).get("game_status_b64")
        return base64.b64decode(b64) if b64 else b""

    def save_game_status(self, pid: str, blob: bytes) -> None:
        if not pid:
            return
        entry = self.players.setdefault(pid, {})
        entry["game_status_b64"] = base64.b64encode(blob).decode("ascii")
        self._flush()


class HCR2GameServer:
    def __init__(self, store: JsonStore, default_flag: str = "us", time_offset: int = 5) -> None:
        self.store = store
        self.default_flag = default_flag
        self.time_offset = time_offset
        # AppDelegate::serverTimeReceived sets offline (AppDelegate+0x23b = 0) whenever
        # serverTime <= mLastServerTimeReceived. Keep serverTime strictly monotonic.
        self._last_server_time = 0

    def next_server_time(self) -> int:
        now = int(time.time()) + self.time_offset
        if now <= self._last_server_time:
            now = self._last_server_time + 1
        self._last_server_time = now
        return now

    def handle_message(self, peer: str, raw: bytes, sess: int, pid: str) -> Tuple[bytes, int, str]:
        f = decode_fields(raw)
        mtype = get_int(f, F_TYPE)
        mnum = get_int(f, F_NUM)
        pid = get_str(f, F_PLAYER_ID) or pid
        sess = get_int(f, F_SESSION) or sess

        code = 1
        extra = b""

        if mtype == MSG_HANDSHAKE:
            if sess == 0:
                sess = secrets.randbits(62) | 1
            srv_time = self.next_server_time()
            gp = pb_varint(1, srv_time)
            extra = pb_varint(F_HANDSHAKE_RESP, HANDSHAKE_OK) + pb_bytes(F_GAME_PARAMS, gp)
            log.info("Handshake OK player=%s session=%d serverTime=%d", pid or "-", sess, srv_time)
        elif mtype in (MSG_GAME_PARAMS, MSG_GET_TIME):
            srv_time = self.next_server_time()
            extra = pb_bytes(F_GAME_PARAMS, pb_varint(1, srv_time))
            log.debug("Msg type=%d num=%d serverTime=%d", mtype, mnum, srv_time)
        elif mtype == MSG_FLAG:
            extra = pb_str(F_FLAG, self.store.get_flag(pid, self.default_flag))
        elif mtype == MSG_STORE_GAME_STATUS:
            blob = get_bytes(f, F_GAME_STATUS)
            if blob:
                try:
                    gs_pid = get_str(decode_fields(blob), 1)
                    if gs_pid:
                        pid = gs_pid
                except Exception:
                    pass
                self.store.save_game_status(pid, blob)
                extra = pb_bytes(F_GAME_STATUS, blob)
            else:
                code = 0
        elif mtype == MSG_REQ_GAME_STATUS:
            blob = self.store.get_game_status(pid)
            if blob:
                extra = pb_bytes(F_GAME_STATUS, blob)

        resp = (
            pb_varint(F_TYPE, mtype)
            + pb_varint(F_RESP, code)
            + pb_varint(F_NUM, mnum)
            + pb_varint(F_SESSION, sess)
            + extra
        )
        return resp, sess, pid

    async def handle_client(self, reader: Any, writer: Any) -> None:
        peer = str(writer.get_extra_info("peername"))
        log.info("Connected: %s", peer)
        sess, pid, msgs = 0, "", 0
        try:
            while True:
                hdr = await asyncio.wait_for(reader.readexactly(4), IDLE_TIMEOUT)
                (length,) = struct.unpack(">I", hdr)
                if length == 0 or length > MAX_FRAME:
                    break
                payload = await asyncio.wait_for(reader.readexactly(length), IDLE_TIMEOUT)
                resp, sess, pid = self.handle_message(peer, payload, sess, pid)
                msgs += 1
                writer.write(struct.pack(">I", len(resp)) + resp)
                await writer.drain()
        except (asyncio.IncompleteReadError, asyncio.TimeoutError, ConnectionError):
            if msgs == 0:
                log.warning(
                    "Client %s closed before handshake — in HCR2_ServerChanger_1.77.2.lua, turn ON 'TLS pin check bypass'",
                    peer,
                )
        except ssl.SSLError as exc:
            log.warning("TLS error from %s (%s) - ensure TLS pin check bypass is enabled in Lua", peer, exc)
        except Exception as exc:
            log.warning("Client %s error: %s", peer, exc)
        finally:
            log.info("Disconnected: %s", peer)
            writer.close()


class _PrefixedReader:
    def __init__(self, prefix: bytes, reader: asyncio.StreamReader) -> None:
        self._buf = bytearray(prefix)
        self._r = reader

    async def readexactly(self, n: int) -> bytes:
        if len(self._buf) >= n:
            out = bytes(self._buf[:n])
            del self._buf[:n]
            return out
        need = n - len(self._buf)
        rest = await self._r.readexactly(need)
        out = bytes(self._buf) + rest
        self._buf.clear()
        return out


class _BioTLSStream:
    def __init__(self, reader: asyncio.StreamReader, writer: asyncio.StreamWriter,
                 ctx: ssl.SSLContext, initial: bytes) -> None:
        self._r, self._w = reader, writer
        self._in_bio, self._out_bio = ssl.MemoryBIO(), ssl.MemoryBIO()
        self._ssl = ctx.wrap_bio(self._in_bio, self._out_bio, server_side=True)
        self._in_bio.write(initial)
        self._plain = bytearray()

    async def handshake(self) -> None:
        while True:
            try:
                self._ssl.do_handshake()
                break
            except ssl.SSLWantReadError:
                out = self._out_bio.read()
                if out:
                    self._w.write(out)
                    await self._w.drain()
                chunk = await asyncio.wait_for(self._r.read(16384), 15.0)
                if not chunk:
                    raise ConnectionError("EOF during TLS handshake")
                self._in_bio.write(chunk)
        out = self._out_bio.read()
        if out:
            self._w.write(out)
            await self._w.drain()

    async def readexactly(self, n: int) -> bytes:
        while len(self._plain) < n:
            try:
                dec = self._ssl.read(max(4096, n - len(self._plain)))
                if not dec:
                    raise asyncio.IncompleteReadError(bytes(self._plain), n)
                self._plain.extend(dec)
            except ssl.SSLWantReadError:
                out = self._out_bio.read()
                if out:
                    self._w.write(out)
                    await self._w.drain()
                chunk = await self._r.read(16384)
                if not chunk:
                    raise asyncio.IncompleteReadError(bytes(self._plain), n)
                self._in_bio.write(chunk)
        out = bytes(self._plain[:n])
        del self._plain[:n]
        return out

    def write(self, data: bytes) -> None:
        view = memoryview(data)
        off = 0
        while off < len(view):
            off += self._ssl.write(view[off:])
            out = self._out_bio.read()
            if out:
                self._w.write(out)

    async def drain(self) -> None:
        out = self._out_bio.read()
        if out:
            self._w.write(out)
        await self._w.drain()

    def get_extra_info(self, name: str, default: Any = None) -> Any:
        return self._w.get_extra_info(name, default)

    def close(self) -> None:
        self._w.close()


async def start_server_auto(srv: HCR2GameServer, host: str, port: int,
                            ctx: Optional[ssl.SSLContext]) -> asyncio.AbstractServer:
    if ctx is None:
        return await asyncio.start_server(srv.handle_client, host, port)

    async def _dispatch(reader: asyncio.StreamReader, writer: asyncio.StreamWriter) -> None:
        peer = str(writer.get_extra_info("peername"))
        try:
            first = await asyncio.wait_for(reader.readexactly(1), 15.0)
        except Exception:
            writer.close()
            return
        if first == b"\x16":
            tls = _BioTLSStream(reader, writer, ctx, first)
            try:
                await tls.handshake()
            except Exception as exc:
                log.warning("TLS handshake failed from %s (%s) - enable TLS pin bypass in Lua", peer, exc)
                writer.close()
                return
            await srv.handle_client(tls, tls)
        else:
            await srv.handle_client(_PrefixedReader(first, reader), writer)

    return await asyncio.start_server(_dispatch, host, port)


def ensure_cert(cert_path: str, key_path: str) -> bool:
    if os.path.exists(cert_path) and os.path.exists(key_path):
        return True
    openssl = shutil.which("openssl")
    if openssl:
        subprocess.run([
            openssl, "req", "-x509", "-newkey", "rsa:2048", "-nodes",
            "-keyout", key_path, "-out", cert_path, "-days", "3650",
            "-subj", "/CN=localhost",
        ], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        return True
    try:
        from cryptography import x509
        from cryptography.hazmat.primitives import hashes, serialization
        from cryptography.hazmat.primitives.asymmetric import rsa
        from cryptography.x509.oid import NameOID

        key = rsa.generate_private_key(public_exponent=65537, key_size=2048)
        name = x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, "localhost")])
        now = datetime.datetime.now(datetime.timezone.utc)
        cert = (
            x509.CertificateBuilder()
            .subject_name(name)
            .issuer_name(name)
            .public_key(key.public_key())
            .serial_number(x509.random_serial_number())
            .not_valid_before(now - datetime.timedelta(days=1))
            .not_valid_after(now + datetime.timedelta(days=3650))
            .sign(key, hashes.SHA256())
        )
        with open(key_path, "wb") as f:
            f.write(key.private_bytes(
                serialization.Encoding.PEM,
                serialization.PrivateFormat.TraditionalOpenSSL,
                serialization.NoEncryption(),
            ))
        with open(cert_path, "wb") as f:
            f.write(cert.public_bytes(serialization.Encoding.PEM))
        return True
    except Exception:
        return False


def main() -> None:
    ap = argparse.ArgumentParser(description="HCR2 GameServer")
    ap.add_argument("--host", default="0.0.0.0")
    ap.add_argument("--port", type=int, default=int(os.environ.get("PORT") or 22995))
    ap.add_argument("--no-tls", action="store_true")
    ap.add_argument("--cert", default="server.crt")
    ap.add_argument("--key", default="server.key")
    ap.add_argument("--data", default="server_data.json")
    ap.add_argument("--flag", default="us")
    ap.add_argument("--time-offset", type=int, default=5,
                    help="Seconds added to local clock so serverTime beats minor clock skew")
    args = ap.parse_args()

    ctx: Optional[ssl.SSLContext] = None
    if not args.no_tls:
        if ensure_cert(args.cert, args.key):
            ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
            ctx.load_cert_chain(args.cert, args.key)
        else:
            log.error("openssl and python-cryptography not found; Plain TCP only (HCR2 requires TLS!)")

    srv = HCR2GameServer(JsonStore(args.data or None), default_flag=args.flag, time_offset=args.time_offset)

    async def runner() -> None:
        s = await start_server_auto(srv, args.host, args.port, ctx)
        mode = "Auto TLS/Plain TCP" if ctx else "Plain TCP"
        log.info("HCR2 GameServer listening on %s:%d (%s)", args.host, args.port, mode)
        async with s:
            await s.serve_forever()

    try:
        asyncio.run(runner())
    except KeyboardInterrupt:
        pass


if __name__ == "__main__":
    main()
