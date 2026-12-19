# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Check each one-byte estimate starting from a freshly reset Kalman image."""

import argparse
import select
import subprocess
from pathlib import Path

from uart_echo import Failure, receive, serve_device

SAMPLES = bytes([202, 201, 199, 204, 206, 205, 207, 208, 0, 255, 0]) + bytes(range(256))


def expected():
    x = 200
    for z in SAMPLES:
        # The closer integer to the old estimate wins a tie.
        x = (x + z + int(z < x)) // 2
        yield x


def check(i, actual, want):
    if actual != want:
        raise Failure(f"After sample {i + 1} ({SAMPLES[i]}), got {actual}, expected {want}")


def exchange(conn, _log):
    for i, reply in enumerate(expected()):
        conn.sendall(SAMPLES[i:i + 1])
        check(i, receive(conn, 1)[0], reply)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--trace", type=Path, help="native Lean register trace")
    source.add_argument("--device", help="NUCLEO-F767ZI serial device")
    source.add_argument("--image", help="QEMU mps2-an500 binary")
    parser.add_argument("--baud", type=int, default=4800)
    parser.add_argument("--timeout", type=float, default=15)
    args = parser.parse_args()
    if args.trace:
        rows = args.trace.read_text().splitlines()
        for row, port in zip(rows, ["cmsdk", "usart"], strict=True):
            name, *values = row.split()
            if name != port:
                raise Failure(f"Expected the {port} register trace")
            for i, (val, want) in enumerate(zip(values, expected(), strict=True)):
                check(i, int(val), want)
    elif args.device:
        _, error, _ = serve_device(args.device, args.baud, args.timeout, exchange)
        if error:
            raise SystemExit(str(error))
    else:
        cmd = ["qemu-system-arm", "-M", "mps2-an500", "-display", "none",
               "-monitor", "none", "-kernel", args.image]
        # Keep at most one sample in flight. QEMU connects UART0 directly
        # to the pipes and leaves diagnostic messages on stderr.
        with subprocess.Popen(cmd + ["-serial", "stdio"], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, bufsize=0) as qemu:
            try:
                for i, reply in enumerate(expected()):
                    qemu.stdin.write(SAMPLES[i:i + 1])
                    if not select.select([qemu.stdout], [], [], args.timeout)[0]:
                        raise Failure(f"No reply to sample {i + 1} within {args.timeout} s")
                    data = qemu.stdout.read(1)
                    if not data:
                        raise Failure(f"QEMU stopped before reply {i + 1}")
                    check(i, data[0], reply)
            finally:
                qemu.terminate()
                try:
                    qemu.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    qemu.kill()
    print(f"Kalman UART passed {len(SAMPLES)} sample/reply pairs per port.")


if __name__ == "__main__":
    main()
