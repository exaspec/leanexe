# /// script
# requires-python = ">=3.12"
# ///
"""Run make esp32-file-negative after building the RV32 images and theorem imports."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


IMAGES = (
    ("echo-esp32c3", "Esp32c3File", "directFileOk"),
    ("int-sram-esp32c3", "IntFile", "tailPartOk"),
    ("pumpwin-esp32c3", "PumpWinFile", "tailPartOk"),
)


def check(source, proof, predicate):
    """The last byte is in the tail segment of both SRAM images."""
    with TemporaryDirectory() as tmp:
        copy = Path(tmp) / source.name
        data = bytearray(source.read_bytes())
        data[-1] ^= 1
        copy.write_bytes(data)
        checksum = copy.with_suffix(".bin.sha256")
        checksum.write_text(f"{sha256(data).hexdigest()}  {copy.name}\n")
        subprocess.run(["sha256sum", "-c", checksum.name], cwd=tmp, check=True)
        test = subprocess.run(["tests/axioms.sh", proof, tmp], text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        # A missing import, timeout or a different failed decision is not evidence.
        failed = re.findall(r"error: Tactic `decide` proved that the proposition\n"
                            r"((?:[ \t]+[^\n]*\n)+)is false", test.stdout)
        if test.returncode == 0 or len(failed) != 1 or not re.search(rf"\b{predicate}\b", failed[0]):
            raise SystemExit(f"{source}: expected the {predicate} decision to fail\n{test.stdout}")
        print(f"{source.name}: checksum passes and {predicate} rejects the altered image.")


def main():
    for image, module, predicate in IMAGES:
        check(Path(f"build/baremetal/rv32-esp32c3/{image}.bin"),
              Path(f"tests/TestSupport/RV32/{module}.lean"), predicate)


if __name__ == "__main__":
    main()
