# /// script
# requires-python = ">=3.12"
# ///
"""Run make esp32-file-negative after building the RV32 images and theorem imports."""
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def main():
    source = Path("build/baremetal/rv32-esp32c3/echo-esp32c3.bin")
    with TemporaryDirectory() as tmp:
        copy = Path(tmp) / source.name
        data = bytearray(source.read_bytes())
        data[-1] ^= 1
        copy.write_bytes(data)
        checksum = copy.with_suffix(".bin.sha256")
        checksum.write_text(f"{sha256(data).hexdigest()}  {copy.name}\n")
        subprocess.run(["sha256sum", "-c", checksum.name], cwd=tmp, check=True)
        test = subprocess.run(["tests/axioms.sh", "tests/TestSupport/RV32/Esp32c3File.lean", tmp],
                              text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if test.returncode == 0 or "decide" not in test.stdout or "false" not in test.stdout:
            raise SystemExit(f"expected a failed decision on the altered image\n{test.stdout}")
        print("The recomputed checksum passes and the echo image proof rejects the change.")


if __name__ == "__main__":
    main()
