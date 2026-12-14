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


def rejected(output, predicate):
    """A closed false goal can fail in the tactic or in the kernel checking its proof."""
    if output.count("error:") != 1:
        return False
    name = re.escape(predicate)
    tactic = (rf"error: Tactic `decide` proved that the proposition\s+{name}\b"
              r"[^\n]*(?:\n[ \t]+[^\n]*)*\nis false")
    # On large files Lean may defer conversion until the kernel checks id (Eq.refl true).
    kernel = (r"error: \(kernel\) application type mismatch\s+id \(Eq.refl true\)"
              r"\s+argument has type\s+true = true\s+but function has type"
              rf"\s+decide\s+\({name}\b[^\n]*(?:\n[ \t]+[^\n]*)*? = true\) = true →")
    return bool(re.search(tactic, output) or re.search(kernel, output))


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
        if test.returncode == 0 or not rejected(test.stdout, predicate):
            raise SystemExit(f"{source}: expected the {predicate} decision to fail\n{test.stdout}")
        print(f"{source.name}: checksum passes and {predicate} rejects the altered image.")


def main():
    for image, module, predicate in IMAGES:
        check(Path(f"build/baremetal/rv32-esp32c3/{image}.bin"),
              Path(f"tests/TestSupport/RV32/{module}.lean"), predicate)


if __name__ == "__main__":
    main()
