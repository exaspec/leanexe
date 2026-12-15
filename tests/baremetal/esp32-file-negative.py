# /// script
# requires-python = ">=3.12"
# ///
"""Run make esp32-file-negative after building the RV32 images and theorem imports."""
import argparse
from hashlib import sha256
import json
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
        original = sha256(data).hexdigest()
        data[-1] ^= 1
        altered = sha256(data).hexdigest()
        copy.write_bytes(data)
        checksum = copy.with_suffix(".bin.sha256")
        checksum.write_text(f"{altered}  {copy.name}\n")
        subprocess.run(["sha256sum", "-c", checksum.name], cwd=tmp, check=True)
        test = subprocess.run(["tests/axioms.sh", proof, tmp], text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        # A missing import, timeout or a different failed decision is not evidence.
        if test.returncode != 1 or not rejected(test.stdout, predicate):
            raise SystemExit(f"{source}: expected the {predicate} decision to fail\n{test.stdout}")
        if sha256(copy.read_bytes()).hexdigest() != altered:
            raise SystemExit(f"{source}: altered image changed during the check")
        print(f"{source.name}: checksum passes and {predicate} rejects the altered image.", flush=True)
        return dict(image=source.name, size=len(data), sha256=original, offset=len(data) - 1,
                    xor=1, alteredSha256=altered, proof=str(proof), rejectedBy=predicate)


def full_check(directory):
    """Publish a report only for a complete run on the images from esp32-images."""
    report = directory / "mutations.json"
    report.unlink(missing_ok=True)
    rows = []
    for image, module, predicate in IMAGES:
        source = directory / f"{image}.bin"
        proof = Path(f"tests/TestSupport/RV32/{module}.lean")
        rows.append(check(source, proof, predicate))
    for row in rows:
        source = directory / row["image"]
        expected = f"{row['sha256']}  {source.name}\n"
        if (source.with_suffix(".bin.sha256").read_text() != expected
                or sha256(source.read_bytes()).hexdigest() != row["sha256"]):
            raise SystemExit(f"{source}: original image or checksum changed")
    temporary = report.with_suffix(".tmp")
    temporary.write_text(json.dumps(rows, indent=2) + "\n")
    temporary.replace(report)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--tails", action="store_true",
                        help="check only the last 240 bytes of each existing SRAM image")
    args = parser.parse_args()
    directory = Path("build/baremetal/rv32-esp32c3")
    if not args.tails:
        full_check(directory)
        return
    for image, _, predicate in IMAGES:
        if predicate == "tailPartOk":
            source = directory / f"{image}.bin"
            proof = Path("tests/baremetal/Esp32Tail.lean")
            with TemporaryDirectory() as tmp:
                copy = Path(tmp) / "sram.bin"
                copy.write_bytes(source.read_bytes())
                print(f"{source.name}: checking only the final 240 bytes", flush=True)
                subprocess.run(["tests/axioms.sh", proof, tmp], check=True)
                check(copy, proof, "suffixOk")


if __name__ == "__main__":
    main()
