# /// script
# requires-python = ">=3.12"
# ///
"""Replay built project declarations in independent processes. See make replay."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys

ROOTS = ("LeanExe", "Verified", "Library", "Examples", "Demos", "TestSupport")
BUILD = Path(".lake/build/lib/lean")


def modules():
    for root in ROOTS:
        if not (BUILD / f"{root}.olean").is_file():
            sys.exit(f"missing {root}.olean, run make build")
        yield root
        for module in sorted((BUILD / root).rglob("*.olean")):
            path = module.relative_to(BUILD)
            source = Path("tests") / path if root == "TestSupport" else path
            if source.with_suffix(".lean").is_file():
                yield ".".join(path.with_suffix("").parts)


def replay(name):
    print(f"replaying {name}", flush=True)
    subprocess.run(["lean", "-j1", "-s", "65536", "tests/verified/Replay.lean"],
                   env=dict(os.environ, REPLAY_MODULE=name), check=True)


if __name__ == "__main__":
    targets = sys.argv[2:] or list(modules())
    with ThreadPoolExecutor(max_workers=int(sys.argv[1])) as pool:
        for _ in pool.map(replay, targets):
            pass
    print(f"Replayed {len(targets)} modules.")
