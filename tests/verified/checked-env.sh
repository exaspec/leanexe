#!/usr/bin/env bash
# Run under lake env at the repository root. Check the actual search path of the process
# importing the proofs, including overrides inherited from the calling shell.
set -euo pipefail
case ":${LEAN_PATH:-}:" in
  *'/.lake/build-fast/'*|*':.lake/build-fast/'*) echo 'Unchecked fast imports in LEAN_PATH. Run make build first.' >&2; exit 1 ;;
  *":$PWD/.lake/build/lib/lean:"*) ;;
  *) echo 'Missing checked Lean import path. Run make build from the repository root.' >&2; exit 1 ;;
esac
if (( $# )); then exec "$@"; fi
