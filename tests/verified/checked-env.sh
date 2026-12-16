#!/usr/bin/env bash
# Run under lake env at the repository root. Check the actual search path of the process
# importing the proofs, including overrides inherited from the calling shell.
set -euo pipefail
reject_fast() {
  if [[ /$1/ == */.lake/build-fast/* || $1 -ef .lake/build-fast/lib/lean ]]; then
    echo 'Unchecked fast imports in LEAN_PATH. Run make build first.' >&2
    exit 1
  fi
}
checked=false
remaining="${LEAN_PATH:-}:"
while [[ -n $remaining ]]; do
  path=${remaining%%:*}
  remaining=${remaining#*:}
  reject_fast "$path"
  [[ -d $path ]] || continue
  # An alias can precede or follow the checked path, or the checked path itself can be a symlink.
  physical=$(CDPATH='' cd -P -- "$path" && pwd -P)
  reject_fast "$physical"
  if [[ $path == "$PWD/.lake/build/lib/lean" ]]; then checked=true; fi
done
if [[ $checked == false ]]; then
  echo 'Missing checked Lean import path. Run make build from the repository root.' >&2
  exit 1
fi
if (( $# )); then exec "$@"; fi
