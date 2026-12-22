#!/usr/bin/env bash
set -euo pipefail
export LEAN_ABORT_ON_PANIC=1

here=$(cd -- "$(dirname -- "$0")" && pwd)
lake -R -K leanThreads=1 build Demos.ATC.Axioms
tests/axioms.sh Demos/ATC/Axioms.lean

mkdir -p build/atc
dir=$(mktemp -d build/atc/proofs.XXXXXXXX)
file=$dir/proofs.jsonl
awk '$1 == "#print" && $2 == "axioms" {print $3}' Demos/ATC/Axioms.lean >"$dir/names"
mapfile -t names <"$dir/names"
if (( ${#names[@]} == 0 )); then
  echo 'No ATC theorems selected' >&2
  exit 1
fi

checked() {
  lake env tests/verified/checked-env.sh "$@"
}
printf 'Exporting %s theorems to %s\n' "${#names[@]}" "$file"
checked leanexport Demos.ATC.Axioms -- "${names[@]}" >"$file"
checked lean -j1 --run "$here/Export.lean" "$file" "${names[@]}"
checked leanchecker --from-export "$file"
checked lean4lean --import "$file"
