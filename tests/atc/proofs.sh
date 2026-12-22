#!/usr/bin/env bash
set -euo pipefail
export LEAN_ABORT_ON_PANIC=1

here=$(cd -- "$(dirname -- "$0")" && pwd)
programs=("$@")
if [[ $# == 1 && $1 == --all-files ]]; then
  list=$(awk -F: '$1 ~ /^Demos[.]ATC[.]/ {print $3}' tests/verified/modules.txt)
  mapfile -t programs <<<"$list"
fi
sources=()
for name in "${programs[@]}"; do
  source=$(awk -F: -v name="$name" '$1 == name {print $3}' tests/verified/numerics.txt)
  if [[ ! $source =~ ^Demos/ATC/[a-zA-Z0-9]*File\.lean$ ]]; then
    echo "Expected one registered ATC program for $name" >&2
    exit 1
  fi
  sources+=("$source")
done
if (( $# == 0 )); then
  sources=(Demos/ATC/Axioms.lean)
fi
modules=("${sources[@]%.lean}")
modules=("${modules[@]//\//.}")
lake -R -K leanThreads=1 build "${modules[@]}"

mkdir -p build/atc
dir=$(mktemp -d build/atc/proofs.XXXXXXXX)
file=$dir/proofs.jsonl
for source in "${sources[@]}"; do
  tests/axioms.sh "$source"
  awk '
    $1 == "namespace" {prefix = $2 "."}
    $1 == "end" {prefix = ""}
    $1 == "#print" && $2 == "axioms" {print prefix $3; found = 1}
    END {if (!found) {print "No ATC theorem selected in " FILENAME > "/dev/stderr"; exit 1}}
  ' "$source" >>"$dir/names"
done
mapfile -t names <"$dir/names"

checked() {
  lake env tests/verified/checked-env.sh "$@"
}
printf 'Exporting %s theorems to %s\n' "${#names[@]}" "$file"
checked leanexport "${modules[@]}" -- "${names[@]}" >"$file"
checked lean -j1 --run "$here/Export.lean" "$file" "${modules[@]}" -- "${names[@]}"
checked leanchecker --from-export "$file"
checked lean4lean --config:lazyDelta=2000 --import "$file"
