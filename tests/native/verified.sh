#!/usr/bin/env bash
# Translate MODULE:CONSTANT:NAME lines in a private directory. Only a successful link publishes
# DIR/NAME and its export list. Every registered module translates in the normal mode. In aligned
# mode the modules of aligned-modules.txt must build and the others must be refused with status 4.
# Usage: tests/native/verified.sh DIR [--aligned] <MODULES. Needs CCOMP, CLIGHTGEN, and
# CCOMP_STDLIB for CompCert 3.18.
set -euo pipefail
dir=$1
shift
[[ $# == 0 || ( $# == 1 && $1 == --aligned ) ]] || exit 2
mkdir -p "$dir"
stage=$(mktemp -d "$dir/.stage.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
rm -f "$dir/outcomes.tsv"
: > "$stage/outcomes.tsv"
mapfile -t modules
(( ${#modules[@]} )) || { echo 'no native modules requested' >&2; exit 1; }
# Invalidate every requested pair before starting any translation, including on partial failure.
for row in "${modules[@]}"; do
  IFS=: read -r module constant name <<< "$row"
  [[ $module && $constant && $name =~ ^[a-zA-Z0-9_-]+$ ]] || exit 2
  rm -f -- "$dir/$name" "$dir/$name.exports"
done
for row in "${modules[@]}"; do
  IFS=: read -r module constant name <<< "$row"
  status=0
  lake env .lake/build/bin/native-verified build "$@" "$module" "$constant" "$name" "$stage" \
    </dev/null || status=$?
  if [[ $status == 3 ]]; then
    echo "$name: translation refused (outside subset or unsupported translation)" >&2
    exit 3
  fi
  if [[ $# == 1 ]] && ! grep -Fxq "$name" tests/native/aligned-modules.txt; then
    if [[ $status == 4 ]]; then
      printf '%s\tskipped-no-alignment-proof\t4\t-\n' "$name" >> "$stage/outcomes.tsv"
      echo "$name: skipped (no aligned theorems, as expected)"
      continue
    fi
    echo "$name: expected aligned refusal 4, got $status; check aligned-modules.txt" >&2
    exit 1
  fi
  if [[ $status != 0 ]]; then
    echo "$name: unexpected native build failure $status (4 means missing alignment proof)" >&2
    exit "$status"
  fi
  [[ -s $stage/$name.exports ]] || { echo "$name: no native exports" >&2; exit 1; }
  "${CCOMP:-ccomp}" ${CCOMP_STDLIB:+-stdlib "$CCOMP_STDLIB"} -I hosts -o "$stage/$name" \
    "$stage/$name.o" "$stage/${name}_glue.c" hosts/native-host.c </dev/null
  [[ -x $stage/$name ]] || exit 1
  # The export list is the completion marker read by cases.py.
  mv "$stage/$name" "$stage/$name.c" "$stage/$name.v" "$stage/$name.o" \
    "$stage/${name}_glue.c" "$stage/$name.depth" "$dir/"
  mv "$stage/$name.exports" "$dir/"
  digest=$(sha256sum < "$dir/$name")
  printf '%s\tbuilt\t0\t%s\n' "$name" "${digest%% *}" >> "$stage/outcomes.tsv"
done
mv "$stage/outcomes.tsv" "$dir/"
