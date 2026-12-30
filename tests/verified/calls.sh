#!/usr/bin/env bash
# Calls of a module against expected results.  Each line NAME|RESULT|ARGS|EXPECTED of standard input
# runs COMMAND NAME RESULT ARGS, which calls the export NAME with the arguments ARGS, and the
# result, as words separated by commas, must be EXPECTED.  COMMAND is the Wasmtime host's call with
# a module, as build/tools/leanexe-wasmtime-host call build/verified/drone.wasm, or a C program's.
# Usage: tests/verified/calls.sh COMMAND... <CASES
#        tests/verified/calls.sh --counters FILE HOST call-stats MODULE <CASES
set -euo pipefail
cases=$(cat)
[[ $cases ]] || { echo 'no calls requested' >&2; exit 1; }
counters=
if [[ $1 == --counters ]]; then
  counters=$2
  shift 2
  [[ $# == 3 && $2 == call-stats ]] || { echo 'expected HOST call-stats MODULE' >&2; exit 1; }
  sha256sum "$3" | cut -d' ' -f1 >"$counters"
  printf '%s\n' "$cases" | sha256sum | cut -d' ' -f1 >>"$counters"
fi
while IFS='|' read -r name result args _; do
  # Preserve the host status even when it prints the expected result before failing.
  if [[ $counters ]]; then
    actual=$("$@" "$name" "$result" $args) || exit $?
    stats=${actual##*$'\n'}
    [[ $stats =~ ^stats\ ([0-9]+)\ ([0-9]+)$ ]] || { echo "bad counters: $stats" >&2; exit 1; }
    printf '%s %s %s\n' "$name" "${BASH_REMATCH[1]}" "${BASH_REMATCH[2]}" >>"$counters"
    actual=$(tr -d '[] ' <<<"${actual%$'\n'*}" | paste -sd, -) || exit $?
  else
    actual=$("$@" "$name" "$result" $args | tr -d '[] ' | paste -sd, -) || exit $?
  fi
  printf '%s|%s|%s|%s\n' "$name" "$result" "$args" "$actual"
done <<<"$cases" | diff <(printf '%s\n' "$cases") -
