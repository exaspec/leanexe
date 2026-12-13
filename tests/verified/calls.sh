#!/usr/bin/env bash
# Calls of a module against expected results.  Each line NAME|RESULT|ARGS|EXPECTED of standard input
# runs COMMAND NAME RESULT ARGS, which calls the export NAME with the arguments ARGS, and the
# result, as words separated by commas, must be EXPECTED.  COMMAND is the Wasmtime host's call with
# a module, as build/tools/leanexe-wasmtime-host call build/verified/drone.wasm, or a C program's.
# Usage: tests/verified/calls.sh COMMAND... <CASES
set -euo pipefail
cases=$(cat)
[[ $cases ]] || { echo 'no calls requested' >&2; exit 1; }
while IFS='|' read -r name result args _; do
  # Preserve the host status even when it prints the expected result before failing.
  actual=$("$@" "$name" "$result" $args | tr -d '[] ' | paste -sd, -) || exit $?
  printf '%s|%s|%s|%s\n' "$name" "$result" "$args" "$actual"
done <<<"$cases" | diff <(printf '%s\n' "$cases") -
