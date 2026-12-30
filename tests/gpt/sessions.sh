#!/usr/bin/env bash
# Sessions of gpt.wasm in the Wasmtime host.  Each session of tests/gpt/sessions but growth.txt
# calls one function that takes arrays and releases the result and the inputs; growth.txt appends a
# block of 1,000 words to a cache 256 times.  Every session must free each block it allocates, and
# the growth session's memory must stay below eight times its final cache of 2,048,008 bytes plus
# 1 MiB.  Needs build/tools/leanexe-wasmtime-host and the Wasm file in $1
# (default build/verified/gpt.wasm).  The optional second path records the counters by session.
set -euo pipefail
module=${1:-build/verified/gpt.wasm}
if [[ ${2:-} ]]; then
  sha256sum "$module" | cut -d' ' -f1 >"$2"
  sha256sum tests/gpt/sessions/*.txt | sha256sum | cut -d' ' -f1 >>"$2"
fi
for f in tests/gpt/sessions/*.txt; do
  build/tools/leanexe-wasmtime-host session "$module" <$f |
    awk -v f="$f" -v out="${2:-}" '
      /^memory-size/ && $2 > 17432640 || /^stats/ && $2 != $3 { print f ": " $0 }
      /^stats/ && out != "" { print f, $2, $3 >>out; n++ }
      END { if (out != "" && n != 1) exit 1 }'
done | diff /dev/null -
