// Exercise the integer adapter on both engines, including inputs that cannot be passed through
// JavaScript Number. Benchmark batches inside Wasm so that host calls do not dominate the timings.
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { readFileSync, writeFileSync } from 'node:fs';
import { cpus } from 'node:os';

const dir = 'build/verified';
const host = 'build/tools/leanexe-wasmtime-host';
const bytes = readFileSync(dir + '/float-words.wasm');
const adapter = new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports;
const compiled = dir + '/float-words.cwasm';
execFileSync(host, ['compile', dir + '/float-words.wasm', compiled]);
const report = { node: process.version, v8: process.versions.v8, cpu: cpus()[0].model,
  sha256: createHash('sha256').update(bytes).digest('hex'), benchmarks: [] };

function batch(name, op) {
  return `(func (export "${name}") (param $n i32) (result i64)
    (local $w i64) (local $sum i64)
    (loop $again
      local.get $w i64.const 6364136223846793005 i64.mul i64.const 1 i64.add local.set $w
      local.get $sum local.get $w ${op} i64.add local.set $sum
      local.get $n i32.const 1 i32.sub local.tee $n br_if $again)
    local.get $sum)`;
}

for (const width of [32, 64]) {
  const name = 'normalize' + width;
  const inf = width === 32 ? 0x7f800000n : 0x7ff0000000000000n;
  const sign = 1n << BigInt(width - 1);
  const nan = inf + ((sign - inf) >> 1n);
  const normalize = w => BigInt.asUintN(64, adapter[name](w));
  let count = 0;
  for (const bits of [0n, 1n, inf - 1n, inf, inf + 1n, nan, nan + 1n, sign - 1n]) {
    for (const high of width === 32 ? [0n, sign, 0xffffffff00000000n, 0xffffffff80000000n] : [0n, sign]) {
      const w = bits | high;
      const want = bits > inf ? nan : BigInt.asUintN(width, w);
      const actual = BigInt(execFileSync(host, ['call', compiled, name, 'i64', 'i64:' + w],
        { encoding: 'utf8' }).trim());
      assert.equal(actual, want);
      assert.equal(normalize(w), want);
      count++;
    }
  }
  const raw = width === 32 ? 'i32.wrap_i64 i64.extend_i32_u' : '';
  const wat = `(module (import "a" "${name}" (func $norm (param i64) (result i64)))
    ${batch('raw', raw)} ${batch('normalized', 'call $norm')})`;
  const binary = execFileSync('wasm-tools', ['parse', '-'], { input: wat });
  const f = new WebAssembly.Instance(new WebAssembly.Module(binary), { a: adapter }).exports;
  const n = 1_000_000;
  const samples = { raw: [], normalized: [] };
  const sums = {};
  for (let i = 0; i < 13; i++) {
    for (const k of i % 2 ? ['raw', 'normalized'] : ['normalized', 'raw']) {
      const start = process.hrtime.bigint();
      const sum = f[k](n);
      const elapsed = Number(process.hrtime.bigint() - start);
      sums[k] ??= sum;
      assert.equal(sum, sums[k]);
      if (i >= 4) samples[k].push(elapsed / n);
    }
  }
  assert.notEqual(sums.normalized, sums.raw);
  const median = a => a.toSorted((a, b) => a - b)[4];
  report.benchmarks.push({ width, count, wordsPerBatch: n, nsPerWord: samples });
  console.log(`${name}: ${count} words matched on both engines. V8 median ns/word (raw, normalized):`,
    median(samples.raw), median(samples.normalized));
}
writeFileSync(dir + '/float-words.json', JSON.stringify(report, null, 2) + '\n');
