// Compare raw results of LeanExe's emitted modules. Keep NaNs in WebAssembly until reinterpreted
// as integers, since a JavaScript Number conversion may itself change a NaN's payload or sign.
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { readFileSync, rmSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const dir = 'build/verified';
const host = 'build/tools/leanexe-wasmtime-host';
const report = join(dir, 'float-bits.json');
rmSync(report, { force: true });
const header = readFileSync(join(process.argv[2], 'include/wasmtime.h'), 'utf8');
const version = header.match(/^#define WASMTIME_VERSION "([^"]+)"/m)[1];
const strict = process.argv.includes('--require-v8');
const hash = bytes => createHash('sha256').update(bytes).digest('hex');
const adapter = readFileSync(join(dir, "float-words.wasm"));
const words = new WebAssembly.Instance(new WebAssembly.Module(adapter)).exports;
const hex = x => '0x' + x.toString(16);
const results = { node: process.version, v8: process.versions.v8, arch: process.arch,
  wasmtime: version, hostSha256: hash(readFileSync(host)), adapterSha256: hash(adapter), modules: {}, cases: [] };
let failed = 0;
let differences = 0;

for (const width of [32, 64]) {
  const name = width === 32 ? 'floats32' : 'floats';
  const path = join(dir, name + '.wasm');
  const bytes = readFileSync(path);
  results.modules[name] = hash(bytes);
  const x = new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports;
  const ty = 'f' + width;
  const inf = width === 32 ? 0x7f800000n : 0x7ff0000000000000n;
  const nan = width === 32 ? 0x7fc00000n : 0x7ff8000000000000n;
  const sign = 1n << BigInt(width - 1);
  const isNaNWord = w => w < sign * 2n && (w & (sign - 1n)) > inf;
  const abi = width === 32 ? 'i32.reinterpret_f32 i64.extend_i32_u' : 'i64.reinterpret_f64';
  const array = width === 32 ? '(import "m" "read" (func $read (param i64 i64) (result f32)))' : '';
  const memory = width === 32 ? '(func (export "read") (param i64) (result i64) local.get 0 i64.const 0 call $read ' + abi + ')' : '';
  const wat = `(module
    (import "m" "ofBits" (func $from (param i64) (result ${ty})))
    (import "m" "hypot" (func $hypot (param ${ty} ${ty} ${ty}) (result ${ty})))
    ${array}
    (func (export "ofBits") (param i64) (result i64) local.get 0 call $from ${abi})
    (func (export "zeroDivZero") (result i64)
      ${ty}.const 0 ${ty}.const 0 ${ty}.const 0 call $hypot ${abi})
    ${memory})`;
  const wrapper = execFileSync('wasm-tools', ['parse', '-'], { input: wat });
  const raw = new WebAssembly.Instance(new WebAssembly.Module(wrapper), { m: x }).exports;
  const compiled = join(dir, name + '-float-bits.cwasm');
  execFileSync(host, ['compile', path, compiled]);
  function check(fn, args, result, value, want) {
    const actual = BigInt(execFileSync(host, ['call', compiled, fn, result, ...args], { encoding: 'utf8' }).trim());
    const v8 = BigInt.asUintN(64, value);
    const normalized = BigInt.asUintN(64, words["normalize" + width](v8));
    const row = { name, fn, args, expected: hex(want), wasmtime: hex(actual), v8: hex(v8), normalized: hex(normalized) };
    results.cases.push(row);
    if (normalized !== want || actual !== want || v8 !== want) console.log(row);
    if (v8 !== want) differences++;
    if (normalized !== want || actual !== want || (v8 !== want && (strict || want !== nan || !isNaNWord(v8)))) failed++;
  }
  const inputs = [0n, sign, 1n, sign + 1n, inf - 1n, inf, inf + sign, inf + 1n,
    nan, nan + 1n, nan + sign, nan + sign + 1n, sign * 2n - 1n, 0xffffffffffffffffn,
    ...(width === 32 ? [16777215n, 16777216n, 16777217n, 16777219n, 0x100000001n] :
      [0x3ff0000000000000n])];
  for (const w of new Set(inputs)) {
    const low = BigInt.asUintN(width, w);
    const want = isNaNWord(low) ? nan : low;
    check('roundTrip', ['i64:' + w], 'i64', x.roundTrip(w), want);
    check('ofBits', ['i64:' + w], ty, raw.ofBits(w), want);
  }
  check('hypot', Array(3).fill(ty + ':0'), ty, raw.zeroDivZero(), nan);
  if (width === 32) {
    // Memory arguments satisfy the Lean representation invariant, including canonical NaN.
    for (const w of [0n, sign, 1n, sign + 1n, inf, inf + sign, nan]) {
      const ptr = x.alloc(16n);
      const view = new DataView(x.memory.buffer);
      view.setBigUint64(Number(ptr), 1n, true);
      view.setBigUint64(Number(ptr) + 8, w, true);
      check('read', ['array-u64:' + w, 'i64:0'], ty, raw.read(ptr), w);
      x.release(ptr);
    }
  }
}
writeFileSync(report, JSON.stringify(results, null, 2) + '\n');
console.log(`${results.cases.length} cases, ${differences} V8 bit differences, ${failed} failures. See ${report}`);
if (failed) process.exitCode = 1;
