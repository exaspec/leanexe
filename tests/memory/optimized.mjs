// Exercise the emitted binaries in V8 independently of the interpreter proofs.
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { array, checkArray } from './array.mjs';
import { checkLayout, checkValues } from './closed.mjs';

const [closed, lines, optimized, demos = optimized] = process.argv.slice(2);
function pair(name, dir, input = name, output = optimized) {
  const paths = [join(dir, input + '.wasm'), join(output, name + '.wasm')];
  const bytes = paths.map(path => readFileSync(path));
  const [a, b] = bytes.map(x => new WebAssembly.Module(x));
  assert.deepEqual(WebAssembly.Module.imports(b), WebAssembly.Module.imports(a));
  assert.deepEqual(WebAssembly.Module.exports(b), WebAssembly.Module.exports(a));
  assert(bytes[1].length < bytes[0].length, name + ' did not shrink');
  return { bytes, paths };
}

for (const name of ['ceilSqrt', 'gcd', 'fib', 'loop']) {
  const { bytes } = pair(name, closed);
  checkLayout(bytes[1]);
  checkValues(name, ...bytes);
}

// Make sure the intended instructions really do disappear on the large examples.
function counts(path) {
  const code = execFileSync('wasm-tools', ['print', path], { encoding: 'utf8' })
    .split('\n').map(x => x.trim().split(' (;')[0]).join(';');
  return [
    /i64\.const 1;i64\.eqz;br_if /g,
    /local\.set (\d+);local\.get \1;/g,
    /i64\.extend_i32_u;i64\.eqz/g,
    /i64\.const 8;i64\.mul/g,
  ].map(pattern => [...code.matchAll(pattern)].length);
}
function inspect(name, pair) {
  const [before, after] = pair.paths.map(counts);
  assert(before.every(n => n > 0));
  assert.deepEqual(after, [0, 0, 0, 0]);
  console.log(name, 'removed guards, reloads, wide tests, multiplies by 8:', before);
}
for (const name of ['histogram', 'choice']) inspect(name, pair(name, lines, name, demos));
const drone = pair('drone', closed, 'ceilSqrt-source', demos);
inspect('drone', drone);
checkValues('ceilSqrt', ...drone.bytes);

// Run the planner and its component exports on the existing reference corpus.
// Reuse each instance across calls to exercise allocator state as well.
const instances = drone.bytes.map(b => new WebAssembly.Instance(new WebAssembly.Module(b)).exports);
const words = text => text ? text.split(',').map(BigInt) : [];
const cases = file => readFileSync('tests/drone/' + file + '.txt', 'utf8').trimEnd().split('\n');
let calls = 0;
function check(name, type, args, expected) {
  for (const x of instances) {
    const inputs = [];
    const params = args ? args.split(' ').map(arg => {
      const [kind, value] = arg.split(':');
      if (kind === 'i64') return BigInt(value);
      assert.equal(kind, 'array-u64');
      const values = words(value), ptr = array(x, values);
      inputs.push({ ptr, values });
      return ptr;
    }) : [];
    const result = x[name](...params);
    if (type === 'array-u64') {
      checkArray(x, result, words(expected));
      x.release(result);
    } else {
      const values = type === 'i64' ? [result] : result;
      assert.deepEqual(values.map(v => BigInt.asUintN(64, v)), words(expected));
    }
    for (const { ptr, values } of inputs) {
      checkArray(x, ptr, values);
      x.release(ptr);
    }
    assert.equal(x.allocCount.value, x.freeCount.value);
  }
  assert.equal(instances[0].allocCount.value, instances[1].allocCount.value);
  calls++;
}
for (const line of cases('cases')) check(...line.split('|').slice(1));
for (const line of cases('corpus')) {
  const [terrain, expected] = line.split('|');
  check('compute', 'array-u64', 'array-u64:' + terrain, expected);
}
assert(Buffer.from(instances[0].memory.buffer).equals(Buffer.from(instances[1].memory.buffer)));
console.log('drone', calls, 'reference cases, same allocation counts and final memory');
