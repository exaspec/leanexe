// Count loads from the coefficient arrays in a separate copy of the emitted module.
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { readFileSync } from 'node:fs';

const wat = execFileSync('wasm-tools', ['print', 'build/verified/burgers.wasm'], { encoding: 'utf8' });
// The compiler puts the entire address on the stack.  Keep the address and the load unchanged.
assert.doesNotMatch(wat, /i64\.load offset=/);
const instrumented = wat.replace(/^(\s*)i64\.load\b/gm, '$1call $count\n$1i64.load')
  .replace(/\)\s*$/, `
  (global $start (export "start") (mut i32) (i32.const 0))
  (global $size (export "size") (mut i32) (i32.const 0))
  (global $reads (export "reads") (mut i32) (i32.const 0))
  (func $count (param $addr i32) (result i32)
    (global.set $reads (i32.add (global.get $reads)
      (i32.lt_u (i32.sub (local.get $addr) (global.get $start)) (global.get $size))))
    local.get $addr)
)`);
const module = new WebAssembly.Module(execFileSync('wasm-tools', ['parse', '-'], { input: instrumented }));

function measure({ scalars, dimensions, arrays }) {
  let reads = 0, status;
  for (const i of arrays.keys()) {
    const x = new WebAssembly.Instance(module).exports;
    const pointers = arrays.map(values => {
      const ptr = x.alloc(BigInt(8 + 8 * values.length));
      const view = new DataView(x.memory.buffer, Number(ptr));
      view.setBigUint64(0, BigInt(values.length), true);
      values.forEach((v, j) => view.setFloat64(8 + 8 * j, v, true));
      return ptr;
    });
    x.start.value = Number(pointers[i]) + 8;
    x.size.value = 8 * arrays[i].length;
    const [code] = x.burgersCheckBudget(...scalars, ...dimensions.map(BigInt), ...pointers);
    status = Number(code);
    reads += x.reads.value;
  }
  return { status, reads };
}

const tiny = { scalars: [0.5, 1, 1, 1], dimensions: [1, 1, 1, 1, 32], arrays: [[0, 0], [0, 0], [0, 0]] };
assert.deepEqual(measure(tiny), { status: 0, reads: 30 });
for (const i of tiny.arrays.keys()) {
  const arrays = tiny.arrays.with(i, Array(1000).fill(0));
  assert.deepEqual(measure({ ...tiny, arrays }), { status: 1, reads: 0 });
  assert.deepEqual(measure({ ...tiny, arrays, dimensions: [1, 1, 1, 1, 31] }), { status: 4, reads: 0 });
}
console.log(JSON.stringify(JSON.parse(readFileSync(0, 'utf8')).map(measure)));
