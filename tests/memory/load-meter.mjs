// Count dynamic loads in disposable copies. The kernel and reference tests
// always read the original files. No instrumented binary is saved.
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';

export function meter(root, demo, stage, name) {
  const file = join(root, 'mem-' + stage, demo + '.wasm');
  const wat = execFileSync('wasm-tools', ['print', file], {encoding: 'utf8'});
  const match = wat.match(new RegExp('\\(export "' + name + '" \\(func (\\d+)\\)\\)'));
  assert(match);
  const start = wat.indexOf('  (func (;' + match[1] + ';)');
  const end = wat.indexOf('\n  )', start);
  assert(start > 0 && end > start);
  // Add a counter after the existing globals. The counter update leaves
  // the load address and all other operands on the stack.
  const body = wat.slice(start, end).replace(/^ +i64\.load\b/gm, load =>
    '  global.get $reads\n  i64.const 1\n  i64.add\n  global.set $reads\n' + load);
  const input = (wat.slice(0, start) + body + wat.slice(end)).replace('  (export ',
    '  (global $reads (export "reads") (mut i64) (i64.const 0))\n  (export ');
  const measured = execFileSync('wasm-tools', ['parse', '-'], {input});
  const instantiate = bytes => new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports;
  const raw = instantiate(readFileSync(file));
  const counted = instantiate(measured);
  return {raw, counted};
}
