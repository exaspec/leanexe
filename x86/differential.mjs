// Run identical inputs through the WebAssembly engine and the module
// executables. A fixed seed makes every failure reproducible.
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { spawnSync } from 'node:child_process';

const root = process.argv[2];
const word = x => BigInt.asUintN(64, BigInt(x));
let seed = 0x217bd3a95c27fen;
function next() {
  seed = word(seed * 6364136223846793005n + 1442695040888963407n);
  return seed;
}

const cases = {
  poly: (x, y, z) => [['poly', x, y, z]],
  calls: (x, y, z) => [['sq', x], ['small', x], ['sumSq', x, y], ['pick', x, y, z]],
  select: (x, y, z) => [['median', x, y, z], ['inBand', x, y, z],
                        ['clamp', x, y, z], ['pickNe', x, y, z & 1n]],
  mix: (x, y, z) => [['mix', x, y, z]],
  lets: (x, y) => [['scramble', x, y]],
  loops: (x, y, z) => {
    const n = y % 129n;
    return [['triangle', n], ['fib', n], ['power', x, n], ['collatz', x, n],
            ['grid', n, z % 11n], ['sumPowers', x, n % 15n], ['firstAbove', x % 5000n, n]];
  },
};

let total = 0;
for (const [name, inputs] of Object.entries(cases)) {
  const path = join(root, name);
  const {instance} = await WebAssembly.instantiate(readFileSync(path + '.wasm'));
  const lines = [];
  for (let i = 0; i < 512; i++) {
    const x = i % 3 === 0 ? next() % 110n : next();
    const y = i % 7 === 0 ? 0n : next();
    const z = i % 5 === 0 ? next() % 70n : next();
    for (const [fn, ...args] of inputs(x, y, z)) {
      const values = [instance.exports[fn](...args)].flat().map(word);
      lines.push([fn, ...args, ...values].join(' '));
    }
  }
  const r = spawnSync(path, [], {input: lines.join('\n')+'\n', encoding: 'utf8', timeout: 30000});
  if (r.error) throw r.error;
  if (r.status !== 0 || !r.stdout.startsWith(lines.length + ' calls '))
    throw new Error(name + ' ' + r.status + ' ' + r.stderr);
  total += lines.length;
}
console.log(total + ' native calls matched the WebAssembly engine');
