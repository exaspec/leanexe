import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import test from 'node:test';

const lines = name => readFileSync('tests/verified/' + name + '.txt', 'utf8').trim().split('\n');
const names = lines('modules').map(line => line.split(':')[2]);
const separate = lines('no-cases').map(line => line.split(' ')[0]);
const plan = (...args) => execFileSync('make', ['-n', ...args], {
  encoding: 'utf8', maxBuffer: 4 << 20, env: {...process.env, MAKEFLAGS: '', MAKEOVERRIDES: ''}
});
const actions = (text, action) => text.split('\n')
  .filter(line => line.startsWith('node tools/optimized.mjs ' + action + ' '))
  .map(line => line.split(' ').slice(3).join(' ')).sort();

test('the full optimized check covers each registry entry exactly once', () => {
  const full = plan('opt-check', 'OPT=2');
  assert.equal(new Set(names).size, names.length);
  for (const action of ['emit', 'verify'])
    assert.deepEqual(actions(full, action), names.map(name => 'O2 ' + name).sort());
  assert.deepEqual(actions(full, 'report'), ['O2']);
  assert.match(full, /cases\.py --wasm-dir build\/optimized\/O2 --precompile --complete --counters/);
  assert.match(full, /coverage\.mjs build\/optimized\/O2/);
  for (const name of separate) {
    assert.ok(full.includes('build/optimized/O2/' + name + '.wasm'));
    assert.ok(full.includes('--counters build/optimized/O2/' + name + '.stats'));
  }
  assert.match(full, /sessions\.sh build\/optimized\/O2\/gpt\.wasm build\/optimized\/O2\/gpt\.sessions/);
  assert.match(full, /OptimizedEntries\.lean build\/optimized\/O2/);
  assert.match(full, /optimized_report\.py O2/);
});

test('a shard shares its emission and directs cases to the requested level', () => {
  for (const [i, name] of ['poly', ...separate].entries()) {
    const level = ['s', '0', '1', '2', '3'][i % 5];
    const shard = plan('opt-check-' + name, 'OPT=' + level);
    for (const action of ['emit', 'verify'])
      assert.deepEqual(actions(shard, action), ['O' + level + ' ' + name]);
    const dir = 'build/optimized/O' + level;
    assert.ok(shard.includes(i ? dir + '/' + name + '.wasm' : '--wasm-dir ' + dir));
    if (name === 'sums') {
      assert.ok(shard.includes('--counters ' + dir + '/sums.stats'));
      assert.ok(shard.includes('build/verified/cases-sums.txt'));
      assert.ok(shard.includes('--wasm-dir ' + dir));
    }
  }
});
