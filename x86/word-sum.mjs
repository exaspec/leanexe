import { spawn, spawnSync } from 'node:child_process'
import assert from 'node:assert/strict'
import { once } from 'node:events'
import { closeSync, openSync } from 'node:fs'
import { createInterface } from 'node:readline'

const exe = process.argv[2]
const weighted = process.argv[3] === '--weighted'
const reset = process.argv[3] === '--reset'
const single = x => reset ? '0 ' + x : weighted ? '1 ' + x : String(x)
function check(input, expected, status = 0) {
  const r = spawnSync(exe, [], { input, encoding: 'utf8', timeout: 10000 })
  if (r.error) throw r.error
  assert.equal(r.status, status, r.stderr)
  assert.equal(r.stdout, expected)
}
check('', '')
if (reset) {
  check('0 7\n0 9\n1 12\n0 1', '7\n16\n12\n13\n')
  check('1 4294967295\n0 1\n1 18446744073709551615\n', '4294967295\n0\n4294967295\n')
  for (const bad of ['1', '2 4', '4294967296 1', '1  2', '-1 2', '1 4\0', '1 18446744073709551616']) {
    check('0 4\n' + bad + '\n0 1\n', '4\n', 6)
  }
} else if (weighted) {
  check('3 4\n0 99\n02 5', '12\n12\n22\n')
  check('1000000 7\n3 18446744073709551615\n', '7000000\n6999997\n')
  check('2 9223372036854775808\n', '0\n')
  for (const bad of ['1 2 3', '1  2', ' -1', '3', '1 ', '2 -3', '2 5\0', '1\t2',
      '18446744073709551616 0', '1 18446744073709551616', '', '3 1 ']) {
    check('2 4\n' + bad + '\n1 1\n', '8\n', 6)
  }
} else {
  check('12\n5\n20', '12\n17\n37\n')
  check('18446744073709551615\n1\n0009\n', '18446744073709551615\n0\n9\n')
  for (const bad of ['-1', '1x', '18446744073709551616', '', ' 4', '1\0']) {
    check('3\n' + bad + '\n5\n', '3\n', 6)
  }
}

let acc = 0n
const lines = []
const replies = []
for (let i = 0n; i < 8192n; ++i) {
  const x = BigInt.asUintN(64, i * 0x123456789abcdefn)
  const count = weighted ? i * 13n % 37n : 1n
  const flag = i % 13n === 0n ? 1n : 0n
  lines.push((reset ? flag + ' ' + x : weighted ? count + ' ' + x : x) + '\n')
  acc = reset ? BigInt.asUintN(32, flag ? x : acc + x) : BigInt.asUintN(64, acc + count * x)
  replies.push(acc + '\n')
}
check(lines.join(''), replies.join(''))

const full = openSync('/dev/full', 'w')
try {
  const r = spawnSync(exe, [], { input: single(1) + '\n', stdio: ['pipe', full, 'pipe'], timeout: 10000 })
  if (r.error) throw r.error
  assert.equal(r.status, 7)
} finally {
  closeSync(full)
}

// Close the reader before giving the child anything to print.
const broken = spawn(exe, [], { timeout: 10000 })
const brokenExit = once(broken, 'close')
const readerClosed = once(broken.stdout, 'close')
broken.stdout.destroy()
await readerClosed
broken.stdin.end(single(1) + '\n')
assert.deepEqual(await brokenExit, [7, null])

const p = spawn(exe, [], { timeout: 10000 })
const exited = once(p, 'close')
const out = createInterface({ input: p.stdout })[Symbol.asyncIterator]()
try {
  for (const [x, y] of [[10, 10], [3, 13], [0, 13]]) {
    p.stdin.write(single(x) + '\n')
    assert.equal((await out.next()).value, String(y))
  }
  p.stdin.end()
  assert.equal((await out.next()).done, true)
  assert.deepEqual(await exited, [0, null])
} finally {
  if (p.exitCode === null) p.kill()
}
console.log(reset ? 'reset-sum' : weighted ? 'weighted-sum' : 'word-sum', 'interactive calls, wraparound, I/O errors, invalid inputs and 8192 prefixes passed')
