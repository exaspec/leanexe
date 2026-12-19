import { spawn, spawnSync } from 'node:child_process'
import assert from 'node:assert/strict'
import { once } from 'node:events'
import { closeSync, openSync } from 'node:fs'
import { createInterface } from 'node:readline'

const exe = process.argv[2]
function check(input, expected, status = 0) {
  const r = spawnSync(exe, [], { input, encoding: 'utf8', timeout: 10000 })
  if (r.error) throw r.error
  assert.equal(r.status, status, r.stderr)
  assert.equal(r.stdout, expected)
}
check('', '')
check('12\n5\n20', '12\n17\n37\n')
check('18446744073709551615\n1\n0009\n', '18446744073709551615\n0\n9\n')
for (const bad of ['-1', '1x', '18446744073709551616', '', ' 4', '1\0']) {
  check('3\n' + bad + '\n5\n', '3\n', 6)
}

let acc = 0n
const lines = []
const replies = []
for (let i = 0n; i < 8192n; ++i) {
  const x = BigInt.asUintN(64, i * 0x123456789abcdefn)
  lines.push(x + '\n')
  acc = BigInt.asUintN(64, acc + x)
  replies.push(acc + '\n')
}
check(lines.join(''), replies.join(''))

const full = openSync('/dev/full', 'w')
try {
  const r = spawnSync(exe, [], { input: '1\n', stdio: ['pipe', full, 'pipe'], timeout: 10000 })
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
broken.stdin.end('1\n')
assert.deepEqual(await brokenExit, [7, null])

const p = spawn(exe, [], { timeout: 10000 })
const exited = once(p, 'close')
const out = createInterface({ input: p.stdout })[Symbol.asyncIterator]()
try {
  for (const [x, y] of [[10, 10], [3, 13], [0, 13]]) {
    p.stdin.write(x + '\n')
    assert.equal((await out.next()).value, String(y))
  }
  p.stdin.end()
  assert.equal((await out.next()).done, true)
  assert.deepEqual(await exited, [0, null])
} finally {
  if (p.exitCode === null) p.kill()
}
console.log('word-sum: interactive calls, wraparound, I/O errors, invalid inputs and 8192 prefixes passed')
