// Suggest stack arithmetic sites. Lean independently checks the contents
// and order of every interval against the linked executable.
import { readFileSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'

const instructions = ['4801c8', '4829c8', '480fafc1', '4821c8', '4809c8', '4831c8']
const root = process.argv[2]
const patterns = new Map()
for (const name of ['sum', 'sumfp', 'copy']) {
  const obj = readFileSync(join(root, name + '.o'))
  const first = Number(obj.readBigUInt64LE(40)) + 64
  const start = Number(obj.readBigUInt64LE(first + 24))
  const size = Number(obj.readBigUInt64LE(first + 32))
  const text = obj.subarray(start, start + size)
  const rows = []
  for (let i = 0; i + 27 <= text.length; ++i) {
    if (text.readUInt32LE(i) !== 0x24848b48 || text.readUInt32LE(i + 8) !== 0x248c8b48) continue
    const disp = text.readUInt32LE(i + 4)
    if (disp % 8 || text.readUInt32LE(i + 12) !== disp + 8) continue
    const op = instructions.findIndex(hex =>
      text.toString('hex', i + 16, i + 16 + hex.length / 2) === hex)
    if (op < 0) continue
    const store = i + 16 + instructions[op].length / 2
    if (store + 8 > text.length || text.readUInt32LE(store) !== 0x24848948 ||
        text.readUInt32LE(store + 4) !== disp) continue
    const tag = disp + op
    if (!patterns.has(tag)) {
      const pattern = Buffer.alloc(32)
      pattern.writeUInt32LE(tag)
      text.copy(pattern, 4, i, store + 8)
      patterns.set(tag, { index: patterns.size, pattern })
    }
    const row = Buffer.alloc(8)
    row.writeUInt32LE(i)
    row.writeUInt32LE(patterns.get(tag).index, 4)
    rows.push(row)
    i = store + 7
  }
  writeFileSync(join(root, name + '.slots'), Buffer.concat(rows))
  console.log(name + ' has ' + rows.length + ' candidate arithmetic sites')
}
writeFileSync(join(root, 'patterns.bin'), Buffer.concat(Array.from(patterns.values(), p => p.pattern)))
console.log(patterns.size + ' distinct operation and slot pairs')
