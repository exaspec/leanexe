// Suggest call intervals. Lean independently checks the target, vector
// address, instruction encodings, fall-through and failure destination.
import { readFileSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'

const [root, ...names] = process.argv.slice(2)
const setup = Buffer.from('4c89e7488db424', 'hex')
for (const name of names) {
  const obj = readFileSync(join(root, name + '.o'))
  const section = Number(obj.readBigUInt64LE(40)) + 64
  const start = Number(obj.readBigUInt64LE(section + 24))
  const size = Number(obj.readBigUInt64LE(section + 32))
  const text = obj.subarray(start, start + size)
  const rows = []
  for (let pos = 0; pos + 24 <= text.length; ++pos) {
    if (text[pos + 11] !== 0xe8 || !setup.equals(text.subarray(pos, pos + 7))) continue
    const target = pos + 16 + text.readInt32LE(pos + 12)
    const slot = text.readUInt32LE(pos + 7) / 8
    const row = Buffer.alloc(12)
    row.writeUInt32LE(pos)
    row.writeUInt32LE(target, 4)
    row.writeUInt32LE(slot, 8)
    rows.push(row)
    if (target < 66) {
      console.log(name, 'import candidate', '0x' + pos.toString(16), target / 22, slot)
    }
  }
  writeFileSync(join(root, name + '.calls'), Buffer.concat(rows))
  console.log(name, rows.length, 'candidate calls')
}
