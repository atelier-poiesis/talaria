// Writes assets/talaria.res.o: icon, manifest and version info as a COFF x86-64 object that rust-lld links like any other
// (.cargo/config.toml). There is no rc.exe on the build machine. Run after changing the icon, the manifest or the version:
//   node scripts/make-res.js
const fs = require('fs'), path = require('path');
const root = path.join(__dirname, '..');
const read = f => fs.readFileSync(path.join(root, f));

const version = /^version\s*=\s*"(\d+)\.(\d+)\.(\d+)"/m.exec(read('Cargo.toml').toString()).slice(1).map(Number);
const dotted = version.join('.');
const LANG = 0x409, CODEPAGE = 1200;

// ---- resource payloads ----
const pad4 = b => Buffer.concat([b, Buffer.alloc((4 - b.length % 4) % 4)]);
const wstr = s => Buffer.from(s + '\0', 'utf16le');
const u16 = (...v) => { const b = Buffer.alloc(v.length * 2); v.forEach((x, i) => b.writeUInt16LE(x, i * 2)); return b; };
const u32 = (...v) => { const b = Buffer.alloc(v.length * 4); v.forEach((x, i) => b.writeUInt32LE(x >>> 0, i * 4)); return b; };

// VERSIONINFO node: wLength, wValueLength (characters for text, bytes for binary), wType, key, value, children; all 32-bit aligned.
function node(key, value, text, children) {
  const head = pad4(Buffer.concat([u16(0, text ? value.length / 2 : value.length, text ? 1 : 0), wstr(key)]));
  let b = Buffer.concat([head, value]);
  for (const c of children) b = Buffer.concat([pad4(b), c]);
  b.writeUInt16LE(b.length, 0);
  return b;
}
function versionInfo() {
  const [a, b, c] = version, none = Buffer.alloc(0);
  const fixed = u32(0xFEEF04BD, 0x10000, a << 16 | b, c << 16, a << 16 | b, c << 16, 0x3F, 0, 0x40004, 1, 0, 0, 0);
  const strings = {
    CompanyName: 'Talaria Project Contributors', FileDescription: 'Talaria', FileVersion: dotted, InternalName: 'talaria',
    LegalCopyright: 'Copyright (c) 2026 Talaria Project Contributors',
    OriginalFilename: 'Talaria.exe', ProductName: 'Talaria', ProductVersion: dotted,
  };
  const table = node('040904B0', none, true, Object.entries(strings).map(([k, v]) => node(k, wstr(v), true, [])));
  return node('VS_VERSION_INFO', fixed, false, [
    node('StringFileInfo', none, true, [table]),
    node('VarFileInfo', none, true, [node('Translation', u16(LANG, CODEPAGE), false, [])]),
  ]);
}

// Icon group 1 is the dark icon, group 2 the light one; Windows takes the exe's file icon from the lowest id.
const icons = [], groups = ['assets/icon.ico', 'assets/icon-light.ico'].map((file, g) => {
  const ico = read(file), frames = ico.readUInt16LE(4), group = [ico.subarray(0, 6)];
  for (let i = 0; i < frames; i++) {
    const e = ico.subarray(6 + 16 * i, 22 + 16 * i), id = icons.length + 1;
    group.push(e.subarray(0, 12), u16(id));
    icons.push([id, ico.subarray(e.readUInt32LE(12), e.readUInt32LE(12) + e.readUInt32LE(8))]);
  }
  return [g + 1, Buffer.concat(group)];
});
const manifest = Buffer.from(read('talaria.manifest').toString().replace(/(<assemblyIdentity version=")[\d.]+/, `$1${dotted}.0`));

// type id -> [name id, data]; both levels ascending, as the loader's binary search expects
const types = [[3, icons], [14, groups], [16, [[1, versionInfo()]]], [24, [[1, manifest]]]];

// ---- .rsrc$01: directory tree (type / name / language) and data entries; .rsrc$02: the data ----
const DIR = 16, ENTRY = 8, DATA = 16, SUB = 0x80000000;
const all = types.flatMap(([, names]) => names);
const nameDirs = DIR + ENTRY * types.length;
const langDirs = nameDirs + types.reduce((n, [, names]) => n + DIR + ENTRY * names.length, 0);
const dataEntries = langDirs + (DIR + ENTRY) * all.length;
const tree = Buffer.alloc(dataEntries + DATA * all.length);
const dir = (at, count) => tree.writeUInt16LE(count, at + 14);
const entry = (at, i, id, target) => { tree.writeUInt32LE(id, at + DIR + ENTRY * i); tree.writeUInt32LE(target >>> 0, at + DIR + ENTRY * i + 4); };
const blobs = [], offsets = [];
let nameAt = nameDirs, k = 0, dataAt = 0;
dir(0, types.length);
types.forEach(([type, names], t) => {
  entry(0, t, type, SUB + nameAt);
  dir(nameAt, names.length);
  names.forEach(([id, data], n) => {
    const langAt = langDirs + (DIR + ENTRY) * k, dataEntry = dataEntries + DATA * k;
    entry(nameAt, n, id, SUB + langAt);
    dir(langAt, 1);
    entry(langAt, 0, LANG, dataEntry);
    tree.writeUInt32LE(data.length, dataEntry + 4);       // OffsetToData is filled in by the linker (relocation below)
    const padded = Buffer.concat([data, Buffer.alloc((8 - data.length % 8) % 8)]);
    offsets.push(dataAt); blobs.push(padded);
    dataAt += padded.length; k++;
  });
  nameAt += DIR + ENTRY * names.length;
});
const data = Buffer.concat(blobs);

// ---- COFF ----
const HEADERS = 20 + 2 * 40;
const relocs = Buffer.concat(all.map((_, i) => Buffer.concat([u32(dataEntries + DATA * i, i), u16(3 /* IMAGE_REL_AMD64_ADDR32NB */)])));
const symbols = Buffer.concat(all.map((_, i) => Buffer.concat([
  Buffer.from('$R' + String(i).padStart(6, '0')), u32(offsets[i]), u16(2, 0), Buffer.from([3 /* static */, 0])])));
const relocAt = HEADERS + tree.length, dataFile = relocAt + relocs.length, symAt = dataFile + data.length;
const section = (name, size, at, rel, nrel, flags) => Buffer.concat([
  Buffer.from(name.padEnd(8, '\0')), u32(0, 0, size, at, rel, 0), u16(nrel, 0), u32(flags)]);
const out = Buffer.concat([
  u16(0x8664, 2), u32(0, symAt, all.length), u16(0, 0),
  section('.rsrc$01', tree.length, HEADERS, relocAt, all.length, 0x40300040),
  section('.rsrc$02', data.length, dataFile, 0, 0, 0x40400040),
  tree, relocs, data, symbols, u32(4) /* empty string table */]);
fs.writeFileSync(path.join(root, 'assets/talaria.res.o'), out);
console.log(`assets/talaria.res.o: ${out.length} bytes, ${all.length} resources, version ${dotted}`);
