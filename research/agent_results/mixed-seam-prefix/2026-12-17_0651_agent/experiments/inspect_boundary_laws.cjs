'use strict';
const fs = require('node:fs');
const path = require('node:path');
const CKPT = path.join(__dirname, '..', 'checkpoints');
const POW19 = [1];
for (let i = 1; i <= 12; i++) POW19.push(POW19[i - 1] * 19);

// 1. LeftCore[11]: top columns are highest powers of 19!
const lcBuf = fs.readFileSync(path.join(CKPT, 'leftcore11.bin'));
const lc = new BigUint64Array(lcBuf.buffer, lcBuf.byteOffset, lcBuf.byteLength / 8);
const byL3 = new Map();
const s4 = new Set();
const s5 = new Set();
const DIV8 = POW19[8], DIV7 = POW19[7], DIV6 = POW19[6];
for (let i = 0; i < lc.length; i++) {
  const v = Number(lc[i]);
  const k5 = Math.floor(v / DIV6);
  const k4 = Math.floor(v / DIV7);
  const k3 = Math.floor(v / DIV8);
  const c3 = k4 % 19;
  s4.add(k4);
  s5.add(k5);
  let m = byL3.get(k3);
  if (!m) { m = new Set(); byL3.set(k3, m); }
  m.add(c3);
}
console.log(`leftcore11: ${lc.length} rows | distinct len3=${byL3.size}, len4=${s4.size}, len5=${s5.size}`);
for (const [k3, st] of [...byL3.entries()].sort((a,b)=>a[0]-b[0])) {
  const c2 = k3 % 19, c1 = Math.floor(k3 / 19) % 19, c0 = Math.floor(k3 / 361);
  console.log(`  [${c0},${c1},${c2}] -> col3 (${st.size}): [${[...st].sort((a,b)=>a-b).join(',')}]`);
}

// 2. RightDP[10] across phases 0..7: last columns are lowest powers of 19!
for (let p = 0; p < 8; p++) {
  const buf = fs.readFileSync(path.join(CKPT, `rightdp10_p${p}.bin`));
  const arr = new BigUint64Array(buf.buffer, buf.byteOffset, buf.byteLength / 8);
  const byLast = new Map();
  const s2 = new Set();
  const s3 = new Set();
  const cntLast = new Map();
  const s3Last = new Map();
  for (let i = 0; i < arr.length; i++) {
    const v = Number(arr[i]);
    const k3 = v % 6859; // 19^3
    const k2 = k3 % 361; // 19^2
    const last = k2 % 19;
    const prev = (k2 - last) / 19;
    s2.add(k2);
    s3.add(k3);
    cntLast.set(last, (cntLast.get(last) || 0) + 1);
    let m = byLast.get(last);
    if (!m) { m = new Set(); byLast.set(last, m); s3Last.set(last, new Set()); }
    m.add(prev);
    s3Last.get(last).add(k3);
  }
  console.log(`\nrightdp10_p${p}: ${arr.length} rows | len2=${s2.size} | len3=${s3.size}`);
  for (const [last, prevs] of [...byLast.entries()].sort((a,b)=>a[0]-b[0])) {
    console.log(`  last=${last} (rows=${cntLast.get(last)}, len3=${s3Last.get(last).size}) -> col[-2] (${prevs.size}): [${[...prevs].sort((a,b)=>a-b).join(',')}]`);
  }
}
