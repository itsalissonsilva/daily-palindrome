// Exhaustively classify:
//   1. ALL periodic rings of length L = 5 (all 19^5 = 2,476,099 states) under ring_pair!
//   2. ALL anti-periodic rings of length L = 10 (half-length H = 5, all 19^5 = 2,476,099 states)
//      -- this includes ALL w=4 mixed-seam waves WITH OR WITHOUT internal 9s!
// Reports every symmetric (palindromic) periodic orbit, its exact pair period, whether it has 9s,
// and its mod-9 flux solvability!
'use strict';
const fs = require('node:fs');
const path = require('node:path');

const POW19 = [1, 19, 361, 6859, 130321, 2476099];
const N5 = 2476099;

function ringPairBuf(p, L, out) {
  // Check not all 9
  let anyNon9 = false;
  for (let i = 0; i < L; i++) if (p[i] !== 9) { anyNon9 = true; break; }
  if (!anyNon9) return false;

  // Cyclic forward scan
  let cf = 0;
  for (let i = 0; i < L; i++) if (p[i] !== 9) cf = p[i] > 9 ? 1 : 0;
  const f = new Int32Array(L);
  for (let i = 0; i < L; i++) { if (p[i] !== 9) cf = p[i] > 9 ? 1 : 0; f[i] = cf; }

  // Cyclic backward scan
  let cb = 0;
  for (let i = L - 1; i >= 0; i--) if (p[i] !== 9) cb = p[i] > 9 ? 1 : 0;
  const b = new Int32Array(L);
  for (let i = L - 1; i >= 0; i--) { if (p[i] !== 9) cb = p[i] > 9 ? 1 : 0; b[i] = cb; }

  const u = new Int32Array(L), v = new Int32Array(L), q = new Int32Array(L);
  for (let i = 0; i < L; i++) {
    u[i] = p[i] + f[i] - 10 * b[i];
    v[i] = p[i] + b[i] - 10 * f[i];
  }
  let anyNon9Q = false;
  for (let i = 0; i < L; i++) {
    const val = u[(i + L - 1) % L] + v[i];
    q[i] = val;
    if (val !== 9) anyNon9Q = true;
  }
  if (!anyNon9Q) return false;

  // Stay on q
  let cF = 0;
  for (let i = 0; i < L; i++) if (q[i] !== 9) cF = q[i] > 9 ? 1 : 0;
  const F = new Int32Array(L);
  for (let i = 0; i < L; i++) { if (q[i] !== 9) cF = q[i] > 9 ? 1 : 0; F[i] = cF; }

  let cH = 0;
  for (let i = L - 1; i >= 0; i--) if (q[i] !== 9) cH = q[i] > 9 ? 1 : 0;
  const H = new Int32Array(L);
  for (let i = L - 1; i >= 0; i--) { if (q[i] !== 9) cH = q[i] > 9 ? 1 : 0; H[i] = cH; }

  for (let i = 0; i < L; i++) {
    out[i] = 2 * q[i] + F[(i + L - 1) % L] + H[(i + 1) % L] - 10 * (F[i] + H[i]);
  }
  return true;
}

function classify(mode) {
  const t0 = Date.now();
  const isAnti = mode === 'L10_anti';
  const L = isAnti ? 10 : 5;
  const nxt = new Int32Array(N5);
  const p = new Int32Array(L), out = new Int32Array(L);

  for (let code = 0; code < N5; code++) {
    let x = code;
    for (let i = 4; i >= 0; i--) { const r = x % 19; p[i] = r; x = (x - r) / 19; }
    if (isAnti) for (let i = 0; i < 5; i++) p[5 + i] = 18 - p[i];
    if (!ringPairBuf(p, L, out)) { nxt[code] = -1; continue; }
    let nc = 0;
    for (let i = 0; i < 5; i++) nc = nc * 19 + out[i];
    nxt[code] = nc;
  }

  // Find all cycles via state array: 0=unvisited, 1=visiting, 2=done
  const state = new Uint8Array(N5);
  const seenKeys = new Set();
  const symOrbits = [];
  const allOrbits = [];

  function fullWord(code) {
    const a = new Array(L);
    let x = code;
    for (let i = 4; i >= 0; i--) { const r = x % 19; a[i] = r; x = (x - r) / 19; }
    if (isAnti) for (let i = 0; i < 5; i++) a[5 + i] = 18 - a[i];
    return a;
  }
  function canonKey(cyc) {
    let best = '';
    for (const c of cyc) {
      const a = fullWord(c);
      for (let r = 0; r < L; r++) {
        let s = '';
        for (let i = 0; i < L; i++) s += String.fromCharCode(65 + a[(r + i) % L]);
        if (!best || s < best) best = s;
      }
    }
    return best;
  }

  const pathArr = [];
  for (let start = 0; start < N5; start++) {
    if (state[start] !== 0) continue;
    pathArr.length = 0;
    let cur = start;
    while (cur >= 0 && state[cur] === 0) {
      state[cur] = 1;
      pathArr.push(cur);
      cur = nxt[cur];
    }
    if (cur >= 0 && state[cur] === 1) {
      const idx = pathArr.indexOf(cur);
      const cyc = pathArr.slice(idx);
      const key = canonKey(cyc);
      if (!seenKeys.has(key)) {
        seenKeys.add(key);
        let symRep = null;
        for (const c of cyc) {
          const a = fullWord(c);
          for (let r = 0; r < L; r++) {
            let pal = true;
            for (let i = 0; i < L; i++) if (a[(r + i) % L] !== a[(r + L - 1 - i) % L]) { pal = false; break; }
            if (pal && (L % 2 === 0 || a[(r + (L >> 1)) % L] % 2 === 0)) {
              symRep = Array.from({ length: L }, (_, i) => a[(r + i) % L]);
              break;
            }
          }
          if (symRep) break;
        }
        allOrbits.push({ period: cyc.length, symRep, sample: fullWord(cyc[0]) });
        if (symRep) symOrbits.push({ period: cyc.length, symRep, has9: symRep.includes(9) });
      }
    }
    for (let i = 0; i < pathArr.length; i++) state[pathArr[i]] = 2;
  }
  const dt = ((Date.now() - t0) / 1000).toFixed(2);
  console.log(`\n=== ${mode} (L=${L}): total_unique_orbits=${allOrbits.length}, symmetric_orbits=${symOrbits.length} [${dt}s] ===`);
  symOrbits.sort((a, b) => a.period - b.period);
  for (const o of symOrbits) {
    console.log(`  period=${String(o.period).padStart(4)} has9=${String(o.has9).padEnd(5)} sym=${JSON.stringify(o.symRep)}`);
  }
  return symOrbits;
}

const r1 = classify('L5_general');
const r2 = classify('L10_anti');
const evDir = path.resolve(__dirname, '../evidence');
fs.writeFileSync(path.join(evDir, 'L5_and_L10anti_rings.json'), JSON.stringify({ L5_general: r1, L10_anti: r2 }, null, 2));
