// Exhaustive classification of ALL (symmetric AND asymmetric, zero-9 AND mixed-9!)
// periodic cycles of `ring_pair` for tile lengths L = 1, 2, 3, 4, 5!
// L = 5 has 19^5 = 2,476,099 states -> runs in ~2 seconds in Node.js!
'use strict';
const fs = require('node:fs');
const path = require('node:path');

const POW19 = [1, 19, 361, 6859, 130321, 2476099];

function classifyL(L) {
  const t0 = Date.now();
  const N = POW19[L];
  const next = new Int32Array(N).fill(-1);
  const w = new Int32Array(L), f = new Int32Array(L), b = new Int32Array(L);
  const u = new Int32Array(L), v = new Int32Array(L), q = new Int32Array(L);
  const fq = new Int32Array(L), bq = new Int32Array(L);

  for (let code = 0; code < N; code++) {
    let k = code, hasNon9 = false;
    for (let i = L - 1; i >= 0; i--) {
      const r = k % 19; w[i] = r; k = (k - r) / 19;
      if (r !== 9) hasNon9 = true;
    }
    if (!hasNon9) continue; // all-9 needs external boundary

    // Cyclic forward & backward carry scans on w
    let cf = 0;
    for (let pass = 0; pass < 2; pass++) {
      for (let i = 0; i < L; i++) { const x = w[i]; if (x !== 9) cf = x > 9 ? 1 : 0; f[i] = cf; }
    }
    let cb = 0;
    for (let pass = 0; pass < 2; pass++) {
      for (let i = L - 1; i >= 0; i--) { const x = w[i]; if (x !== 9) cb = x > 9 ? 1 : 0; b[i] = cb; }
    }
    for (let i = 0; i < L; i++) {
      const x = w[i];
      u[i] = x + f[i] - 10 * b[i];
      v[i] = x + b[i] - 10 * f[i];
    }
    let qHasNon9 = false;
    for (let i = 0; i < L; i++) {
      const qi = u[i === 0 ? L - 1 : i - 1] + v[i];
      q[i] = qi;
      if (qi !== 9) qHasNon9 = true;
    }
    if (!qHasNon9) continue;

    cf = 0;
    for (let pass = 0; pass < 2; pass++) {
      for (let i = 0; i < L; i++) { const x = q[i]; if (x !== 9) cf = x > 9 ? 1 : 0; fq[i] = cf; }
    }
    cb = 0;
    for (let pass = 0; pass < 2; pass++) {
      for (let i = L - 1; i >= 0; i--) { const x = q[i]; if (x !== 9) cb = x > 9 ? 1 : 0; bq[i] = cb; }
    }
    let nc = 0;
    for (let i = 0; i < L; i++) {
      const val = 2 * q[i] + fq[i === 0 ? L - 1 : i - 1] + bq[i + 1 === L ? 0 : i + 1] - 10 * (fq[i] + bq[i]);
      nc = nc * 19 + val;
    }
    next[code] = nc;
  }

  // Find all cycles (functional graph!)
  const state = new Uint8Array(N); // 0=unvisited, 1=visiting, 2=done
  const cycles = [];
  const seenCanon = new Set();

  function decodeArr(code) {
    const a = new Array(L); let k = code;
    for (let i = L - 1; i >= 0; i--) { a[i] = k % 19; k = (k - a[i]) / 19; }
    return a;
  }
  function isPrimitive(a) {
    for (let d = 1; d < L; d++) {
      if (L % d !== 0) continue;
      let same = true;
      for (let i = 0; i < L; i++) if (a[i] !== a[i % d]) { same = false; break; }
      if (same) return false;
    }
    return true;
  }
  function canonOrbit(cycCodes) {
    // Canonicalize modulo cyclic rotation and reversal (and time rotation!)
    let best = null;
    for (const c of cycCodes) {
      const a = decodeArr(c);
      for (let r = 0; r < L; r++) {
        const rot = a.slice(r).concat(a.slice(0, r)).join(',');
        if (best === null || rot < best) best = rot;
        const rev = a.slice().reverse();
        const rrot = rev.slice(r).concat(rev.slice(0, r)).join(',');
        if (rrot < best) best = rrot;
      }
    }
    return best;
  }

  for (let start = 0; start < N; start++) {
    if (state[start] !== 0 || next[start] === -1) continue;
    const path = [];
    let cur = start;
    while (cur !== -1 && state[cur] === 0) {
      state[cur] = 1;
      path.push(cur);
      cur = next[cur];
    }
    if (cur !== -1 && state[cur] === 1) {
      const idx = path.indexOf(cur);
      const cyc = path.slice(idx);
      const a0 = decodeArr(cyc[0]);
      if (isPrimitive(a0)) {
        const key = canonOrbit(cyc);
        if (!seenCanon.has(key)) {
          seenCanon.add(key);
          // Check if ANY element in orbit has a palindromic rotation
          let hasSym = false, has9 = false, uniformStay = true;
          for (const c of cyc) {
            const a = decodeArr(c);
            if (a.includes(9)) has9 = true;
            for (let r = 0; r < L; r++) {
              const rot = a.slice(r).concat(a.slice(0, r));
              let pal = true;
              for (let i = 0; i < L; i++) if (rot[i] !== rot[L - 1 - i]) { pal = false; break; }
              if (pal) hasSym = true;
            }
          }
          cycles.push({ L, period: cyc.length, has_sym: hasSym, has_9: has9, rep: a0 });
        }
      }
    }
    for (const v of path) state[v] = 2;
  }

  const dt = ((Date.now() - t0) / 1000).toFixed(2);
  console.log(`L=${L}: ${cycles.length} primitive orbits (up to rot/rev) [${dt}s]`);
  for (const c of cycles) {
    console.log(`  P=${String(c.period).padStart(3)} sym=${String(c.has_sym).padEnd(5)} has9=${String(c.has_9).padEnd(5)} rep=${JSON.stringify(c.rep)}`);
  }
  return cycles;
}

function main() {
  const evDir = path.resolve(__dirname, '../evidence');
  const all = {};
  for (let L = 1; L <= 5; L++) all[L] = classifyL(L);
  fs.writeFileSync(path.join(evDir, 'all_rings_L1_5.json'), JSON.stringify(all, null, 2));
  console.log('\nDONE! Saved evidence/all_rings_L1_5.json');
}

main();
