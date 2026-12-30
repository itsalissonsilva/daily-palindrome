// Fast Simulated Annealing + Exterior(0,1,2) splicing for the 3 short-clock w=2 waves
// (F = 6 frames = 12 pairs = 24 additions ONLY!! Small ~16-column light cone!)
'use strict';
const fs = require('node:fs');
const path = require('node:path');

function parseWord(s) {
  return Array.from(s, ch => (ch >= '0' && ch <= '9' ? ch.charCodeAt(0) - 48 : ch.charCodeAt(0) - 55));
}
const EX2_A = parseWord('HDE5E436ACH');
const EX2_B = parseWord('388205HB51BGG8H366624EHC3206640239H39D20A5FADA3H');
// Also Exterior(0) from base10_gsgsgsgs_cycles.json!
const EX0_A = [17,13,14,14,10,10,6,0,4,9,17,0,8,8,9,9,10,1,1,4,9,17,11,11,14,0,18,15,6,9,18,5,6,16,10,6,8,14,1];
const EX0_B = [7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1];

const WAVES = [
  { name: 'w2_C11', P: 2, C: [[1, 1], [17, 17]] },
  { name: 'w2_C33', P: 1, C: [[3, 3]] },
  { name: 'w2_C1515', P: 1, C: [[15, 15]] },
];
for (const w of WAVES) {
  const code = x => (x > 9 ? x - 9 : x);
  const stayOpp = row => {
    const m = row.length, lo = row[0] < 9 ? 1 : 0, hi = row[m - 1] < 9 ? 1 : 0;
    const f = new Int32Array(m), h = new Int32Array(m);
    let cf = lo; for (let i = 0; i < m; i++) { if (row[i] !== 9) cf = row[i] > 9 ? 1 : 0; f[i] = cf; }
    let ch = hi; for (let i = m - 1; i >= 0; i--) { if (row[i] !== 9) ch = row[i] > 9 ? 1 : 0; h[i] = ch; }
    return Array.from({ length: m }, (_, i) => 2 * row[i] + (i > 0 ? f[i - 1] : lo) + (i + 1 < m ? h[i + 1] : hi) - 10 * (f[i] + h[i]));
  };
  w.reqs = []; w.midHi = []; w.tiles = [];
  for (let t = 0; t < w.P; t++) {
    const c = w.C[t], end = c[0] < 9 ? c[0] + 10 : c[0] - 10;
    const q = [end, code(c[0]) + code(c[1]), end];
    const b = stayOpp(q);
    const z = [code(b[0]) + code(b[1]), code(b[1]) + code(b[2])];
    w.reqs.push([c[0] < 9 ? 1 : 0, 9 - code(b[0]), z[0] < 9 ? 1 : 0]);
    w.midHi.push(b[0] > 9 ? 1 : 0);
    w.tiles.push([9, ...c, 9, ...c.map(x => 18 - x)]);
  }
}

const bA = new Int32Array(128), bQ = new Int32Array(128), bB = new Int32Array(128);
const bZ = new Int32Array(128), bN = new Int32Array(128), bF = new Int32Array(128);
const bBk = new Int32Array(128), bU = new Int32Array(128), bV = new Int32Array(128);

function evalW(a, w, ph, frames = 6) {
  const n = a.length;
  for (let i = 0; i < n; i++) bA[i] = a[i];
  let cur = bA, nxt = bN, N = n;
  for (let step = 0; step < frames; step++) {
    const p = (ph + step) % w.P;
    const [h, target, bit] = w.reqs[p], midHi = w.midHi[p];
    if (cur[0] !== 17) return { surv: step, ham: n + frames, mod9: n + frames, l1: 9999, fD: -1, lD: -1 };
    const last = cur[N - 1];
    if (last === 9 || (last > 9 ? 1 : 0) !== h) return { surv: step, ham: n + frames, mod9: n + frames, l1: 9999, fD: -1, lD: -1 };

    let cf = 0; for (let i = 0; i < N; i++) { const x = cur[i]; if (x !== 9) cf = x > 9 ? 1 : 0; bF[i] = cf; }
    let cb = 0; for (let i = N - 1; i >= 0; i--) { const x = cur[i]; if (x !== 9) cb = x > 9 ? 1 : 0; bBk[i] = cb; }
    for (let i = 0; i < N; i++) { const x = cur[i]; bU[i] = x + bF[i] - 10 * bBk[i]; bV[i] = x + bBk[i] - 10 * bF[i]; }
    bQ[0] = 8; for (let i = 0; i < N - 1; i++) bQ[i + 1] = bU[i] + bV[i + 1];
    bQ[N] = last < 9 ? last + 10 : last - 10;

    const N1 = N + 1;
    cf = 0; for (let i = 0; i < N1; i++) { const x = bQ[i]; if (x !== 9) cf = x > 9 ? 1 : 0; bF[i] = cf; }
    cb = h; for (let i = N1 - 1; i >= 0; i--) { const x = bQ[i]; if (x !== 9) cb = x > 9 ? 1 : 0; bBk[i] = cb; }
    for (let i = 0; i < N1; i++) bB[i] = 2 * bQ[i] + (i > 0 ? bF[i - 1] : 0) + (i + 1 < N1 ? bBk[i + 1] : h) - 10 * (bF[i] + bBk[i]);
    if (bB[0] !== 17) return { surv: step, ham: n + frames, mod9: n + frames, l1: 9999, fD: -1, lD: -1 };

    cf = 0; for (let i = 0; i < N1; i++) { const x = bB[i]; if (x !== 9) cf = x > 9 ? 1 : 0; bF[i] = cf; }
    cb = midHi; for (let i = N1 - 1; i >= 0; i--) { const x = bB[i]; if (x !== 9) cb = x > 9 ? 1 : 0; bBk[i] = cb; }
    for (let i = 0; i < N1; i++) { const x = bB[i]; bU[i] = x + bF[i] - 10 * bBk[i]; bV[i] = x + bBk[i] - 10 * bF[i]; }
    if (bU[N] !== target) return { surv: step, ham: n + frames, mod9: n + frames, l1: 9999, fD: -1, lD: -1 };
    bZ[0] = 8; for (let i = 0; i < N; i++) bZ[i + 1] = bU[i] + bV[i + 1];

    cf = 0; for (let i = 0; i < N1; i++) { const x = bZ[i]; if (x !== 9) cf = x > 9 ? 1 : 0; bF[i] = cf; }
    if (bF[N] !== bit) return { surv: step, ham: n + frames, mod9: n + frames, l1: 9999, fD: -1, lD: -1 };
    const hi2 = 1 - bit;
    cb = hi2; for (let i = N1 - 1; i >= 0; i--) { const x = bZ[i]; if (x !== 9) cb = x > 9 ? 1 : 0; bBk[i] = cb; }
    for (let i = 0; i < N1; i++) nxt[i] = 2 * bZ[i] + (i > 0 ? bF[i - 1] : 0) + (i + 1 < N1 ? bBk[i + 1] : hi2) - 10 * (bF[i] + bBk[i]);
    if (nxt[0] !== 17) return { surv: step, ham: n + frames, mod9: n + frames, l1: 9999, fD: -1, lD: -1 };
    const tmp = cur; cur = nxt; nxt = tmp;
    N++;
  }
  const tile = w.tiles[ph];
  let ham = 0, mod9 = 0, l1 = 0, fD = -1, lD = -1;
  for (let j = 0; j < N; j++) {
    const want = j < n ? a[j] : tile[(j - n) % 6];
    const diff = cur[j] - want;
    if (diff !== 0) {
      ham++; if (fD < 0) fD = j; lD = j;
      l1 += Math.abs(diff);
      if ((diff % 9) !== 0) mod9++;
    }
  }
  return { surv: frames, ham, mod9, l1, fD, lD };
}

let seed = 0x9e3779b9;
function rInt(m) { seed ^= seed << 13; seed ^= seed >>> 17; seed ^= seed << 5; return (seed >>> 0) % m; }
function rF() { seed ^= seed << 13; seed ^= seed >>> 17; seed ^= seed << 5; return (seed >>> 0) / 4294967296; }

function sc(r, F) { return r.surv < F ? (F - r.surv) * 10000 : r.ham * 100 + r.mod9 * 12 + r.l1 * 0.3; }

function runSA(w, ph, n, F, extBase, steps = 600000) {
  const tile = w.tiles[ph];
  const eLen = Math.floor(n / 2);
  let curA = new Array(n);
  for (let i = 0; i < eLen; i++) curA[i] = extBase[i % extBase.length];
  for (let i = eLen; i < n; i++) curA[i] = tile[((6 - (n - i) % 6) + 6) % 6];
  let curR = evalW(curA, w, ph, F), curS = sc(curR, F);
  let bestA = curA.slice(), bestR = curR, bestS = curS;

  for (let step = 0; step < steps; step++) {
    const cyc = (step % 40000) / 40000;
    const temp = 300 * Math.pow(0.01, cyc);
    const mt = rInt(100);
    const pick = () => {
      if (curR.surv === F && curR.fD >= 0 && rInt(100) < 80) {
        const lo = Math.max(3, curR.fD - 4), hi = Math.min(n - 1, curR.lD + 3);
        if (lo <= hi) return lo + rInt(hi - lo + 1);
      }
      return 3 + rInt(n - 3);
    };
    let i1, o1, i2 = -1, o2 = 0, i3 = -1, o3 = 0;
    if (mt < 48) {
      i1 = pick(); o1 = curA[i1]; curA[i1] = rInt(19);
    } else if (mt < 66) {
      i1 = pick(); o1 = curA[i1]; const nv = o1 <= 9 ? o1 + 9 : o1 - 9;
      if (nv > 18) continue; curA[i1] = nv;
    } else if (mt < 90) {
      i1 = Math.min(n - 2, pick()); i2 = i1 + 1; o1 = curA[i1]; o2 = curA[i2];
      curA[i1] = rInt(19); curA[i2] = rInt(19);
    } else {
      i1 = Math.min(n - 3, pick()); i2 = i1 + 1; i3 = i1 + 2;
      o1 = curA[i1]; o2 = curA[i2]; o3 = curA[i3];
      curA[i1] = rInt(19); curA[i2] = rInt(19); curA[i3] = rInt(19);
    }
    const r = evalW(curA, w, ph, F), s = sc(r, F);
    if (s <= curS || rF() < Math.exp(-(s - curS) / temp)) {
      curR = r; curS = s;
      if (s < bestS) {
        bestS = s; bestR = r; bestA = curA.slice();
        if (bestR.surv === F && bestR.ham === 0) {
          return { bestA, bestR, hit: true };
        }
      }
    } else {
      curA[i1] = o1; if (i2 >= 0) curA[i2] = o2; if (i3 >= 0) curA[i3] = o3;
    }
  }
  return { bestA, bestR, hit: false };
}

function main() {
  const evDir = path.resolve(__dirname, '../evidence');
  const ext2 = EX2_A.concat(EX2_B, EX2_B);
  const ext0 = EX0_A.concat(EX0_B, EX0_B);
  const out = [];
  for (const w of WAVES) {
    for (const [ename, ext] of [['EX2', ext2], ['EX0', ext0]]) {
      for (const n of [14, 18, 22, 26, 32, 40]) {
        const t0 = Date.now();
        const res = runSA(w, 0, n, 6, ext, 800000);
        const dt = ((Date.now() - t0) / 1000).toFixed(2);
        const r = res.bestR;
        console.log(`SA ${w.name.padEnd(8)} ${ename} F=6 n=${String(n).padStart(2)}: surv=${r.surv}/6 ham=${String(r.ham).padStart(2)} mod9=${String(r.mod9).padStart(2)} span=[${r.fD}..${r.lD}] [${dt}s]`);
        out.push({ wave: w.name, ext: ename, n, F: 6, ...r, bestA: res.bestA, hit: res.hit });
        if (res.hit) {
          console.log('!!! ZERO MISMATCH HIT !!!', JSON.stringify(res.bestA));
          fs.writeFileSync(path.join(evDir, 'CANDIDATE_W2_SA_HIT.json'), JSON.stringify({
            wave: w.name, C0: w.C[0], tile: w.tiles[0], frames: 6, prefix: res.bestA
          }, null, 2));
          process.exit(0);
        }
      }
    }
  }
  fs.writeFileSync(path.join(evDir, 'sa_w2_F6.json'), JSON.stringify(out, null, 2));
}

main();
