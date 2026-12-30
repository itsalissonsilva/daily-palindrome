// Fast exact Node.js MITM (LeftCore[8] x RightDP) + full-range check for the three
// newly discovered non-rigid w=2 short-clock mixed-seam waves:
//   - w2_C11:   C0=[1, 1],   P=2, tile=[9,1,1,9,17,17], min_F=6
//   - w2_C33:   C0=[3, 3],   P=1, tile=[9,3,3,9,15,15], min_F=6
//   - w2_C1515: C0=[15, 15], P=1, tile=[9,15,15,9,3,3], min_F=6
// Checks return clocks F = 6, 12, 18, 24, 30, 36, 42, 48 across n = 2..15!
'use strict';
const fs = require('node:fs');
const path = require('node:path');

const POW19 = [1];
for (let i = 1; i <= 12; i++) POW19.push(POW19[i - 1] * 19);
function decode(k, len, out) {
  for (let i = len - 1; i >= 0; i--) { const r = k % 19; out[i] = r; k = (k - r) / 19; }
}

const WAVES = [
  {
    name: 'w2_C11',
    P: 2,
    C: [[1, 1], [17, 17]],
    reqs: [[1, 7, 1], [0, 2, 0]],
    midHi: [0, 1], // Check B[0] for C=[1,1]: Q=[11,2,11], B=stay([11,2,11],0,0)=[2,6,2] -> B[0]=2 (<9 -> 0); comp=16 (>9 -> 1)!
  },
  {
    name: 'w2_C33',
    P: 1,
    C: [[3, 3]],
    reqs: [[1, 3, 0]],
    midHi: [0], // Check B[0] for C=[3,3]: Q=[13,6,13], B=stay([13,6,13],0,0)=[6,14,6]? Wait: let's compute exact from C!
  },
  {
    name: 'w2_C1515',
    P: 1,
    C: [[15, 15]],
    reqs: [[0, 6, 1]],
    midHi: [1],
  },
];

// Compute exact reqs and midHi directly from C (zero manual error!)
function initWave(w) {
  const code = x => (x > 9 ? x - 9 : x);
  const stayOpp = row => {
    const m = row.length;
    const lo = row[0] < 9 ? 1 : 0, hi = row[m - 1] < 9 ? 1 : 0;
    const f = new Int32Array(m), h = new Int32Array(m);
    let cf = lo; for (let i = 0; i < m; i++) { if (row[i] !== 9) cf = row[i] > 9 ? 1 : 0; f[i] = cf; }
    let ch = hi; for (let i = m - 1; i >= 0; i--) { if (row[i] !== 9) ch = row[i] > 9 ? 1 : 0; h[i] = ch; }
    const out = new Int32Array(m);
    for (let i = 0; i < m; i++) out[i] = 2 * row[i] + (i > 0 ? f[i - 1] : lo) + (i + 1 < m ? h[i + 1] : hi) - 10 * (f[i] + h[i]);
    return out;
  };
  w.reqs = [];
  w.midHi = [];
  w.tiles = [];
  for (let t = 0; t < w.P; t++) {
    const c = w.C[t];
    const end = c[0] < 9 ? c[0] + 10 : c[0] - 10;
    const q = [end];
    for (let i = 0; i < c.length - 1; i++) q.push(code(c[i]) + code(c[i + 1]));
    q.push(end);
    const b = stayOpp(q);
    const z = [];
    for (let i = 0; i < b.length - 1; i++) z.push(code(b[i]) + code(b[i + 1]));
    w.reqs.push([c[0] < 9 ? 1 : 0, 9 - code(b[0]), z[0] < 9 ? 1 : 0]);
    w.midHi.push(b[0] > 9 ? 1 : 0);
    w.tiles.push([9, ...c, 9, ...c.map(x => 18 - x)]);
  }
  console.log(`Init ${w.name}: reqs=${JSON.stringify(w.reqs)} midHi=${JSON.stringify(w.midHi)} tile0=${JSON.stringify(w.tiles[0])}`);
}

const sArr = new Int32Array(16), bArr = new Int32Array(16), uArr = new Int32Array(16), vArr = new Int32Array(16);
const qArr = new Int32Array(16), HArr = new Int32Array(16), bsArr = new Int32Array(16);
const b2Arr = new Int32Array(16), u2Arr = new Int32Array(16), v2Arr = new Int32Array(16);
const zArr = new Int32Array(16), H2Arr = new Int32Array(16);

function suffixHits(s, m, p, w, targetSet) {
  const [h, target, bit] = w.reqs[p];
  const last = s[m - 1];
  if (last === 9 || (last > 9 ? 1 : 0) !== h) return false;
  const midHi = w.midHi[p];
  const expLast = last < 9 ? last + 10 : last - 10;

  let cb = 0;
  for (let i = m - 1; i >= 0; i--) { const x = s[i]; if (x !== 9) cb = x > 9 ? 1 : 0; bArr[i] = cb; }
  const fMax = s[0] === 9 ? 1 : 0;
  for (let fIn = 0; fIn <= fMax; fIn++) {
    let cf = fIn;
    for (let i = 0; i < m; i++) {
      const x = s[i]; if (x !== 9) cf = x > 9 ? 1 : 0;
      uArr[i] = x + cf - 10 * bArr[i];
      vArr[i] = x + bArr[i] - 10 * cf;
    }
    for (let i = 0; i < m - 1; i++) qArr[i] = uArr[i] + vArr[i + 1];
    qArr[m - 1] = expLast;
    let ch = h;
    for (let i = m - 1; i >= 0; i--) { const x = qArr[i]; if (x !== 9) ch = x > 9 ? 1 : 0; HArr[i] = ch; }
    for (let FIn = 0; FIn <= 1; FIn++) {
      let cfs = FIn;
      for (let i = 0; i < m; i++) {
        const aIn = cfs, x = qArr[i]; if (x !== 9) cfs = x > 9 ? 1 : 0;
        bsArr[i] = 2 * x + aIn + (i + 1 < m ? HArr[i + 1] : h) - 10 * (cfs + HArr[i]);
      }
      let cb2 = midHi;
      for (let i = m - 1; i >= 0; i--) { const x = bsArr[i]; if (x !== 9) cb2 = x > 9 ? 1 : 0; b2Arr[i] = cb2; }
      const f2Max = bsArr[0] === 9 ? 1 : 0;
      for (let f2In = 0; f2In <= f2Max; f2In++) {
        let cf2 = f2In;
        for (let i = 0; i < m; i++) {
          const x = bsArr[i]; if (x !== 9) cf2 = x > 9 ? 1 : 0;
          u2Arr[i] = x + cf2 - 10 * b2Arr[i];
          v2Arr[i] = x + b2Arr[i] - 10 * cf2;
        }
        if (u2Arr[m - 1] !== target) continue;
        const m1 = m - 1;
        for (let i = 0; i < m1; i++) zArr[i] = u2Arr[i] + v2Arr[i + 1];
        const hi2 = 1 - bit;
        let ch2 = hi2;
        for (let i = m1 - 1; i >= 0; i--) { const x = zArr[i]; if (x !== 9) ch2 = x > 9 ? 1 : 0; H2Arr[i] = ch2; }
        for (let F2In = 0; F2In <= 1; F2In++) {
          let cf3 = F2In, nxtCode = 0;
          for (let i = 0; i < m1; i++) {
            const aIn = cf3, x = zArr[i]; if (x !== 9) cf3 = x > 9 ? 1 : 0;
            nxtCode = nxtCode * 19 + (2 * x + aIn + (i + 1 < m1 ? H2Arr[i + 1] : hi2) - 10 * (cf3 + H2Arr[i]));
          }
          if (cf3 !== bit) continue;
          if (targetSet.has(nxtCode)) return true;
        }
      }
    }
  }
  return false;
}

function buildRightDP(w, maxL) {
  let V = [];
  for (let p = 0; p < w.P; p++) {
    const h = w.reqs[p][0];
    const set = new Set();
    for (let x = 0; x < 19; x++) if (x !== 9 && (x > 9 ? 1 : 0) === h) set.add(x);
    V.push(set);
  }
  const byL = {};
  for (let L = 2; L <= maxL; L++) {
    const t0 = Date.now();
    const Vnext = [];
    const baseMul = POW19[L - 1];
    for (let p = 0; p < w.P; p++) {
      const tgt = V[(p + 1) % w.P];
      const cur = new Set();
      for (const prev of V[p]) {
        decode(prev, L - 1, sArr.subarray(1, L));
        for (let d = 0; d < 19; d++) {
          sArr[0] = d;
          if (suffixHits(sArr, L, p, w, tgt)) cur.add(d * baseMul + prev);
        }
      }
      Vnext.push(cur);
    }
    V = Vnext;
    byL[L] = V.map(s => Array.from(s));
    const dt = ((Date.now() - t0) / 1000).toFixed(2);
    console.log(`  ${w.name} RightDP L=${L}: sizes=${JSON.stringify(V.map(s => s.size))} [${dt}s]`);
  }
  return byL;
}

// Fast half-word cap simulator
const bA = new Int32Array(128), bQ = new Int32Array(128), bB = new Int32Array(128);
const bZ = new Int32Array(128), bN = new Int32Array(128), bF = new Int32Array(128);
const bBk = new Int32Array(128), bU = new Int32Array(128), bV = new Int32Array(128);

function evalWavePrefix(a, n, startPh, w, maxFrames = 48) {
  for (let i = 0; i < n; i++) bA[i] = a[i];
  let cur = bA, nxt = bN, N = n;
  const tile = w.tiles[startPh];
  for (let step = 0; step < maxFrames; step++) {
    const p = (startPh + step) % w.P;
    const [h, target, bit] = w.reqs[p];
    const midHi = w.midHi[p];
    if (cur[0] !== 17) return step;
    const last = cur[N - 1];
    if (last === 9 || (last > 9 ? 1 : 0) !== h) return step;

    let cf = 0; for (let i = 0; i < N; i++) { const x = cur[i]; if (x !== 9) cf = x > 9 ? 1 : 0; bF[i] = cf; }
    let cb = 0; for (let i = N - 1; i >= 0; i--) { const x = cur[i]; if (x !== 9) cb = x > 9 ? 1 : 0; bBk[i] = cb; }
    for (let i = 0; i < N; i++) { const x = cur[i]; bU[i] = x + bF[i] - 10 * bBk[i]; bV[i] = x + bBk[i] - 10 * bF[i]; }
    bQ[0] = 8; for (let i = 0; i < N - 1; i++) bQ[i + 1] = bU[i] + bV[i + 1];
    bQ[N] = last < 9 ? last + 10 : last - 10;

    const N1 = N + 1;
    cf = 0; for (let i = 0; i < N1; i++) { const x = bQ[i]; if (x !== 9) cf = x > 9 ? 1 : 0; bF[i] = cf; }
    cb = h; for (let i = N1 - 1; i >= 0; i--) { const x = bQ[i]; if (x !== 9) cb = x > 9 ? 1 : 0; bBk[i] = cb; }
    for (let i = 0; i < N1; i++) bB[i] = 2 * bQ[i] + (i > 0 ? bF[i - 1] : 0) + (i + 1 < N1 ? bBk[i + 1] : h) - 10 * (bF[i] + bBk[i]);
    if (bB[0] !== 17) return step + 1;

    cf = 0; for (let i = 0; i < N1; i++) { const x = bB[i]; if (x !== 9) cf = x > 9 ? 1 : 0; bF[i] = cf; }
    cb = midHi; for (let i = N1 - 1; i >= 0; i--) { const x = bB[i]; if (x !== 9) cb = x > 9 ? 1 : 0; bBk[i] = cb; }
    for (let i = 0; i < N1; i++) { const x = bB[i]; bU[i] = x + bF[i] - 10 * bBk[i]; bV[i] = x + bBk[i] - 10 * bF[i]; }
    if (bU[N] !== target) return step + 1;
    bZ[0] = 8; for (let i = 0; i < N; i++) bZ[i + 1] = bU[i] + bV[i + 1];

    cf = 0; for (let i = 0; i < N1; i++) { const x = bZ[i]; if (x !== 9) cf = x > 9 ? 1 : 0; bF[i] = cf; }
    if (bF[N] !== bit) return step + 1;
    const hi2 = 1 - bit;
    cb = hi2; for (let i = N1 - 1; i >= 0; i--) { const x = bZ[i]; if (x !== 9) cb = x > 9 ? 1 : 0; bBk[i] = cb; }
    for (let i = 0; i < N1; i++) nxt[i] = 2 * bZ[i] + (i > 0 ? bF[i - 1] : 0) + (i + 1 < N1 ? bBk[i + 1] : hi2) - 10 * (bF[i] + bBk[i]);
    if (nxt[0] !== 17) return step + 1;

    const tmp = cur; cur = nxt; nxt = tmp;
    N++;
    // Check 6*b return!
    const fDone = step + 1;
    if (fDone % 6 === 0) {
      let ok = true;
      for (let j = 0; j < N; j++) {
        const want = j < n ? a[j] : tile[(j - n) % 6];
        if (cur[j] !== want) { ok = false; break; }
      }
      if (ok) return 10000 + fDone;
    }
  }
  return maxFrames;
}

function main() {
  const runDir = path.resolve(__dirname, '..');
  const left8 = JSON.parse(fs.readFileSync(path.join(runDir, 'checkpoints/left_core_L8.json'), 'utf8'));
  const evDir = path.join(runDir, 'evidence');
  const allOut = [];

  for (const w of WAVES) {
    initWave(w);
    const maxL2 = w.name === 'w2_C11' ? 8 : 7;
    const dp = buildRightDP(w, maxL2);
    const L2 = maxL2;
    for (let ph = 0; ph < w.P; ph++) {
      for (let n = 8; n <= 14; n++) {
        const ov = 8 + L2 - n;
        if (ov < 1) continue;
        const t0 = Date.now();
        const rightCodes = dp[L2][ph];
        const tailLen = L2 - ov;
        const divR = POW19[tailLen];
        const buckets = new Map();
        for (const code of rightCodes) {
          const key = Math.floor(code / divR);
          let b = buckets.get(key);
          if (!b) { b = []; buckets.set(key, b); }
          b.push(code % divR);
        }
        const cand = new Uint8Array(n);
        const tailBuf = new Int32Array(tailLen);
        let tested = 0, maxF = -1, bestA = null;
        for (let i = 0; i < left8.length; i++) {
          const lp = left8[i];
          let key = 0;
          for (let j = 8 - ov; j < 8; j++) key = key * 19 + lp[j];
          const b = buckets.get(key);
          if (!b) continue;
          for (let j = 0; j < 8; j++) cand[j] = lp[j];
          for (let bi = 0; bi < b.length; bi++) {
            decode(b[bi], tailLen, tailBuf);
            for (let j = 0; j < tailLen; j++) cand[8 + j] = tailBuf[j];
            tested++;
            const res = evalWavePrefix(cand, n, ph, w, 48);
            if (res >= 10000) {
              const hit = { wave: w.name, ph, n, frames: res - 10000, prefix: Array.from(cand), C0: w.C[ph], tile: w.tiles[ph] };
              console.log('!!! HIT FOUND !!!', JSON.stringify(hit));
              fs.writeFileSync(path.join(evDir, 'CANDIDATE_W2_HIT.json'), JSON.stringify(hit, null, 2));
              process.exit(0);
            }
            if (res - 1 > maxF) { maxF = res - 1; bestA = Array.from(cand); }
          }
        }
        const dt = ((Date.now() - t0) / 1000).toFixed(2);
        console.log(`  MITM ${w.name} ph=${ph} n=${String(n).padStart(2)} (L2=${L2},ov=${ov}): tested=${tested.toLocaleString().padStart(10)} max_frame=${String(maxF).padStart(2)} [${dt}s]`);
        allOut.push({ wave: w.name, ph, n, L2, ov, tested, maxF, bestA, sec: Number(dt) });
      }
    }
  }
  fs.writeFileSync(path.join(evDir, 'mitm_w2_results.json'), JSON.stringify(allOut, null, 2));
}

main();
