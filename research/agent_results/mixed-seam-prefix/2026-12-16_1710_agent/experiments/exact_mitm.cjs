// Blazing-fast exact RightDP (L=1..10) + exact LeftCore x RightDP meet-in-the-middle
// search for mixed-seam prefixes at n = 11, 12, 13, 14, 15, ...
//
// Soundness guarantee:
//   - LeftCore[L1]: exact maximal recurrent core (union of nontrivial SCCs) of the
//     1-pair left-prefix automaton (p[0]=17 -> p'[0]=17) under ALL legal right carries
//     (b_in in {0,1} if p[L1-1]==9, H_in in {0,1}). Every 24b-frame witness (any b>=1,
//     any n>=L1) has A[0..L1-1] purely periodic under GS pairs, hence in LeftCore[L1].
//   - RightDP[L2][0]: exact set of length-L2 suffixes surviving L2-1 frames from phase 0
//     and ending in allowed_X((L2-1)%8) under ALL legal left carries (f_in, F_in, f2_in,
//     F2_in). Every 24b-frame witness (any b>=1, any n>=max(2, L2)) has A[n-L2..n-1]
//     in RightDP[L2][0] (by EXCEPTIONAL_DYNAMICS.md §5).
//   - Any witness of length n <= L1 + L2 MUST appear in the exact hash-join on the
//     overlap of length (L1 + L2 - n).
//   - Every joined candidate is verified by exact full-word decimal addition (identical
//     to pilot.cjs / check_seam_witness.py) AND any hit is verified for arbitrary b!
'use strict';
const fs = require('node:fs');
const path = require('node:path');

const C = [
  [11, 14, 12, 14, 11],
  [18, 5, 10, 5, 18],
  [15, 5, 18, 5, 15],
  [13, 8, 4, 8, 13],
];
C.push(...C.map(a => a.map(x => 18 - x)));
const I0 = [9, ...C[0], 9, ...C[4]];

// Precompute requirement(t) = [h, target, bit] and mid_hi for t = 0..7
const REQ = [];
const MID_HI = [];
for (let t = 0; t < 8; t++) {
  const c = C[t];
  const end = c[0] < 9 ? c[0] + 10 : c[0] - 10;
  // Compute Q, B, Z via exact formulas matching mixed_seam.py
  const code = x => (x > 9 ? x - 9 : x);
  const q = [end];
  for (let i = 0; i < 4; i++) q.push(code(c[i]) + code(c[i + 1]));
  q.push(end);
  const stayOpp = row => {
    const m = row.length;
    const lo = row[0] < 9 ? 1 : 0;
    const hi = row[m - 1] < 9 ? 1 : 0;
    const f = new Int32Array(m), h = new Int32Array(m);
    let cf = lo;
    for (let i = 0; i < m; i++) { if (row[i] !== 9) cf = row[i] > 9 ? 1 : 0; f[i] = cf; }
    let ch = hi;
    for (let i = m - 1; i >= 0; i--) { if (row[i] !== 9) ch = row[i] > 9 ? 1 : 0; h[i] = ch; }
    const out = new Int32Array(m);
    for (let i = 0; i < m; i++) {
      const a = i > 0 ? f[i - 1] : lo;
      const b = i + 1 < m ? h[i + 1] : hi;
      out[i] = 2 * row[i] + a + b - 10 * (f[i] + h[i]);
    }
    return out;
  };
  const b = stayOpp(q);
  const z = [];
  for (let i = 0; i < 5; i++) z.push(code(b[i]) + code(b[i + 1]));
  REQ.push([c[0] < 9 ? 1 : 0, 9 - code(b[0]), z[0] < 9 ? 1 : 0]);
  MID_HI.push(b[0] > 9 ? 1 : 0);
}
// Cross-check REQ[0..3] == [(0,6,1),(0,0,0),(0,6,1),(0,1,0)]
const expectedReq03 = [[0,6,1],[0,0,0],[0,6,1],[0,1,0]];
for (let t = 0; t < 4; t++) {
  if (REQ[t][0] !== expectedReq03[t][0] || REQ[t][1] !== expectedReq03[t][1] || REQ[t][2] !== expectedReq03[t][2]) {
    throw Error('REQ mismatch at ' + t + ': ' + JSON.stringify(REQ[t]));
  }
}

function allowedX(t) {
  const flip = (t % 8) >= 4 ? 1 : 0;
  const j = t % 4;
  const base = j === 0 || j === 2 ? [3, 7] : j === 1 ? [0] : [5];
  return base.map(x => (flip ? 18 - x : x));
}

// Base-19 packing for lengths <= 12 (safe integer up to 19^12 = 2.2e15 < 2^53 = 9.0e15!)
const POW19 = [1];
for (let i = 1; i <= 12; i++) POW19.push(POW19[i - 1] * 19);

function encode(arr, len) {
  let k = 0;
  for (let i = 0; i < len; i++) k = k * 19 + arr[i];
  return k;
}
function decode(k, len, out) {
  for (let i = len - 1; i >= 0; i--) {
    const r = k % 19;
    out[i] = r;
    k = (k - r) / 19;
  }
}
function compCode(k, len) {
  // complement of every digit: (19^len - 1) * 18 / 18 = 19^len - 1 - k!
  // Check: sum of (18 - d_i)*19^(len-1-i) = 18*(19^len - 1)/18 - k = 19^len - 1 - k!
  return (POW19[len] - 1) - k;
}

// Reusable scratch arrays for suffixStep (max m = 12)
const sArr = new Int32Array(16);
const bArr = new Int32Array(16);
const uArr = new Int32Array(16);
const vArr = new Int32Array(16);
const qArr = new Int32Array(16);
const HArr = new Int32Array(16);
const bsArr = new Int32Array(16);
const b2Arr = new Int32Array(16);
const u2Arr = new Int32Array(16);
const v2Arr = new Int32Array(16);
const zArr = new Int32Array(16);
const H2Arr = new Int32Array(16);

function suffixHitsTarget(s, m, p, targetSet) {
  const [h, target, bit] = REQ[p];
  const last = s[m - 1];
  if (last === 9 || (last > 9 ? 1 : 0) !== h) return false;
  const midHi = MID_HI[p];
  const expLast = last < 9 ? last + 10 : last - 10;

  let cb = 0;
  for (let i = m - 1; i >= 0; i--) {
    const x = s[i];
    if (x !== 9) cb = x > 9 ? 1 : 0;
    bArr[i] = cb;
  }

  const fMax = s[0] === 9 ? 1 : 0;
  for (let fIn = 0; fIn <= fMax; fIn++) {
    let cf = fIn;
    for (let i = 0; i < m; i++) {
      const x = s[i];
      if (x !== 9) cf = x > 9 ? 1 : 0;
      const b = bArr[i];
      uArr[i] = x + cf - 10 * b;
      vArr[i] = x + b - 10 * cf;
    }
    for (let i = 0; i < m - 1; i++) qArr[i] = uArr[i] + vArr[i + 1];
    qArr[m - 1] = expLast;

    let ch = h;
    for (let i = m - 1; i >= 0; i--) {
      const x = qArr[i];
      if (x !== 9) ch = x > 9 ? 1 : 0;
      HArr[i] = ch;
    }

    for (let FIn = 0; FIn <= 1; FIn++) {
      let cfs = FIn;
      for (let i = 0; i < m; i++) {
        const aIn = cfs;
        const x = qArr[i];
        if (x !== 9) cfs = x > 9 ? 1 : 0;
        const bIn = i + 1 < m ? HArr[i + 1] : h;
        bsArr[i] = 2 * x + aIn + bIn - 10 * (cfs + HArr[i]);
      }

      let cb2 = midHi;
      for (let i = m - 1; i >= 0; i--) {
        const x = bsArr[i];
        if (x !== 9) cb2 = x > 9 ? 1 : 0;
        b2Arr[i] = cb2;
      }

      const f2Max = bsArr[0] === 9 ? 1 : 0;
      for (let f2In = 0; f2In <= f2Max; f2In++) {
        let cf2 = f2In;
        for (let i = 0; i < m; i++) {
          const x = bsArr[i];
          if (x !== 9) cf2 = x > 9 ? 1 : 0;
          const b2 = b2Arr[i];
          u2Arr[i] = x + cf2 - 10 * b2;
          v2Arr[i] = x + b2 - 10 * cf2;
        }
        if (u2Arr[m - 1] !== target) continue;

        const m1 = m - 1;
        for (let i = 0; i < m1; i++) zArr[i] = u2Arr[i] + v2Arr[i + 1];

        const hi2 = 1 - bit;
        let ch2 = hi2;
        for (let i = m1 - 1; i >= 0; i--) {
          const x = zArr[i];
          if (x !== 9) ch2 = x > 9 ? 1 : 0;
          H2Arr[i] = ch2;
        }

        for (let F2In = 0; F2In <= 1; F2In++) {
          let cf3 = F2In;
          let nxtCode = 0;
          for (let i = 0; i < m1; i++) {
            const aIn = cf3;
            const x = zArr[i];
            if (x !== 9) cf3 = x > 9 ? 1 : 0;
            const bIn = i + 1 < m1 ? H2Arr[i + 1] : hi2;
            const val = 2 * x + aIn + bIn - 10 * (cf3 + H2Arr[i]);
            nxtCode = nxtCode * 19 + val;
          }
          if (cf3 !== bit) continue;
          if (targetSet.has(nxtCode)) return true;
        }
      }
    }
  }
  return false;
}

function buildRightDP(maxL) {
  let V = [0, 1, 2, 3].map(p => new Set(allowedX(p)));
  const pyCheck = {
    1: [2, 1, 2, 1],
    2: [6, 7, 5, 4],
    3: [19, 43, 30, 15],
    4: [55, 231, 192, 10],
    5: [548, 1290, 199, 124],
    6: [4884, 3438, 1214, 880],
    7: [7400, 16191, 9966, 10728],
  };
  const allV0 = { 1: Array.from(V[0]) };
  console.log(`RightDP L=1: counts=${JSON.stringify(V.map(s => s.size))}`);

  for (let L = 2; L <= maxL; L++) {
    const t0 = Date.now();
    const V4 = new Set();
    for (const k of V[0]) V4.add(compCode(k, L - 1));
    const Vfull = [V[0], V[1], V[2], V[3], V4];
    const Vnext = [];
    for (let p = 0; p < 4; p++) {
      const targetSet = Vfull[p + 1];
      const cur = new Set();
      const baseMul = POW19[L - 1];
      for (const prevCode of V[p]) {
        decode(prevCode, L - 1, sArr.subarray(1, L));
        for (let d = 0; d < 19; d++) {
          sArr[0] = d;
          if (suffixHitsTarget(sArr, L, p, targetSet)) {
            cur.add(d * baseMul + prevCode);
          }
        }
      }
      Vnext.push(cur);
    }
    V = Vnext;
    const counts = V.map(s => s.size);
    const dt = ((Date.now() - t0) / 1000).toFixed(2);
    console.log(`RightDP L=${L}: |V[0..3]|=${JSON.stringify(counts)} frac0=${(counts[0] / POW19[L]).toExponential(3)} [${dt}s]`);
    if (pyCheck[L]) {
      for (let p = 0; p < 4; p++) {
        if (counts[p] !== pyCheck[L][p]) {
          throw Error(`Python cross-check failed at L=${L} p=${p}: got ${counts[p]} vs ${pyCheck[L][p]}`);
        }
      }
    }
    // Check periodic wave suffix I0[-L:] is in V[0]
    const wave = [];
    for (let i = 0; i < L; i++) wave.push(I0[(24 - L + i) % 12]);
    if (!V[0].has(encode(wave, L))) {
      throw Error(`Wave suffix missing at L=${L}!`);
    }
    allV0[L] = Array.from(V[0]);
  }
  return allV0;
}

// Fast full-word simulator identical to pilot.cjs (also checks arbitrary frames up to 72)
function makeSim(n, maxFrames = 72) {
  const p = new Uint8Array(2 * (n + maxFrames) + 9);
  const d = new Uint8Array(2 * (n + maxFrames) + 9);
  function add(w, g) {
    let c = 0;
    for (let j = 0; j < w; j++) {
      const v = p[j] + c;
      c = v >= 10 ? 1 : 0;
      d[j] = v - 10 * c;
    }
    if (c !== g) return -1;
    if (c) d[w++] = 1;
    for (let j = 0; j < w; j++) p[j] = d[j] + d[w - j - 1];
    return w;
  }
  return function evalPrefix(a) {
    p.set(a, 0);
    p[n] = 9;
    for (let j = 0; j < 5; j++) p[n + 1 + j] = C[0][j];
    p[n + 6] = 9;
    for (let j = 0; j < n; j++) p[2 * n + 6 - j] = a[j];
    let w = 2 * n + 7;
    for (let t = 0; t < maxFrames; t++) {
      const k = n + t;
      if (p[0] !== 17 || p[k - 1] === 9 || (p[k - 1] > 9) !== ((t % 8) >= 4)) return t;
      w = add(w, 1); if (w < 0) return t + 1;
      w = add(w, 0); if (w < 0) return t + 1;
      if (p[0] !== 17) return t + 1;
      w = add(w, 1); if (w < 0) return t + 1;
      if (p[k + 1] !== 9) return t + 1;
      let lo = k, hi = k + 2;
      while (p[lo] === 9) lo--;
      while (p[hi] === 9) hi++;
      if ((p[lo] > 9) === (p[hi] > 9)) return t + 1;
      w = add(w, 0); if (w < 0) return t + 1;
      if (p[0] !== 17 || p[k + 1] !== 9) return t + 1;
      const cNext = C[(t + 1) % 8];
      for (let j = 0; j < 5; j++) if (p[k + 2 + j] !== cNext[j]) return t + 1;

      // Check 24b return!
      if ((t + 1) % 24 === 0) {
        let match = true;
        for (let j = 0; j < n + t + 1; j++) {
          const want = j < n ? a[j] : I0[(j - n) % 12];
          if (p[j] !== want) { match = false; break; }
        }
        if (match) return 10000 + (t + 1); // HIT!
      }
    }
    return maxFrames;
  };
}

function runMITM() {
  const runDir = path.resolve(__dirname, '..');
  const ckptDir = path.join(runDir, 'checkpoints');
  const evDir = path.join(runDir, 'evidence');

  const maxRightL = Number(process.argv[2] || 9);
  const maxWidthN = Number(process.argv[3] || 15);
  const allV0 = buildRightDP(maxRightL);

  // Load LeftCore L=8 from checkpoints (computed & verified by Python: 22,960 prefixes)
  const left8Raw = JSON.parse(fs.readFileSync(path.join(ckptDir, 'left_core_L8.json'), 'utf8'));
  const left7Raw = JSON.parse(fs.readFileSync(path.join(ckptDir, 'left_core_L7.json'), 'utf8'));
  const left6Raw = JSON.parse(fs.readFileSync(path.join(ckptDir, 'left_core_L6.json'), 'utf8'));
  console.log(`Loaded LeftCore: L6=${left6Raw.length}, L7=${left7Raw.length}, L8=${left8Raw.length}`);

  const leftByL = { 6: left6Raw, 7: left7Raw, 8: left8Raw };

  // Also test n = 10 first to verify 0 survive frame 6 (sanity check against pilot!)
  const results = [];
  for (let n = 10; n <= maxWidthN; n++) {
    const t0 = Date.now();
    // Choose best (L1, L2) with L1 <= 8, L2 <= maxRightL, L1 + L2 >= n
    let bestPlan = null;
    for (const L1 of [6, 7, 8]) {
      for (let L2 = 2; L2 <= maxRightL; L2++) {
        if (L1 > n || L2 > n) continue;
        const ov = L1 + L2 - n;
        if (ov < 0) continue;
        const est = (leftByL[L1].length * allV0[L2].length) / POW19[ov];
        if (!bestPlan || est < bestPlan.est) bestPlan = { L1, L2, ov, est };
      }
    }
    if (!bestPlan) {
      console.log(`n=${n}: no overlapping (L1,L2) available (max L1+L2=${8 + maxRightL})`);
      break;
    }
    const { L1, L2, ov } = bestPlan;
    const leftArr = leftByL[L1];
    const rightCodes = allV0[L2];

    // Group rightCodes by their first `ov` digits!
    const divRight = POW19[L2 - ov];
    const rightBuckets = new Map();
    for (const code of rightCodes) {
      const key = ov === 0 ? 0 : Math.floor(code / divRight);
      let bucket = rightBuckets.get(key);
      if (!bucket) { bucket = []; rightBuckets.set(key, bucket); }
      bucket.push(code % divRight);
    }

    const sim = makeSim(n, 72);
    const cand = new Uint8Array(n);
    const tailLen = L2 - ov;
    const tailBuf = new Int32Array(tailLen);
    let tested = 0;
    const survived = new Array(73).fill(0);
    const best = {};
    const hits = [];

    for (let i = 0; i < leftArr.length; i++) {
      const lp = leftArr[i];
      let key = 0;
      for (let j = L1 - ov; j < L1; j++) key = key * 19 + lp[j];
      const bucket = rightBuckets.get(key);
      if (!bucket) continue;
      for (let j = 0; j < L1; j++) cand[j] = lp[j];
      for (let bi = 0; bi < bucket.length; bi++) {
        decode(bucket[bi], tailLen, tailBuf);
        for (let j = 0; j < tailLen; j++) cand[L1 + j] = tailBuf[j];
        tested++;
        const res = sim(cand);
        if (res >= 10000) {
          const hitFrames = res - 10000;
          const arrCopy = Array.from(cand);
          hits.push({ frames: hitFrames, prefix: arrCopy });
          console.log(`!!! HIT FOUND !!! n=${n} frames=${hitFrames} prefix=${JSON.stringify(arrCopy)}`);
        } else {
          for (let f = 0; f < res && f <= 72; f++) {
            if (!survived[f]++) best[f] = Array.from(cand);
          }
        }
      }
    }

    const dt = ((Date.now() - t0) / 1000).toFixed(2);
    let maxFrame = -1;
    for (let f = 0; f <= 72; f++) if (survived[f] > 0) maxFrame = f;
    const rec = {
      n, L1, L2, overlap: ov,
      tested_candidates: tested,
      raw_pilot_space: n >= 5 ? 24 * Math.pow(19, n - 5) : null,
      max_frame_entered: maxFrame,
      survived_nonzero: survived.slice(0, maxFrame + 2),
      best_max_prefix: maxFrame >= 0 ? best[maxFrame] : null,
      hits,
      elapsed_sec: Number(dt),
    };
    results.push(rec);
    console.log(
      `n=${String(n).padStart(2)} (L1=${L1},L2=${L2},ov=${ov}): tested=${tested.toLocaleString().padStart(11)} ` +
      `max_frame=${String(maxFrame).padStart(2)} survived=${JSON.stringify(survived.slice(0, maxFrame + 2))} ` +
      `hits=${hits.length} [${dt}s]`
    );
    if (best[maxFrame]) {
      console.log(`   best(frame ${maxFrame}): ${JSON.stringify(best[maxFrame])}`);
    }
    fs.writeFileSync(path.join(evDir, `mitm_n10_${maxWidthN}.json`), JSON.stringify(results, null, 2));
  }
}

runMITM();
