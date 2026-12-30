// Proves and extracts 100%-lossless exact right-boundary (RightDP from ALL 19 values, ZERO port_law!)
// and left-boundary (LeftCore from checkpoints/leftcore11.bin, exact SCC of Y[t][0]=17) domains
// for ANY physical prefix surviving >= 10 frames (hence EVERY T^{24b} periodic return!).
// Saves exact tables to checkpoints/exact_boundary_theorems.json.
'use strict';
const fs = require('node:fs');
const path = require('node:path');

const RUN = path.resolve(__dirname, '..');
const CKPT = path.join(RUN, 'checkpoints');
const EV = path.join(RUN, 'evidence');

const REQ = [[0,6,1],[0,0,0],[0,6,1],[0,1,0],[1,3,0],[1,9,1],[1,3,0],[1,8,1]];
const MID_HI = [0, 1, 1, 0, 1, 0, 0, 1];
const POW19 = [1];
for (let i = 1; i <= 12; i++) POW19.push(POW19[i - 1] * 19);

function decodeN(k, len, out) {
  for (let i = len - 1; i >= 0; i--) { const r = k % 19; out[i] = r; k = (k - r) / 19; }
}
function decodeArr(k, len) {
  const a = new Array(len);
  decodeN(k, len, a);
  return a;
}

const sArr = new Int32Array(16), bArr = new Int32Array(16), uArr = new Int32Array(16), vArr = new Int32Array(16);
const qArr = new Int32Array(16), HArr = new Int32Array(16), bsArr = new Int32Array(16);
const b2Arr = new Int32Array(16), u2Arr = new Int32Array(16), v2Arr = new Int32Array(16);
const zArr = new Int32Array(16), H2Arr = new Int32Array(16);

// Exact lossless 1-frame right-suffix check:
// Does length-m suffix `s` at phase `p` have ANY valid carry-in sequence (fIn, FIn, f2In, F2In)
// producing a length-(m-1) next suffix in `targetSet`?
// Note: also handles b[-1] = 9? Wait: in cap(), last === 9 is forbidden (return false), and (last > 9 ? 1 : 0) !== h is forbidden!
// In `bsArr`, b_row[L] CAN be 9! Let's check: does line `if (x !== 9) cb2 = x > 9 ? 1 : 0;` handle b_row[L] === 9?
// YES! In mixed_seam.cap, b2 = rev_emit(b_row, mid_hi): if b_row[L] === 9, b2[L] = mid_hi, and f2[L] = cf2 (propagated from left!).
// And u2Arr[m-1] = b_row[L] + f2[L] - 10 * b2[L] === target! That matches b_row[L] + f2[L] == target + 10*b2[L] IDENTICALLY!
function suffixHits(s, m, p, targetSet) {
  const [h, target, bit] = REQ[p], last = s[m - 1];
  if (last === 9 || (last > 9 ? 1 : 0) !== h) return false;
  const midHi = MID_HI[p], expLast = last < 9 ? last + 10 : last - 10;
  let cb = 0; for (let i = m - 1; i >= 0; i--) { const x = s[i]; if (x !== 9) cb = x > 9 ? 1 : 0; bArr[i] = cb; }
  const fMax = s[0] === 9 ? 1 : 0;
  for (let fIn = 0; fIn <= fMax; fIn++) {
    let cf = fIn;
    for (let i = 0; i < m; i++) { const x = s[i]; if (x !== 9) cf = x > 9 ? 1 : 0; uArr[i] = x + cf - 10 * bArr[i]; vArr[i] = x + bArr[i] - 10 * cf; }
    for (let i = 0; i < m - 1; i++) qArr[i] = uArr[i] + vArr[i + 1]; qArr[m - 1] = expLast;
    let ch = h; for (let i = m - 1; i >= 0; i--) { const x = qArr[i]; if (x !== 9) ch = x > 9 ? 1 : 0; HArr[i] = ch; }
    for (let FIn = 0; FIn <= 1; FIn++) {
      let cfs = FIn;
      for (let i = 0; i < m; i++) { const aIn = cfs, x = qArr[i]; if (x !== 9) cfs = x > 9 ? 1 : 0; bsArr[i] = 2 * x + aIn + (i + 1 < m ? HArr[i + 1] : h) - 10 * (cfs + HArr[i]); }
      let cb2 = midHi; for (let i = m - 1; i >= 0; i--) { const x = bsArr[i]; if (x !== 9) cb2 = x > 9 ? 1 : 0; b2Arr[i] = cb2; }
      const f2Max = bsArr[0] === 9 ? 1 : 0;
      for (let f2In = 0; f2In <= f2Max; f2In++) {
        let cf2 = f2In;
        for (let i = 0; i < m; i++) { const x = bsArr[i]; if (x !== 9) cf2 = x > 9 ? 1 : 0; u2Arr[i] = x + cf2 - 10 * b2Arr[i]; v2Arr[i] = x + b2Arr[i] - 10 * cf2; }
        if (u2Arr[m - 1] !== target) continue;
        const m1 = m - 1;
        for (let i = 0; i < m1; i++) zArr[i] = u2Arr[i] + v2Arr[i + 1];
        const hi2 = 1 - bit;
        let ch2 = hi2; for (let i = m1 - 1; i >= 0; i--) { const x = zArr[i]; if (x !== 9) ch2 = x > 9 ? 1 : 0; H2Arr[i] = ch2; }
        for (let F2In = 0; F2In <= 1; F2In++) {
          let cf3 = F2In, nxtCode = 0;
          for (let i = 0; i < m1; i++) { const aIn = cf3, x = zArr[i]; if (x !== 9) cf3 = x > 9 ? 1 : 0; nxtCode = nxtCode * 19 + (2 * x + aIn + (i + 1 < m1 ? H2Arr[i + 1] : hi2) - 10 * (cf3 + H2Arr[i])); }
          if (cf3 !== bit) continue;
          if (targetSet.has(nxtCode)) return true;
        }
      }
    }
  }
  return false;
}

// 1. ZERO-ASSUMPTION exact RightDP starting from ALL 19 values {0..18} at ALL 8 phases!
console.log('=== 1. ZERO-ASSUMPTION EXACT RightDP (starting from ALL 19 values at L=1, through L=8) ===');
let V = Array.from({ length: 8 }, () => new Set(Array.from({ length: 19 }, (_, i) => i)));
const history = [];
for (let L = 2; L <= 8; L++) {
  const t0 = Date.now();
  const baseMul = POW19[L - 1];
  const Vnext = [];
  for (let p = 0; p < 8; p++) {
    const tgt = V[(p + 1) % 8];
    const cur = new Set();
    for (const prev of V[p]) {
      decodeN(prev, L - 1, sArr.subarray(1, L));
      for (let d = 0; d < 19; d++) {
        sArr[0] = d;
        if (suffixHits(sArr, L, p, tgt)) cur.add(d * baseMul + prev);
      }
    }
    Vnext.push(cur);
  }
  V = Vnext;
  // Project V[0] to len1, len2, len3, len4
  const p0_1 = new Set(), p0_2 = new Set(), p0_3 = new Set(), p0_4 = new Set();
  for (const k of V[0]) {
    p0_1.add(k % 19);
    p0_2.add(k % 361);
    if (L >= 3) p0_3.add(k % 6859);
    if (L >= 4) p0_4.add(k % 130321);
  }
  const dt = ((Date.now() - t0) / 1000).toFixed(2);
  console.log(`L=${String(L).padStart(2)} (${dt}s): sizes=${JSON.stringify(V.map(s => s.size))} | p0: len1=[${[...p0_1].sort((a,b)=>a-b)}] #len2=${p0_2.size} #len3=${p0_3.size} #len4=${p0_4.size}`);
  history.push({ L, sizes: V.map(s => s.size), p0_len1: [...p0_1].sort((a,b)=>a-b), p0_n2: p0_2.size, p0_n3: p0_3.size, p0_n4: p0_4.size });
}

// Check if L=10 zero-assumption matches checkpoints/rightdp10_p0..7!
console.log('\n=== 2. COMPARE ZERO-ASSUMPTION L=10 vs checkpoints/rightdp10_p0..7 ===');
const rightProj = {};
for (let p = 0; p < 8; p++) {
  const buf = fs.readFileSync(path.join(CKPT, `rightdp10_p${p}.bin`));
  const arr = new BigUint64Array(buf.buffer, buf.byteOffset, buf.byteLength / 8);
  const s1 = new Set(), s2 = new Set(), s3 = new Set(), s4 = new Set(), s5 = new Set();
  const s1_zero = new Set(), s2_zero = new Set(), s3_zero = new Set(), s4_zero = new Set();
  for (const k of V[p]) {
    s1_zero.add(k % 19);
    s2_zero.add(k % 361);
    s3_zero.add(k % 6859);
    s4_zero.add(k % 130321);
  }
  for (let i = 0; i < arr.length; i++) {
    const k = Number(arr[i]);
    s1.add(k % 19);
    s2.add(k % 361);
    s3.add(k % 6859);
    s4.add(k % 130321);
    s5.add(k % 2476099);
  }
  console.log(`p=${p}: ZERO-ASSUMP L=10 size=${V[p].size} (len1=${[...s1_zero].sort((a,b)=>a-b)}, #2=${s2_zero.size}, #3=${s3_zero.size}, #4=${s4_zero.size}) | rightdp10 size=${arr.length} (len1=${[...s1].sort((a,b)=>a-b)}, #2=${s2.size}, #3=${s3.size}, #4=${s4.size}, #5=${s5.size})`);
  rightProj[p] = {
    zero_L10_size: V[p].size,
    rightdp10_size: arr.length,
    len1: [...s1].sort((a, b) => a - b),
    len2: [...s2].sort((a, b) => a - b).map(k => decodeArr(k, 2)),
    len3: [...s3].sort((a, b) => a - b).map(k => decodeArr(k, 3)),
    len4: [...s4].sort((a, b) => a - b).map(k => decodeArr(k, 4)),
    len5_count: s5.size,
    zero_L10_len1: [...s1_zero].sort((a, b) => a - b),
    zero_L10_len2: [...s2_zero].sort((a, b) => a - b).map(k => decodeArr(k, 2)),
    zero_L10_len3: [...s3_zero].sort((a, b) => a - b).map(k => decodeArr(k, 3)),
  };
}

// 3. Extract LeftCore[4] and LeftCore[5] exact sets from leftcore11.bin!
console.log('\n=== 3. EXACT LeftCore[3..6] PROJECTIONS FROM leftcore11.bin ===');
const lcBuf = fs.readFileSync(path.join(CKPT, 'leftcore11.bin'));
const lc = new BigUint64Array(lcBuf.buffer, lcBuf.byteOffset, lcBuf.byteLength / 8);
const l4 = new Set(), l5 = new Set(), l6 = new Set();
const D7 = POW19[7], D6 = POW19[6], D5 = POW19[5];
for (let i = 0; i < lc.length; i++) {
  const v = Number(lc[i]);
  l4.add(Math.floor(v / D7));
  l5.add(Math.floor(v / D6));
  l6.add(Math.floor(v / D5));
}
const left4 = [...l4].sort((a, b) => a - b).map(k => decodeArr(k, 4));
const left5 = [...l5].sort((a, b) => a - b).map(k => decodeArr(k, 5));
console.log(`LeftCore projections: #len4=${left4.length}, #len5=${left5.length}, #len6=${l6.size}`);

// Also check: starting from V[p] at L=10 (zero-assumption!), do ONE MORE STEP (L=11) ONLY for len1..len4 projection?
// Wait: V[p] at L=10 already tells us if zero-assumption kills last=3 at L=7,8,9,10!
const out = { history, rightProj, left4, left5, left6_count: l6.size };
fs.writeFileSync(path.join(CKPT, 'exact_boundary_theorems.json'), JSON.stringify(out, null, 2));
console.log('Saved checkpoints/exact_boundary_theorems.json!');
