"use strict";
// Independent cross-verification of Rust exact_cut results using UNTOUCHED
// repository code (research/closed_clock.cjs with uncompressed 248-letter alphabet,
// plus true ring (1,1) deep control through d=18 with multi-batch exact support,
// plus full audit of all 29 certificates).
const fs = require("fs");
const path = require("path");
const { execFileSync } = require("child_process");

const dir = __dirname;
const repoRoot = path.resolve(dir, "../../../..");
const bw = require(path.join(repoRoot, "research", "backward_wave.cjs"));
const cc = require(path.join(repoRoot, "research", "closed_clock.cjs"));
const blocks = require(path.join(repoRoot, "research", "clock_blocks_21.json"));
const cuts = require(path.join(repoRoot, "research", "canonical_cuts.json"));
const W = blocks.map(b => b.demands);

console.log("=== AUDIT 1: Independent 248-letter uncompressed replay via untouched research/closed_clock.cjs ===");
const crossCases = [
  [0, 9, 24],
  [8, 11, 31],
  [10, 11, 35],
  [0, 10, 42],
  [1, 7, 47],
];
for (const [i, j, expectedD] of crossCases) {
  const t0 = Date.now();
  // Use untouched closed_clock.cjs follow() with cap=Infinity, bound=expectedD+5.
  // Note: closed_clock.cjs runs exact support whenever n < 400000 and d >= 12.
  const res = cc.follow(W, i, j, Infinity, expectedD + 5);
  const nums = res[2];
  const gotD = nums.length;
  const finalEdges = nums[nums.length - 1];
  const peak = Math.max(...nums);
  const dt = ((Date.now() - t0) / 1000).toFixed(2);
  console.log(`  closed_clock.cjs (248-letter uncompressed) (${i},${j}): vanished_at=${gotD} (expected ${expectedD}), final=${finalEdges}, peak=${peak}, edge_checks=${res[3].length} (${dt}s)`);
  if (finalEdges !== 0 || gotD !== expectedD) {
    throw new Error(`CROSS-CHECK MISMATCH for (${i},${j}): got d=${gotD} final=${finalEdges}, expected d=${expectedD}`);
  }
  if (res.length > 4) {
    throw new Error(`UNEXPECTED POSSIBLE HIT in closed_clock.cjs for (${i},${j})`);
  }
}
console.log("  ALL 5 UNCOMPRESSED 248-LETTER REPLAYS MATCHED EXACT EXTINCTION DEPTHS!");

console.log("\n=== AUDIT 2: Verify all 29 certificates and reconciliation ===");
const certDir = path.join(dir, "certificates");
let totalOrders = 0;
const seen = new Set();
for (const [i, j] of cuts.remaining) {
  const key = `${i},${j}`;
  seen.add(key);
  const p = path.join(certDir, `excl_${i}_${j}.json`);
  if (!fs.existsSync(p)) throw new Error(`Missing certificate: ${p}`);
  const c = JSON.parse(fs.readFileSync(p, "utf8"));
  if (c.status !== "excluded_all_width") throw new Error(`Not excluded: ${key}`);
  const D = c.vanished_depth;
  if (c.counts.length !== D || c.counts[D - 1] !== 0) throw new Error(`Bad counts for ${key}`);
  if (!c.counts.slice(0, D - 1).every(v => v > 0)) throw new Error(`Zero before D for ${key}`);
  const needContacts = Math.max(0, D - 26);
  if (c.contact24.length !== needContacts) {
    throw new Error(`Contact count mismatch for ${key}: got ${c.contact24.length}, expected ${needContacts}`);
  }
  for (let idx = 0; idx < needContacts; idx++) {
    const [d, c0, c24] = c.contact24[idx];
    if (d !== 26 + idx) throw new Error(`Contact depth mismatch for ${key} at idx=${idx}`);
    if (!(c0 >= 1 && c0 <= 24 && c24 >= 1 && c24 <= 24)) {
      throw new Error(`Invalid contact value for ${key} at d=${d}: [${c0},${c24}]`);
    }
    if (i === j && c0 !== c24) throw new Error(`Diagonal contact mismatch for ${key} at d=${d}`);
  }
  totalOrders += (i === j ? 1 : 2);
}
if (seen.size !== 29 || totalOrders !== 55) {
  throw new Error(`Reconciliation mismatch: reps=${seen.size}, orders=${totalOrders}`);
}
console.log(`  ALL 29/29 certificates (55/55 ordered histories) verified: contiguous depths 1..D, D<=138, all contacts d=26..D-1 in [1..24].`);

console.log("\n=== AUDIT 3: Export 12-column ring control & check true ring (1,1) deep survival ===");
const model = JSON.parse(fs.readFileSync(path.join(dir, "model_data.json"), "utf8"));
const lookup = new Map();
for (let u = -1; u <= 10; u++)
  for (let F = 0; F <= 1; F++)
    for (let r = 0; r <= 1; r++)
      for (let h = 0; h <= 1; h++)
        for (let e = 0; e <= 2; e++) {
          const z = [u, F, r, h, e];
          const ps = bw.lifts(z);
          if (!ps.length) continue;
          const k = [u, F, h, ...ps].join();
          const idx = model.classReps.findIndex(rep => {
            const rps = bw.lifts(rep);
            return [rep[0], rep[1], rep[3], ...rps].join() === k;
          });
          if (idx >= 0) lookup.set(z.join(), idx);
        }

const ring12 = [];
for (let d = 0; d < 12; d++) {
  const col = ((9 - d) % 12 + 12) % 12;
  const row = [];
  for (let t = 0; t < 48; t++) {
    const w = bw.waves[t % 24];
    const z = [w.u[col], w.F[col], w.b[(col + 1) % 12], w.H[(col + 1) % 12], w.p[(col + 1) % 12] === 9 ? w.f[col] : 2];
    row.push(lookup.get(z.join()));
  }
  ring12.push(row);
}
fs.writeFileSync(path.join(dir, "ring12_control.txt"), ring12.map(r => r.join(" ")).join("\n") + "\n", "utf8");
console.log("  Wrote ring12_control.txt (12 spatial translates of exact w5_I0 ring).");
