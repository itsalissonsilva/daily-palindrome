"use strict";
const fs = require("fs");
const path = require("path");
const crypto = require("crypto");

const repoRoot = path.resolve(__dirname, "../../../..");
const cutsPath = path.join(repoRoot, "research", "canonical_cuts.json");
const blocksPath = path.join(repoRoot, "research", "clock_blocks_21.json");
const cuts = JSON.parse(fs.readFileSync(cutsPath, "utf8"));
const blocks = JSON.parse(fs.readFileSync(blocksPath, "utf8"));

const sha256 = p => crypto.createHash("sha256").update(fs.readFileSync(p)).digest("hex");

// Expected partition from CANONICAL_29_AGENT_BRIEF.md
const expectedPartition = {
  0: [2, 3, 5, 9, 10, 11],
  1: [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 20],
  2: [3],
  3: [3, 8, 9, 10, 11],
  5: [9],
  8: [11],
  9: [9, 11],
  10: [11],
  11: [11],
};

const actualPartition = {};
for (const [i, j] of cuts.remaining) {
  (actualPartition[i] ??= []).push(j);
}
if (JSON.stringify(actualPartition) !== JSON.stringify(expectedPartition)) {
  throw new Error("Partition mismatch: " + JSON.stringify(actualPartition));
}

const orders = [];
for (const [i, j] of cuts.remaining) {
  orders.push([i, j]);
  if (i !== j) orders.push([j, i]);
}
if (cuts.remaining.length !== 29 || orders.length !== 55) {
  throw new Error(`Unexpected counts: reps=${cuts.remaining.length} orders=${orders.length}`);
}

// Build initial baseline coverage.jsonl
const lines = [];
const add = obj => lines.push(JSON.stringify(obj));

// Record baseline shared physical exclusions m <= 33 (d <= 27) for all 55 orders
for (const [a, b] of orders) {
  const rep = [Math.min(a, b), Math.max(a, b)];
  add({
    rep,
    order: [a, b],
    phase: "all4",
    pin_range: [0, 33],
    max_contact_depth: 27,
    max_graph_depth: 20,
    test_type: "baseline_shared_physical",
    outcome: "excluded",
    evidence: "research/canonical_cuts.json#widths",
  });
}

// Record baseline deeper fixed physical exclusions from canonical_cuts.json
// (5,9): d=26..28 (m=32..34) tested; d=29 (m=35) NOT tested
for (const ord of [[5, 9], [9, 5]]) {
  add({
    rep: [5, 9],
    order: ord,
    phase: "all4",
    pin_range: [32, 34],
    max_contact_depth: 28,
    max_graph_depth: 29,
    test_type: "baseline_fixed_contact_24",
    outcome: "excluded",
    evidence: "research/canonical_cuts.json#extensions[3]",
  });
}
// (3,10): d=26..45 (m=32..51) tested; d=46 (m=52) NOT tested
for (const ord of [[3, 10], [10, 3]]) {
  add({
    rep: [3, 10],
    order: ord,
    phase: "all4",
    pin_range: [32, 51],
    max_contact_depth: 45,
    max_graph_depth: 46,
    test_type: "baseline_reference310_contact_24",
    outcome: "excluded",
    evidence: "research/canonical_cuts.json#reference",
  });
}

const outPath = path.join(__dirname, "coverage.jsonl");
fs.writeFileSync(outPath, lines.join("\n") + "\n", "utf8");

// Export compact problem data for Rust engine (alphabet transitions, physical ok masks, 21 blocks, wave control)
const bw = require(path.join(repoRoot, "research", "backward_wave.cjs"));
const L = [], M = new Map(), lookup = new Map();
for (let u = -1; u <= 10; u++)
  for (let F = 0; F <= 1; F++)
    for (let r = 0; r <= 1; r++)
      for (let h = 0; h <= 1; h++)
        for (let e = 0; e <= 2; e++) {
          const z = [u, F, r, h, e];
          const ps = bw.lifts(z);
          if (!ps.length) continue;
          const key = [u, F, h, ...ps].join();
          if (!M.has(key)) { M.set(key, L.length); L.push(z); }
          lookup.set(z.join(), M.get(key));
        }
if (lookup.size !== 248 || L.length !== 128) throw new Error("alphabet size mismatch");

const T = new Array(128 * 64).fill(0);
const mask = new Array(128).fill(0);
const phys = bw.physical3();
const ok = new Array(128).fill(0);
const okOpp = new Array(128).fill(0);
const oppClass = new Array(128).fill(-1);
const flipZ = ([u, F, r, h, e]) => [9 - u, 1 - F, 1 - r, 1 - h, e === 2 ? 2 : 1 - e];

const seen = new Set();
for (const [s, i] of lookup) {
  const z = s.split(",").map(Number);
  const ps = bw.lifts(z);
  const oz = flipZ(z);
  const oi = lookup.get(oz.join());
  if (oi === undefined) throw new Error("missing opposite class");
  if (oppClass[i] !== -1 && oppClass[i] !== oi) throw new Error("oppClass not well-defined");
  oppClass[i] = oi;

  let a = 0, ao = 0;
  for (let k = 0; k < 4; k++) {
    if (phys[k].some(([_x, _y, [u, F, r, h, f]]) => z[0] === u && z[1] === F && z[2] === r && z[3] === h && (z[4] === f || z[4] === 2))) a |= 1 << k;
    if (phys[k].some(([_x, _y, [u, F, r, h, f]]) => oz[0] === u && oz[1] === F && oz[2] === r && oz[3] === h && (oz[4] === f || oz[4] === 2))) ao |= 1 << k;
  }
  if (seen.has(i)) {
    if (ok[i] !== a || okOpp[i] !== ao) throw new Error("ok mismatch");
  }
  ok[i] = a;
  okOpp[i] = ao;

  for (let j = 0; j < ps.length; j++) {
    const p = ps[j];
    mask[i] |= 1 << p;
    for (let y = 0; y < 19; y++) {
      const next = bw.undo(z, p, y).map(w => lookup.get(w.join()));
      if (next.length > 2 || next.includes(undefined)) throw new Error("bad undo");
      const key = (i << 6) + (j << 5) + y;
      let val = 0;
      for (let q = next.length - 1; q >= 0; q--) val = (val << 8) + 1 + next[q];
      if (seen.has(i) && T[key] !== val) throw new Error("T mismatch");
      T[key] = val;
    }
  }
  seen.add(i);
}

// Verify okOpp[i] === ok[oppClass[i]]
for (let i = 0; i < 128; i++) {
  if (okOpp[i] !== ok[oppClass[i]]) throw new Error("okOpp consistency failure");
}

// Encode the 21 blocks into 128-class indices
const W_encoded = blocks.map(b => b.demands.map(z => lookup.get(z.join())));
// Also encode true ring demands for d=0..5 (cols 9..4) as control
const waveControl = [];
for (let d = 0; d <= 5; d++) {
  const col = 9 - d;
  const row = [];
  for (let t = 0; t < 48; t++) {
    const w = bw.waves[t % 24];
    const z = [w.u[col], w.F[col], w.b[col + 1], w.H[col + 1], w.p[col + 1] === 9 ? w.f[col] : 2];
    row.push(lookup.get(z.join()));
  }
  waveControl.push(row);
}

// Also build uncompressed 248-letter table for cross-check / witness reconstruction
const letters248 = [];
const lookup248 = new Map();
for (const [s] of lookup) {
  const z = s.split(",").map(Number);
  lookup248.set(s, letters248.length);
  letters248.push(z);
}

const modelData = {
  hashes: {
    canonical_cuts_json: sha256(cutsPath),
    clock_blocks_21_json: sha256(blocksPath),
  },
  remaining: cuts.remaining,
  mask,
  ok,
  okOpp,
  oppClass,
  T,
  W: W_encoded,
  waveControl,
  phys_raw: phys,
  classReps: L,
};

fs.mkdirSync(path.join(__dirname, "certificates"), { recursive: true });
fs.mkdirSync(path.join(__dirname, "witness"), { recursive: true });
fs.mkdirSync(path.join(__dirname, "checkpoints"), { recursive: true });
fs.mkdirSync(path.join(__dirname, "logs"), { recursive: true });
fs.mkdirSync(path.join(__dirname, "src"), { recursive: true });
fs.writeFileSync(path.join(__dirname, "model_data.json"), JSON.stringify(modelData), "utf8");

// Write plain-text model_data.txt for zero-dependency Rust engine
const txt = [];
txt.push(mask.join(" "));
txt.push(ok.join(" "));
txt.push(okOpp.join(" "));
txt.push(oppClass.join(" "));
txt.push(T.join(" "));
txt.push(String(W_encoded.length));
for (const row of W_encoded) txt.push(row.join(" "));
txt.push(String(waveControl.length));
for (const row of waveControl) txt.push(row.join(" "));
fs.writeFileSync(path.join(__dirname, "model_data.txt"), txt.join("\n") + "\n", "utf8");

console.log("Ledger initialized:", lines.length, "entries");
console.log("Verified 29 reps / 55 orders against brief partition.");
console.log("Model data written with 128 classes, oppClass verified, 21 blocks encoded.");
console.log("Hashes:", JSON.stringify(modelData.hashes));
