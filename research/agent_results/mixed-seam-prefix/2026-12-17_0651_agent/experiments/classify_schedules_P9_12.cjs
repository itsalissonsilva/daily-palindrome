"use strict";

// 20% Compute Allocation — Complete Base-10 Growth Schedule Classification (P = 1..12)!
// Verifies P = 1..8 as positive/negative control (must recover EXACTLY {GS, GSSS, GGGSSSS, GSGSGSS})
// and exhaustively classifies ALL primitive base-10 growth schedules of periods P = 9, 10, 11, 12
// (56 + 99 + 186 + 335 = 676 brand-new primitive necklaces) up to K = 8 physical exterior columns!
//
// Exact necessary condition: every infinite physical base-10 reverse-and-add orbit following
// periodic length-growth schedule S in {G, S}^P MUST project onto a non-empty bidirectional core
// of the K-column pair-sum transition graph for every K = 1, 2, ...
// Empty core at any K is a 100% airtight impossibility proof for that (schedule, outer cycle)!

const fs = require("fs");
const path = require("path");

const RUN = path.resolve(__dirname, "..");
const EV = path.join(RUN, "evidence");
const OUT_JSON = path.join(EV, process.argv[5] || "classify_schedules_P1_12.json");
const COV_JSONL = path.join(EV, "coverage.jsonl");

function check(cond, msg) {
    if (!cond) throw new Error(msg);
}

function isPrimitive(s) {
    const n = s.length;
    for (let d = 1; d < n; d++) {
        if (n % d === 0 && s.slice(0, d).repeat(n / d) === s) return false;
    }
    return true;
}

function canonicalRot(s) {
    let best = s;
    for (let i = 1; i < s.length; i++) {
        const r = s.slice(i) + s.slice(0, i);
        if (r < best) best = r;
    }
    return best;
}

function primitiveNecklaces(P) {
    const seen = new Set();
    const out = [];
    const total = 1 << P;
    for (let mask = 0; mask < total; mask++) {
        let s = "";
        for (let i = P - 1; i >= 0; i--) s += (mask & (1 << i)) ? "S" : "G";
        if (!isPrimitive(s)) continue;
        const c = canonicalRot(s);
        if (!seen.has(c)) {
            seen.add(c);
            out.push(c);
        }
    }
    out.sort();
    return out;
}

function outerTransitions(a, st) {
    const res = [];
    for (let c = 0; c <= 1; c++) {
        if (st === "G") {
            if (a + c >= 10) res.push(1 + (a % 10));
        } else {
            if (a + c <= 9) res.push(2 * a + c);
        }
    }
    return res;
}

function findOuterCycles(sched) {
    const P = sched.length;
    const uniq = new Map();
    for (let a0 = 1; a0 <= 18; a0++) {
        // Compute reachable states at each step from a0, then backtrack
        const reach = Array.from({ length: P + 1 }, () => new Set());
        reach[0].add(a0);
        for (let t = 0; t < P; t++) {
            const st = sched[t];
            for (const a of reach[t]) {
                for (const na of outerTransitions(a, st)) reach[t + 1].add(na);
            }
        }
        if (!reach[P].has(a0)) continue;

        // Backward filter to states that can reach a0 at step P
        const canEnd = Array.from({ length: P + 1 }, () => new Set());
        canEnd[P].add(a0);
        for (let t = P - 1; t >= 0; t--) {
            const st = sched[t];
            for (const a of reach[t]) {
                for (const na of outerTransitions(a, st)) {
                    if (canEnd[t + 1].has(na)) canEnd[t].add(a);
                }
            }
        }

        const pathArr = new Array(P);
        function dfs(t, cur) {
            if (t === P) {
                if (cur === a0) {
                    const key = pathArr.join(",");
                    if (!uniq.has(key)) uniq.set(key, pathArr.slice());
                }
                return;
            }
            pathArr[t] = cur;
            const st = sched[t];
            const nexts = outerTransitions(cur, st);
            // Deduplicate nexts (e.g. a=10, c=0,1 both give 1)
            const seenNext = new Set();
            for (const na of nexts) {
                if (!seenNext.has(na) && canEnd[t + 1].has(na)) {
                    seenNext.add(na);
                    dfs(t + 1, na);
                }
            }
        }
        dfs(0, a0);
    }
    return Array.from(uniq.values());
}

// Fast integer-packed K-column physical exterior transition
// State code = sum_{j=0}^{K-1} pv[j] * 19^j (exact in IEEE-754 Number for K <= 12 since 19^12 < 2.3e15 < 2^53)
const POW19 = [1];
for (let i = 1; i <= 12; i++) POW19.push(POW19[i - 1] * 19);

const pvBuf = new Int32Array(12);
const loBuf = new Int32Array(12);
const hiBuf = new Int32Array(12);

function colStepCodes(code, K, isG, outArr) {
    outArr.length = 0;
    let tmp = code;
    let f = 0;
    for (let j = 0; j < K; j++) {
        const d = tmp % 19;
        tmp = (tmp - d) / 19;
        pvBuf[j] = d;
        const v = d + f;
        if (v >= 10) {
            loBuf[j] = v - 10;
            f = 1;
        } else {
            loBuf[j] = v;
            f = 0;
        }
    }
    for (let r = 0; r <= 1; r++) {
        let b = r;
        for (let j = K - 1; j >= 0; j--) {
            const v = pvBuf[j] + b;
            if (v >= 10) {
                hiBuf[j] = v - 10;
                b = 1;
            } else {
                hiBuf[j] = v;
                b = 0;
            }
        }
        if (isG) {
            if (b !== 1) continue;
            let nc = 1 + loBuf[0];
            for (let j = 1; j < K; j++) {
                nc += (hiBuf[j - 1] + loBuf[j]) * POW19[j];
            }
            outArr.push(nc);
        } else {
            if (b !== 0) continue;
            let nc = 0;
            for (let j = 0; j < K; j++) {
                nc += (hiBuf[j] + loBuf[j]) * POW19[j];
            }
            outArr.push(nc);
        }
    }
}

// Compute exact bidirectional periodic core of candidate sets `cand[0..P-1]`
// (every surviving state lies on an infinite bidirectional walk, i.e., >=1 incoming and >=1 outgoing edge)
function trimCore(cand, sched, K) {
    const P = sched.length;
    const isGArr = Array.from(sched, ch => ch === "G");

    // Assign compact 0..n-1 IDs per slice
    const idMaps = cand.map(arr => {
        const m = new Map();
        for (let i = 0; i < arr.length; i++) m.set(arr[i], i);
        return m;
    });

    // Build flat edge lists per slice t: (u_idx, v_idx)
    const outE = Array.from({ length: P }, () => []);
    const inDeg = cand.map(arr => new Int32Array(arr.length));
    const outDeg = cand.map(arr => new Int32Array(arr.length));
    const tmpNext = [];

    for (let t = 0; t < P; t++) {
        const nt = (t + 1) % P;
        const nextMap = idMaps[nt];
        const isG = isGArr[t];
        const arr = cand[t];
        const edges = outE[t];
        for (let u = 0; u < arr.length; u++) {
            colStepCodes(arr[u], K, isG, tmpNext);
            let prevV = -1;
            for (let k = 0; k < tmpNext.length; k++) {
                const v = nextMap.get(tmpNext[k]);
                if (v !== undefined && v !== prevV) {
                    prevV = v;
                    edges.push(u, v);
                    outDeg[t][u]++;
                    inDeg[nt][v]++;
                }
            }
        }
    }

    // Build reverse adjacency only for peeling
    const alive = cand.map((arr, t) => {
        const a = new Uint8Array(arr.length);
        for (let i = 0; i < arr.length; i++) {
            if (inDeg[t][i] > 0 && outDeg[t][i] > 0) a[i] = 1;
        }
        return a;
    });

    // Iterative exact peeling until fixed point
    let changed = true;
    while (changed) {
        changed = false;
        for (let t = 0; t < P; t++) {
            const nt = (t + 1) % P;
            const aT = alive[t];
            const aN = alive[nt];
            const edges = outE[t];
            const hasOut = new Uint8Array(aT.length);
            const hasIn = new Uint8Array(aN.length);
            for (let i = 0; i < edges.length; i += 2) {
                const u = edges[i], v = edges[i + 1];
                if (aT[u] && aN[v]) {
                    hasOut[u] = 1;
                    hasIn[v] = 1;
                }
            }
            for (let u = 0; u < aT.length; u++) {
                if (aT[u] && !hasOut[u]) { aT[u] = 0; changed = true; }
            }
            for (let v = 0; v < aN.length; v++) {
                if (aN[v] && !hasIn[v]) { aN[v] = 0; changed = true; }
            }
        }
    }

    const res = [];
    for (let t = 0; t < P; t++) {
        const arr = cand[t];
        const aT = alive[t];
        const kept = [];
        for (let u = 0; u < arr.length; u++) {
            if (aT[u]) kept.push(arr[u]);
        }
        res.push(kept);
    }
    return res;
}

function growCore(sched, outer, maxK = 8, capPerSlice = 60000) {
    const P = sched.length;
    let alive = outer.map(a => {
        const arr = [];
        for (let x1 = 0; x1 <= 18; x1++) arr.push(a + 19 * x1);
        return arr;
    });
    alive = trimCore(alive, sched, 2);
    const hist = [{ K: 2, minN: Math.min(...alive.map(a => a.length)), maxN: Math.max(...alive.map(a => a.length)), nodes: alive.map(a => a.length) }];
    if (hist[0].minN === 0) return { survived: false, diedAtK: 2, cappedAtK: null, hist };

    for (let K = 3; K <= maxK; K++) {
        const curMax = Math.max(...alive.map(a => a.length));
        if (curMax * 19 > capPerSlice * 19 && curMax > capPerSlice) {
            hist.push({ K, status: "capped_before_expand", prevMaxN: curMax });
            return { survived: true, diedAtK: null, cappedAtK: K, hist };
        }
        const mul = POW19[K - 1];
        const cand = alive.map(arr => {
            const out = new Array(arr.length * 19);
            let p = 0;
            for (let i = 0; i < arr.length; i++) {
                const base = arr[i];
                for (let x = 0; x <= 18; x++) out[p++] = base + x * mul;
            }
            return out;
        });
        alive = trimCore(cand, sched, K);
        const minN = Math.min(...alive.map(a => a.length));
        const maxN = Math.max(...alive.map(a => a.length));
        hist.push({ K, minN, maxN, nodes: alive.map(a => a.length) });
        if (minN === 0) return { survived: false, diedAtK: K, cappedAtK: null, hist };
    }
    return { survived: true, diedAtK: null, cappedAtK: null, hist };
}

function main() {
    const tAll = Date.now();
    const maxP = Number(process.argv[2] || 12);
    const maxK = Number(process.argv[3] || 8);
    const cap = Number(process.argv[4] || 40000);

    console.log(`=== EXHAUSTIVE BASE-10 GROWTH SCHEDULE CLASSIFICATION (P = 1..${maxP}, maxK = ${maxK}, cap = ${cap}) ===`);
    const byP = [];
    const allSurvivors = [];

    for (let P = 1; P <= maxP; P++) {
        const tP = Date.now();
        const necks = primitiveNecklaces(P);
        let nWithOuter = 0;
        let totalOuterCycles = 0;
        const diedByK = {};
        const pSurvivors = [];

        for (const sched of necks) {
            const outers = findOuterCycles(sched);
            if (outers.length === 0) {
                diedByK[1] = (diedByK[1] || 0) + 1;
                continue;
            }
            nWithOuter++;
            totalOuterCycles += outers.length;

            for (const outer of outers) {
                const res = growCore(sched, outer, maxK, cap);
                if (res.survived) {
                    const rec = {
                        P,
                        sched,
                        numG: Array.from(sched).filter(c => c === "G").length,
                        outer,
                        cappedAtK: res.cappedAtK,
                        lastHist: res.hist[res.hist.length - 1],
                        hist: res.hist,
                    };
                    pSurvivors.push(rec);
                    allSurvivors.push(rec);
                    console.log(`  *** SURVIVOR P=${P}: sched=${sched} (#G=${rec.numG}/${P}) outer=[${outer.join(",")}] last=${JSON.stringify(rec.lastHist)} ***`);
                } else {
                    diedByK[res.diedAtK] = (diedByK[res.diedAtK] || 0) + 1;
                }
            }
        }

        const sec = +((Date.now() - tP) / 1000).toFixed(2);
        const pSummary = {
            P,
            primitiveNecklaces: necks.length,
            schedulesWithOuterCycle: nWithOuter,
            totalOuterCycles,
            diedByK,
            survivorsCount: pSurvivors.length,
            survivors: pSurvivors.map(s => ({ sched: s.sched, numG: s.numG, outer: s.outer, cappedAtK: s.cappedAtK, lastHist: s.lastHist })),
            sec,
        };
        byP.push(pSummary);
        console.log(`P=${String(P).padStart(2)}: necklaces=${String(necks.length).padStart(3)}, withOuter=${String(nWithOuter).padStart(3)}, outerCycles=${String(totalOuterCycles).padStart(4)}, survivors=${pSurvivors.length}, diedByK=${JSON.stringify(diedByK)} [${sec}s]`);

        // Verify exact P=1..8 control right after P=8!
        if (P === 8) {
            const got = allSurvivors.map(s => `${s.sched}:${s.outer.join(",")}`).sort();
            const expect = [
                "GGGSSSS:18,9,10,1,2,4,9",
                "GS:17,8",
                "GSGSGSS:16,7,15,6,13,4,8",
                "GSSS:10,1,2,5",
            ];
            check(JSON.stringify(got) === JSON.stringify(expect), `P=1..8 control mismatch! got=${JSON.stringify(got)} expect=${JSON.stringify(expect)}`);
            console.log(`  [CONTROL PASSED] P=1..8 recovered EXACTLY the 4 canonical base-10 schedules: ${expect.join(" | ")}`);
        }

        // Save incrementally after each P!
        fs.writeFileSync(OUT_JSON, JSON.stringify({
            maxP,
            maxK,
            cap,
            elapsedSec: +((Date.now() - tAll) / 1000).toFixed(2),
            byP,
            allSurvivors,
        }, null, 2));
    }

    const totalSec = +((Date.now() - tAll) / 1000).toFixed(2);
    console.log(`\nDONE P=1..${maxP}: totalSurvivors=${allSurvivors.length} in ${totalSec}s -> ${OUT_JSON}`);

    const covRec = {
        batch_id: `classify_schedules_P1_${maxP}_K${maxK}`,
        family: "base10_general_growth_schedules",
        P_range: [1, maxP],
        maxK,
        total_primitive_necklaces: byP.reduce((a, b) => a + b.primitiveNecklaces, 0),
        total_outer_cycles: byP.reduce((a, b) => a + b.totalOuterCycles, 0),
        survivors: allSurvivors.map(s => ({ P: s.P, sched: s.sched, numG: s.numG, outer: s.outer, cappedAtK: s.cappedAtK })),
        elapsed_sec: totalSec,
    };
    fs.appendFileSync(COV_JSONL, JSON.stringify(covRec) + "\n");
}

main();
