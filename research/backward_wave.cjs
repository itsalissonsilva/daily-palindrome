"use strict";

// A cyclic graph has one array of [source, destination, letter] edges
// per pair time. Vertex numbers have meaning only within one time slice.
function check(x, msg = "failed verification") {
    if (!x) throw new Error(msg);
}
const tau = u => u === -1 ? 10 : u === 10 ? -1 : u;
const tile = [9,11,14,12,14,11,9,7,4,6,4,7];
function cyclic(a) {
    let bit = 0;
    return a.concat(a).map(x => bit = +(x + bit >= 10)).slice(a.length);
}
function ring(p) {
    const reverse = a => cyclic(a.slice().reverse()).reverse();
    const f = cyclic(p), b = reverse(p);
    const u = p.map((x,i) => x+f[i]-10*b[i]);
    const q = u.map((x,i) => u[(i+11)%12]+tau(x));
    const F = cyclic(q), H = reverse(q);
    const y = q.map((x,i) => (x+F[(i+11)%12])%10+(x+H[(i+1)%12])%10);
    return {p,f,b,u,q,F,H,y};
}
const waves = [];
for (let t=0; t<48; t++) waves.push(ring(t ? waves[t-1].y : tile));
check(String(waves[47].y) === String(tile));
for (let t=0; t<48; t++) {
    for (const field of ["p","u","q","f","b","F","H"]) {
        for (let i=0; i<12; i++)
            check(waves[t][field][i] === waves[(t+8)%48][field][(i+10)%12]);
    }
}
function ref(w,i) {
    const j = (i+1)%12;
    return [w.u[i], w.F[i], w.b[j], w.H[j], w.p[j]===9 ? w.f[i] : 2];
}

// For a right demand (u,F,r,h,e) the two incoming reverse bits are
// r,h. A 2 in e admits either outgoing growth bit at this site.
function lifts([u,F,r,h,e]) {
    const a = [];
    for (let p=0; p<=18; p++) {
        const f = u+10*+(p+r>=10)-p;
        if ((f===0 || f===1) && (e===2 || e===f) && +(p+f>=10)===f)
            a.push(p);
    }
    return a;
}
function undo([u,F,r,h,e],p,y) {
    const b = +(p+r>=10), f = u+10*b-p, l = (y%2)^h;
    const out = [];
    for (let H=0; H<=1; H++) {
        const q = (y-l-h)/2+5*(F+H), v = q-tau(u);
        if (q<0 || q>18 || +(q+l>=10)!==F || +(q+h>=10)!==H) continue;
        if (v< -1 || v>10 || (v===-1 && !l) || (v===10 && l)) continue;
        const z = [v,l,b,H,p===9 ? f : 2];
        if (lifts(z).length) out.push(z);
    }
    return out;
}
const letters = [], codes = new Map(), raw = [], cache = [];
function encode(z) {
    const key = z.join();
    if (!codes.has(key)) {
        codes.set(key, letters.length);
        letters.push(z);
        raw.push(lifts(z));
    }
    return codes.get(key);
}
function step(z,p,y) {
    const k = (z*19+p)*19+y;
    return cache[k] ??= undo(letters[z],p,y).map(encode);
}
function seed(pin) {
    return waves.map(w => {
        const z = ref(w,pin), prior = ref(w,(pin+11)%12);
        check(lifts(z).includes(w.p[pin]));
        const options = undo(z,w.p[pin],w.y[pin]);
        check(options.length===1 && String(options[0])===String(prior));
        return [[0,0,encode(prior)]];
    });
}

// Only the bi-infinite part is needed, even for eventual right locking.
function trim(G) {
    const n = G.length;
    let changed = true;
    while (changed) {
        changed = false;
        for (let j=0; j<2*n; j++) {
            const t = j<n ? j : 2*n-j-1, side = +(j<n);
            const adj = G[(t+1-2*side+n)%n];
            const keep = new Set(adj.map(e => e[side]));
            const a = G[t].filter(e => keep.has(e[1-side]));
            if (a.length!==G[t].length) {
                G[t] = a;
                changed = true;
            }
        }
    }
    return G;
}

function index(m,k) {
    if (!m.has(k)) m.set(k,m.size);
    return m.get(k);
}
function expand(G, tag=false) {
    const ids = G.map(() => new Map());
    const values = G.map(g => {
        const m = new Map();
        for (const [x,y,z] of g) {
            if (!m.has(x)) m.set(x,new Set());
            for (const p of raw[z]) m.get(x).add(p);
        }
        return m;
    });
    const out = G.map((g,t) => {
        const j = (t+1)%G.length, a = [];
        for (const [x,y,z,mark] of g)
            for (const p of raw[z])
                for (const q of values[j].get(y))
                    for (const s of step(z,p,q))
                        a.push([index(ids[t],19*x+p),index(ids[j],19*y+q),s,tag ? (mark??0)*19+p : mark]);
        return a;
    });
    return trim(out);
}

// Merge exact duplicates of incoming or outgoing labelled neighborhoods.
function merge(G) {
    const n = G.length;
    for (let d=0; d<5; d++) {
        const l = d%2;
        let changed = false;
        for (let j=0; j<n; j++) {
            const t = l ? j : n-1-j, other = (t+2*l-1+n)%n;
            const groups = new Map(), ids = new Map(), rep = new Map();
            for (const e of G[t]) {
                const x = e[l];
                check(e[2]<4096 && e[1-l]<800000);
                if (!groups.has(x)) groups.set(x,new Set());
                groups.get(x).add(e[1-l]*4096+e[2]);
            }
            for (const [x,a] of groups) {
                const k = Array.from(a).sort().join();
                if (!ids.has(k)) ids.set(k,x);
                rep.set(x,ids.get(k));
            }
            if (ids.size===groups.size) continue;
            changed = true;
            G[t] = G[t].filter(e => rep.get(e[l])===e[l]);
            const have = new Set();
            G[other] = G[other].filter(e => {
                e[1-l] = rep.get(e[1-l]);
                check(e[0]<800000 && e[1]<800000 && e[2]<4096);
                const k = (e[0]*800000+e[1])*4096+e[2];
                if (have.has(k)) return false;
                have.add(k);
                return true;
            });
        }
        if (!changed && d>0) break;
    }
    return G;
}

// Build the physical strip independently from the units end. The
// initial graph remembers both free reverse inputs on every edge.
function physical3() {
    const arcs = [];
    for (let x=0; x<=18; x++) for (let y=0; y<=18; y++) {
        for (let r=0; r<=1; r++) for (let h=0; h<=1; h++) {
            const p = [17,x,y], q = [], next = [];
            let high = r;
            for (let j=2; j>=0; j--) {
                q[j+1] = (p[j]+high)%10;
                high = +(p[j]+high>=10);
            }
            q[0] = 1; // The new leading digit after the growth.
            let f = 0;
            for (let j=0; j<3; j++) {
                q[j] += (p[j]+f)%10;
                f = +(p[j]+f>=10);
            }
            high = h;
            for (let j=2; j>=0; j--) {
                next[j] = (q[j]+high)%10;
                high = +(q[j]+high>=10);
            }
            let F = 0;
            for (let j=0; j<3; j++) {
                next[j] += (q[j]+F)%10;
                F = +(q[j]+F>=10);
            }
            if (next[0]===17)
                arcs.push([x+19*y,next[1]+19*next[2],[q[3]+f-r,F,r,h,f]]);
        }
    }
    const cycle = [279,5,215,331];
    const core = trim([arcs])[0];
    check(core.length===8 && core.every(e => cycle.includes(e[0]) &&
            e[1]===cycle[(cycle.indexOf(e[0])+1)%4]));
    return cycle.map(x => core.filter(e => e[0]===x));
}

function grow(A) {
    const ids = A.map(() => new Map());
    const out = A.map((g,t) => {
        const a = [];
        for (const [x,y,[u,F,b,H,f]] of g) {
            for (let p=0; p<=18; p++) for (let r=0; r<=1; r++) {
                if (+(p+r>=10)!==b) continue;
                const ff = +(p+f>=10), v = p+ff-10*b;
                const q = u+tau(v);
                for (let h=0; h<=1; h++) {
                    if (+(q+h>=10)!==H) continue;
                    const next = (q+F)%10+(q+h)%10;
                    a.push([index(ids[t],19*x+p),index(ids[(t+1)%4],19*y+next),
                            [v,+(q+F>=10),r,h,ff]]);
                }
            }
        }
        return a;
    });
    return trim(out);
}
function number(G) {
    return G.map(g => {
        const m = new Map();
        for (const e of g) index(m,e[0]);
        return m;
    });
}

function matches([u,F,r,h,e],z) {
    return u===z[0] && F===z[1] && r===z[2] && h===z[3] && (e===2 || e===z[4]);
}

// Advance sets of compatible vertex pairs using bit vectors. No
// periodicity assumption on the intervening columns is needed.
function meet(G,A,shift,limit=48) {
    const L = number(A), D = number(G);
    const stride = Math.ceil(Math.max(...L.map(m => m.size))/32);
    const sizes = D.map(m => m.size);
    const start = sizes.indexOf(Math.min(...sizes));
    const rows = A.map((g,t) => letters.map(z => {
        const a = [];
        for (const [x,y,s] of g) if (matches(z,s))
            a.push(L[t].get(x),L[(t+1)%4].get(y));
        return new Uint32Array(a);
    }));
    const history = [];
    let source = new Uint32Array(stride*sizes[start]).fill(0xffffffff);
    for (let k=0; k<limit; k++) {
        const t=(start+k)%48, j=(t+1)%48, table = rows[(t+shift)%4];
        const dest = new Uint32Array(stride*sizes[j]);
        let count = 0;
        for (const [x,y,z] of G[t]) {
            const a = stride*D[t].get(x), b = stride*D[j].get(y);
            const v = table[z];
            for (let i=0; i<v.length; i+=2) {
                const p = v[i], q = v[i+1];
                if (!(source[a+(p>>>5)] & (1<<(p&31)))) continue;
                const pos = b+(q>>>5), bit = 1<<(q&31);
                if (dest[pos]&bit) continue;
                dest[pos] |= bit;
                count++;
            }
        }
        history.push(count);
        if (!count) break;
        source = dest;
    }
    return {start,history};
}

// Direct forward checks with the original column arithmetic.
function controls() {
    for (let pin=0; pin<12; pin++) seed(pin);
    for (let p=0; p<=18; p++) for (let d=0; d<10; d++)
        for (let f0=0; f0<=1; f0++) for (let l=0; l<=1; l++)
            for (let r=0; r<=1; r++) for (let h=0; h<=1; h++) {
                const f = +(p+f0>=10), b = +(p+r>=10);
                const q = d+(p+f0)%10, F = +(q+l>=10), H = +(q+h>=10);
                const y = (q+l)%10+(q+h)%10;
                const v = d+f0-b;
                // An impossible previous mixed run is rejected locally.
                if ((v===-1 && !l) || (v===10 && l)) continue;
                const prior = [v,l,b,H,p===9 ? f : 2];
                if (!lifts(prior).length) continue;
                for (const e of [f,2]) {
                    const z = [p+f-10*b,F,r,h,e];
                    check(lifts(z).includes(p));
                    check(undo(z,p,y).some(a => String(a)===String(prior)));
                }
            }
    // Follow the entire periodic reference through the same product code.
    const A = waves.slice(0,4).map(() => []);
    for (let t=0; t<48; t++) {
        const w = waves[t];
        A[t%4].push([t,(t+1)%48,[w.u[0],w.F[0],w.b[1],w.H[1],w.f[0]]]);
    }
    const G = seed(1);
    check(meet(G,A,0,96).history.every(x => x>0));
    // The reference trace must still lift after a series of reductions.
    let B = G;
    for (let i=1; i<=4; i++) {
        B = merge(expand(B));
        const j = 12-i;
        for (let t=0; t<48; t++) {
            const w = waves[t], k = (j+1)%12;
            A[t%4][Math.floor(t/4)][2] = [w.u[j],w.F[j],w.b[k],w.H[k],w.f[j]];
        }
        check(meet(B,A,0,96).history.every(x => x>0));
    }
}

// Keep the first free column as a tag, with no merging of tagged paths.
function marked(pin,depth=8) {
    let G = seed(pin);
    for (let i=0; i<depth; i++) G = expand(G,i===0);
    const changes = [];
    const j = (pin+11)%12;
    for (let t=0; t<48; t++) {
        const p = waves[t].p[j];
        const opts = new Set(G[t].map(e => e[3]));
        check(opts.delete(p));
        if (opts.size) changes.push([t,p,...opts]);
    }
    return changes;
}
function pulses(depth=8){
    let G = seed(0);
    for (let i=0; i<depth; i++) G = expand(G,i===0);
    return [5,29].map(start => {
        let nodes = new Map(G[start].map(e => [e[0],new Set([0])]));
        for (let d=0; d<3; d++) {
            const t = start+d, next = new Map();
            for (const [x,y,z,p] of G[t]) if (nodes.has(x)) {
                if (!next.has(y)) next.set(y,new Set());
                for (const mask of nodes.get(x))
                    next.get(y).add(mask | (+(p!==waves[t].p[11])<<d));
            }
            nodes = next;
        }
        return Array.from(new Set(Array.from(nodes.values()).flatMap(x=>[...x]))).sort();
    });
}
function fourCuts() {
    // Cut records determine u,f,F,h. The permitted reverse growth
    // inputs form a mask. The high output digit equals u-f+b.
    const entries = [], ids = new Map(), tables = [];
    function intern(z) {
        const k = z.join();
        if (!ids.has(k)) {
            ids.set(k,entries.length);
            entries.push(z);
        }
        return ids.get(k);
    }
    const start = intern([8,1,0,1,3]);
    for (const [u,f,F,H,mask] of entries) {
        const row = Array.from({length:19},()=>[]);
        for (let p=0; p<=18; p++) {
            const opts = new Map();
            for (let r=0; r<=1; r++) {
                const b = +(p+r>=10);
                if (!(mask & (1<<b))) continue;
                const q = u-f+b+(p+f)%10;
                for (let h=0; h<=1; h++) {
                    if (+(q+h>=10)!==H) continue;
                    const y = (q+F)%10+(q+h)%10, ff=+(p+f>=10);
                    const z = [p+ff-10*b,ff,+(q+F>=10),h,1<<r];
                    if (opts.has(y)) {
                        const old = opts.get(y);
                        for (let i=0; i<4; i++) check(old[i]===z[i]);
                        old[4] |= z[4];
                    } else opts.set(y,z);
                }
            }
            for (const [y,z] of opts) row[p].push([y,intern(z)]);
        }
        tables.push(row);
    }
    check(entries.length===84);
    const cuts = [[start,start,start,start]], seen = new Set([cuts[0].join()]);
    for (const [a,b,c,d] of cuts) {
        for (let p=0; p<=18; p++)
            for (const [x,i] of tables[a][p])
                for (const [y,j] of tables[b][x])
                    for (const [z,k] of tables[c][y])
                        for (const [r,l] of tables[d][z]) if (r===p) {
                            const word = [i,j,k,l], key = word.join();
                            if (!seen.has(key)) {
                                seen.add(key);
                                cuts.push(word);
                            }
                        }
    }
    check(cuts.length===22599);
    const A = [[],[],[],[]];
    cuts.forEach((row,id) => row.forEach((i,t) => {
        const [u,f,F,h,bits] = entries[i];
        for (let r=0;r<=1;r++) if (bits & (1<<r))
            A[t].push([id,id,[u,F,r,h,f]]);
    }));
    return A;
}

function markMerge(G) {
    // Use a local codebook for the combination of demand and retained pair.
    const keys = G.map(g => {
        const ids = new Map(), decode = [];
        for (const e of g) {
            const i = index(ids,512*e[3]+e[2]);
            if (i===decode.length) decode.push(e[2]);
            e[2] = i;
        }
        return decode;
    });
    merge(G);
    G.forEach((g,t) => {for (const e of g) e[2]=keys[t][e[2]];});
    return G;
}
function twoColumns(n) {
    let G = seed(1);
    for (let i=0; i<n; i++) G = markMerge(expand(G,i<2));
    if (n===18) check(G.reduce((a,g)=>a+g.length,0)===1052366);
    const alternatives = {5:169,6:267,7:232,11:351,12:178,13:291};
    const variable = [];
    for (let t=0; t<48; t++) {
        const opts = new Set(G[t].map(e=>e[3]));
        check(opts.delete(19*waves[t].p[0]+waves[t].p[11]));
        if (opts.size) {
            const alt = alternatives[t%24];
            check(opts.size===1 && opts.has(t<24 ? alt : 360-alt));
            variable.push(t);
        }
    }
    check(variable.join()==='5,6,7,11,12,13,29,30,31,35,36,37');
    const halves = [];
    for (const base of [5,29]) {
        let nodes = new Map(G[base].map(e=>[e[0],new Set([""])]));
        for (let t=base; t<=base+8; t++) {
            const next = new Map();
            for (const [x,y,z,p] of G[t]) if (nodes.has(x)) {
                if (!next.has(y)) next.set(y,new Set());
                const a = waves[t].p[0], b = waves[t].p[11];
                const key = (Math.floor(p/19)===a ? "0":"1")+(p%19===b ? "0":"1");
                for (const prefix of nodes.get(x)) next.get(y).add(prefix+key);
            }
            nodes = next;
        }
        const rows = new Set(Array.from(nodes.values()).flatMap(s=>[...s]));
        halves.push(Array.from(rows).sort());
    }
    check(halves[0].join()===halves[1].join());
    return halves[0];
}

// Does any cut with repeating (u,F,h,f) feed the right graph?
// Keep r free. Require compatible growth bits only where right 9s demand them.
function periodicDemand(G,d,start,limit) {
    const ids = new Map();
    const signature = letters.map(([u,F,r,h,e]) => index(ids,[u,F,h].join()));
    const next = G.map(g => {
        const m = new Map();
        for (const [x,y,z] of g) {
            if (!m.has(x)) m.set(x,[]);
            m.get(x).push([y,signature[z],letters[z][4]]);
        }
        return m;
    });
    const a = Array(d).fill(-1), f = Array(d).fill(2), hist=Array(limit).fill(0);
    function walk(x,k) {
        if (k===limit) return true;
        const i = k%d, old=a[i], prev=f[i];
        for (const [y,v,e] of next[(start+k)%48].get(x)) {
            if (old!==-1 && old!==v) continue;
            if (prev!==2 && e!==2 && prev!==e) continue;
            hist[k]++;
            a[i] = v;
            f[i] = e===2 ? prev : e;
            if (walk(y,k+1)) return true;
            a[i] = old;
            f[i] = prev;
        }
        return false;
    }
    for (const x of next[start].keys()) if (walk(x,0)) return null;
    return hist;
}

// The full run is deterministic. "local" skips the two large graph runs.
function verifyAll(full,report) {
    controls();
    const A0 = physical3();
    check(A0.every(g => g.length===2));
    report({odd:marked(1),even:marked(0),masks:pulses()});
    const first = twoColumns(11);
    check(first.length===13);
    report({eleven:first});
    if (!full) return;
    const words = twoColumns(18);
    check(words.join() === [
        "000000000000000000", "000000000000000111", "000000000000010111",
        "000101000000000111", "010001000000000000", "010001000000000111",
        "010001000000010111"
    ].join());
    report({eighteen:words});
    let A = A0;
    for (let k=3; k<8; k++) A = grow(A);
    check(A.map(g=>g.length).join()==="26461,26608,25575,26134");
    let G = seed(1);
    for (let i=1; i<=18; i++) {
        G = merge(expand(G));
        report({depth:i,edges:G.reduce((n,g)=>n+g.length,0)});
    }
    check(G.reduce((n,g)=>n+g.length,0)===987952);
    for (let s=0; s<4; s++) {
        const result = meet(G,A,s);
        check(result.history.at(-1)===0);
        report({shift:s,...result});
    }
    const counts = periodicDemand(G,4,7,10);
    check(counts && counts[9]===0);
    report({period4:counts});
    if (process.argv[2]==='audit') {
        const result = meet(G,fourCuts(),0,16);
        check(result.history.at(-1)===0);
        report({physicalFour:result});
    }
}

function signatures() {
    let G=seed(1);
    for (let i=0; i<11; i++) {
        G=expand(G);
        if (i===1) for (const g of G) for(const e of g) e[3]=e[2];
    }
    const allowed=G.map(g=>new Set(g.map(e=>e[3])));
    const menu = [[],[12,13],[11,12,13],[6,7,12,13],[5,7],
                  [5,7,12,13],[5,7,11,12,13]];
    const alt = {5:169,6:267,7:232,11:351,12:178,13:291};
    const cases = [];
    for (const first of menu) for (const second of menu) {
        const a=[], b=[], demands=[];
        for (let t=0; t<48; t++) {
            const on = (t<24 ? first : second).includes(t%24);
            const code = on ? (t<24 ? alt[t] : 360-alt[t-24]) :
                         waves[t].p[0]*19+waves[t].p[11];
            a.push(Math.floor(code/19));
            b.push(code%19);
        }
        for (let t=0; t<48; t++) {
            const z = ref(waves[t],0), k=(t+1)%48;
            check(lifts(z).includes(a[t]));
            const row = [];
            for (const v of undo(z,a[t],a[k])) if (lifts(v).includes(b[t]))
                for (const w of undo(v,b[t],b[k])) if (allowed[t].has(encode(w))) row.push(w);
            check(row.length===1);
            demands.push(row[0]);
        }
        cases.push({first,second,a,b,demands});
    }
    check(new Set(cases.map(c=>JSON.stringify(c.demands))).size===49);
    return cases;
}
module.exports = {check, waves, lifts, undo, letters, raw, encode, step,
    physical3, grow, seed, merge, expand, number, meet, trim, index, markMerge, fourCuts};
if (require.main===module) {
    if (process.argv[2]==="menus") {
        const cases = signatures();
        const saved = require("./backward_wave_49.json");
        check(JSON.stringify(cases)===JSON.stringify(saved));
        console.log("49 distinct demand histories verified");
    } else verifyAll(process.argv[2]!=="local",x=>console.log(JSON.stringify(x)));
}
