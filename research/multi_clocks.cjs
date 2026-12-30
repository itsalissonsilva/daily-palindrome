// Verify phase complement symmetry and track the first departure from
// the shorter search's suffix layers in a putative longer return.
'use strict';
const fs = require('node:fs');
const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const {domain, successors, id, step, tile} = require('./return_suffix.cjs');
const raw = fs.readFileSync('.tmp/our_lattice.json');
assert.equal(crypto.createHash('sha256').update(raw).digest('hex'),
             require('./return_results.json').lattice_sha256);
const L = JSON.parse(raw).layers.map(a => new Set(a));
const flip = x => 19**10 - 1 - x;
const comp = a => new Set([...a].map(flip));
const U = L.slice(0,4).concat(L.slice(0,4).map(comp));
for (let p=0; p<4; p++) {
    assert.deepEqual(comp(domain(p)),new Set(domain(p+4)));
}
for (let i=0; i<=6; i++) assert.deepEqual(U[i],L[i]);

// Independently compute the cut after one tile and its image under another.
function back(pairSet,y) {
    const out = new Set();
    for (const s of pairSet) {
        const z = Math.floor(s/48), w = s%48, u = Math.floor(z/4)-1;
        for (const a of (u<0 || u>9 ? [9] : [u,u+9]))
            for (const i of step[z][y])
                for (const j of step[w][a]) out.add(48*i+j);
    }
    return out;
}
let F = new Set([id(4,1,0),id(9,0,0)].map(w=>48*id(5,1,1)+w));
for (const y of tile.slice(0,-1).reverse()) F = back(F,y);
const expected=[id(-1,1,0),id(4,0,0),id(5,1,1),id(8,0,1),id(10,0,1)];
assert.deepEqual(F,new Set(expected.map(w=>48*id(8,1,0)+w)));
let G = F;
for (const y of tile.slice().reverse()) G = back(G,y);
assert.deepEqual(F,G);

const live=[U[0]], edges=[], diff=[0], cache=U.map(()=>new Map());
for (let r=0; r<14; r++) {
    const p=r%8, next=new Set(), map=new Map();
    for (const x of live[r]) {
        if (!cache[p].has(x)) cache[p].set(x,successors(x,p,U[(p+1)%8]));
        const ys=cache[p].get(x);
        map.set(x,ys);
        for (const y of ys) next.add(y);
    }
    edges.push(map);
    live.push(next);
    diff.push([...next].filter(y=>!L[r+1].has(y)).length);
}
const needed={};
for (const depth of [7,8,9,10,11,12,13,14]) {
    let bad=new Set();
    for (let r=depth; r>=0; r--) {
        const prev=new Set();
        for (const x of live[r]) {
            if (!L[r].has(x) || (r<depth && [...edges[r].get(x)].some(y=>bad.has(y))))
                prev.add(x);
        }
        bad=prev;
    }
    needed[depth]=[...bad].sort((a,b)=>a-b);
}
const out={phases:U.map(s=>s.size),reachable:live.map(s=>s.size),diff,needed};
fs.writeFileSync('.tmp/multi_clocks.json',JSON.stringify(out));
console.log(out.phases, out.reachable, out.diff);
console.log(Object.entries(needed).map(([k,v])=>[k,v.length]));
