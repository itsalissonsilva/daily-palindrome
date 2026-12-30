"use strict"
// Test consecutive visits in the ten-column projection of RETURN_0001.md.
// The input at the inner cut remains free. A surviving path need not
// extend to a finite reflected middle.
const assert = require("node:assert/strict")
const {carryTable} = require("./outer_carry.cjs")
const {recurrent} = require("./carry_history.cjs")
const saved = require("./return_0001.json")

const key = ([x,y]) => 19*x+y
const F = key([6,15]), I = key([6,18])
const marked = x => x === F || x === I
const visits = saved.visits.map(route => route.map(key))

function projection() {
    const {entries,tables} = carryTable()
    const cuts = [[10,1,0,1,1],[3,1,0,0,3],[2,1,0,0,3],[7,0,0,1,3]]
    let G = cuts.map((cut,t) => {
        const z = entries.findIndex(a => a.join() === cut.join())
        assert(z >= 0)
        return [[(t+1)%4,z]]
    })
    // Keep separate vertex identities even when the visible labels agree.
    let label = [0,1,2,3]
    for (let d=1; d<=10; d++) {
        const h = recurrent(19*G.length,(v,add) => {
            for (const [w,z] of G[Math.floor(v/19)])
                for (const [y,j] of tables[z][v%19]) add(19*w+y,j)
        })
        G = h.G
        label = h.keep.map(v => d<=2 ? 19*label[Math.floor(v/19)]+v%19 : label[Math.floor(v/19)])
        if (d>=6) assert.equal(G.length,saved.sizes[d-6])
    }
    return {G,label}
}

function audit() {
    const {G,label} = projection()
    const seen = new Uint32Array(G.length)
    let stamp = 0
    function advance(group) {
        for (let t=0; t<4; t++) {
            const next = []
            stamp++
            for (const v of group) for (const [w] of G[v]) {
                if (seen[w] === stamp) continue
                seen[w] = stamp
                next.push(w)
            }
            group = next
        }
        return group
    }
    function split(group) {
        const parts = new Map()
        for (const v of group) {
            const k = label[v]
            if (!parts.has(k)) parts.set(k,[])
            parts.get(k).push(v)
        }
        return parts
    }
    // Each group contains exactly the possible endpoints for a fixed
    // history of observed D labels. Never restart at a shared label.
    function follow(group,path,accept) {
        assert(path.length<=7)
        for (const [k,end] of split(advance(group))) {
            const word = path.concat(k)
            if (marked(k)) {
                const i = visits.findIndex(r => r.join() === word.join())
                assert(i>=0)
                accept(i,end)
            } else follow(end,word,accept)
        }
    }
    const start = []
    for (let v=0; v<G.length; v++) if (marked(label[v])) start.push(v)
    const next = visits.map(() => [])
    const triples = new Set()
    for (const [k,group] of split(start)) follow(group,[k],(i,end) => {
        follow(end,[visits[i].at(-1)],(j,mid) => {
            next[i].push(j)
            follow(mid,[visits[j].at(-1)],h => triples.add([i,j,h].join()))
        })
    })
    let byMark = 0, pairs = 0, byPair = 0
    for (const [i,row] of next.entries()) {
        row.sort((a,b) => a-b)
        assert(row.length)
        byMark += visits.filter(r => r[0]===visits[i].at(-1)).length
        pairs += row.length
        for (const j of row) byPair += next[j].length
    }
    const missing = []
    for (const [i,row] of next.entries()) for (const j of row)
        for (const k of next[j]) if (!triples.has([i,j,k].join())) missing.push([i,j,k])
    // The image of all marked vertices under any fixed set of routes is
    // a subset of that set of vertices. Iterated images therefore decrease.
    function avoid(banned) {
        let current = new Set(start)
        const counts = []
        for (let n=0; n<40; n++) {
            counts.push(current.size)
            if (!current.size) return {banned,counts}
            const ends = new Set()
            for (const [k,group] of split(current)) follow(group,[k],(i,end) => {
                if (!banned.includes(i)) for (const v of end) ends.add(v)
            })
            for (const v of ends) assert(current.has(v))
            if (ends.size===current.size) return {banned,counts}
            current = ends
        }
        assert.fail("Unfinished route test")
    }
    const runs = [[3,13],[3,8,13],[3,12,13]].map(avoid)
    assert.deepEqual([byMark,pairs,byPair,triples.size],[130,42,153,104])
    assert.deepEqual(next[0],[3])
    assert.deepEqual(next[3].filter(k => triples.has([0,3,k].join())),[8])
    assert.deepEqual(runs.map(r => r.counts),[
        [283690,37117,24572,18164,15869,15556,15416],
        [283690,23993,4040,2951,1864,1572,1225,466,455,0],
        [283690,22234,7517,3525,2937,2590,1831,1499,1044,0]
    ])
    return {byMark,pairs,byPair,triples:triples.size,next,missing,runs}
}
if (require.main===module) console.log(JSON.stringify(audit()))
