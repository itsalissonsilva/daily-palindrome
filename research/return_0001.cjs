"use strict"
// Run node research/return_0001.cjs to recompute the certificate.
const check=require("node:assert/strict")
const eq=check.deepEqual
const {carryTable}=require("./outer_carry.cjs")
const {recurrent,block}=require("./carry_history.cjs")
const {tables:T,entries:E,outer}=carryTable()
const rows=require("./carry_history.json").short.cases.find(w=>w.bits==="0001").rows
const base=[9,12,11,7], forward=[1,1,1,0], required=[1,0,0,1]
const bound=240,scratch=[new Uint8Array(2*bound+20),new Uint8Array(2*bound+20)]

// Use D,A,B,C for phases 0,1,2,3. Derive the phase cuts, including the
// restriction on the reverse growth bit that passes through 9 at D.
const source=rows.map((p,t)=>{
    let z=outer[t]
    for(let i=3;i<=9;i++) {
        const arcs=T[z][p[i]].filter(([y])=>y===rows[(t+1)%4][i])
        eq(arcs.length,1)
        z=arcs[0][1]
    }
    return z
})
eq(source.map(z=>E[z]),[[10,1,0,1,1],[3,1,0,0,3],[2,1,0,0,3],[7,0,0,1,3]])

function initial() {
    return {G:source.map((z,t)=>[[(t+1)%4,z]]),code:[0,1,2,3],d:0}
}
// Pack each raw prefix as its phase followed by d base-19 digits.
function addColumn({G,code,d}) {
    check(d<10 && 4*19**(d+1)<Number.MAX_SAFE_INTEGER)
    const h=recurrent(19*G.length,(v,add)=>{
        for(const [w,z] of G[Math.floor(v/19)])
            for(const [y,j] of T[z][v%19])add(19*w+y,j)
    })
    return {G:h.G,code:h.keep.map(v=>19*code[Math.floor(v/19)]+v%19),d:d+1}
}
function project({code,d},width) {
    return code.map(v=>Math.floor(v/19**(d-width)))
}
function raw(v) {
    return [...v.toString(19)].map(x=>parseInt(x,19))
}
function restrict(g,allow) {
    const {G,code,d}=g,p=project(g,2)
    const h=recurrent(G.length,(v,add)=>{
        for(const [w,z] of G[v])if(allow(p[v],p[w]))add(w,z)
    })
    return {G:h.G,code:h.keep.map(v=>code[v]),d}
}
function through(g,end) {
    const sizes=[g.G.length]
    while(g.d<end&&g.G.length) {
        g=addColumn(g)
        sizes.push(g.G.length)
    }
    return {g,sizes}
}
const letter=(x,y)=>x*19+y, unit=19**2
const phase=x=>Math.floor(x/unit)
const first=x=>Math.floor((x%unit)/19)
const F=letter(6,15), I=letter(6,18)
const marker=x=>x===F||x===I
const tag=x=>phase(x)?"":x.toString(19)

// Propagate every distinct word from one marker to the next. The separate
// deletion test checks that a component avoiding both is impossible.
function routes(g,hit,encode,limit) {
    const p=project(g,2)
    let frontier=new Map()
    const result=new Set()
    for(let i=0;i<p.length;i++)if(hit(p[i]))frontier.set(i,new Set([encode(p[i])]))
    for(let j=0;frontier.size;j++) {
        check(j<limit,"Unfinished return paths")
        const next=new Map()
        for(const [i,words] of frontier)for(const [v] of g.G[i]) {
            const s=encode(p[v])
            if(hit(p[v])) {
                for(const w of words)result.add(w+s)
            } else {
                if(!next.has(v))next.set(v,new Set())
                const out=next.get(v)
                for(const w of words)out.add(w+s)
            }
        }
        frontier=next
    }
    return [...result].sort()
}

// In the branch without consecutive sixes, project two successive
// 16-pair intervals at D with first two entries 5 and 6.
function thirdColumn(g) {
    const p=project(g,2), x=project(g,3).map(n=>(n%19).toString(19))
    let curr=new Map()
    p.forEach((w,i)=>{if(w===letter(5,6))curr.set(i,new Set([""]))})
    check(curr.size)
    for(let j=0;j<32;j++) {
        const next=new Map()
        for(const [i,words] of curr) for(const [v] of g.G[i]) {
            if(!next.has(v))next.set(v,new Set())
            const out=next.get(v)
            for(const w of words)out.add(w+x[i])
        }
        curr=next
    }
    const all=new Set()
    for(const [v,words] of curr) {
        eq(p[v],letter(5,6))
        for(const w of words)all.add(w)
    }
    const pairs=[...all].sort().map(w=>[w.slice(0,16),w.slice(16)])
    const words=[...new Set(pairs.flat())].sort()
    const edges=pairs.map(pair=>pair.map(w=>words.indexOf(w)))
    eq(edges,[[0,0],[0,1],[1,0],[1,1],[1,2],[2,3],[3,0]])
    return {words:words.map(raw),edges}
}

function structure() {
    const two=through(initial(),2).g
    const six=through(two,6).g
    const heads=routes(six,x=>!phase(x),x=>first(x).toString(19),4)
    eq(heads.filter(w=>w.slice(2,4)==="ef"),["6def6"])
    // A single D marker is enough in the branch where 6 persists.
    const lock=through(restrict(two,x=>phase(x)||x===I),4).g
    const lockRows=[...new Set(project(lock,3))].sort((a,b)=>a-b)
        .map(v=>raw(v%19**3))
    eq(lockRows,[[6,18,4],[13,12,8],[14,15,3],[15,2,9]])
    const avoid=restrict(six,x=>!marker(x))
    eq(avoid.G.length,0)
    const long=through(six,10)
    const paths=routes(long.g,marker,tag,28)
    const visits=paths.map(w=>w.match(/../g).map(raw))
    const excursions=new Set()
    for(const route of visits) {
        let word="6"
        for(const [x] of route.slice(1)) {
            word+=x
            if(x===6){excursions.add(word);word="6"}
        }
        eq(word,"6")
    }
    const alphabet=[...excursions].sort()
    eq(alphabet,["6456","646","656","66","696"])
    const digits=Array.from(new Set(project(long.g,2).filter(v=>!phase(v)))).sort((x,y)=>x-y).map(raw)
    const starts=long.g.code.filter(v=>v>=6*19**9&&v<7*19**9).map(raw)
    // Without 9 the only possible loop outside I is F, (6,13), (4,9).
    const alt=[F,letter(6,13),letter(4,9)]
    const outside=visits.filter(r=>r[0][1]===15 && r.every(([x])=>x!==9))
    eq(outside.map(r=>r.map(([x,y])=>letter(x,y))),[alt.concat(F)])
    const noNine=through(restrict(two,x=>phase(x)||alt.includes(x)),7)
    eq(noNine.g.G.length,0)
    // A quick return 66 has B first sum 14 and C first sum 15.
    const noDouble=through(restrict(two,(x,y)=>
        !(phase(x)===2&&first(x)===14&&first(y)===15)),10)
    eq(restrict(noDouble.g,x=>x!==F).G.length,0)
    const loop=routes(noDouble.g,x=>x===F,x=>(x%unit).toString(19),16)
    eq(loop.length,1)
    const itinerary=loop[0].match(/../g).slice(0,-1).map(raw)
    eq(itinerary.length,16)
    const third=thirdColumn(noDouble.g)
    const bRows=long.g.code.filter(v=>v>=2*19**10&&v<3*19**10).map(v=>raw(v).slice(1))
    return {starts,bRows,certificate:{sizes:long.sizes,digits,visits,alphabet,lockRows,
        noNine:noNine.sizes,noDouble:noDouble.sizes,itinerary,third}}
}

// Scan an arbitrary prefix of a half-line with a uniform low or high tail.
// After a pair at most two more positions have to be stored.
function uniform(prefix,tail,start=0) {
    const p=scratch[0],q=scratch[1]
    p.set(prefix)
    const bit=+(tail===18)
    let n=prefix.length
    for(let k=0;k<bound;k++){
        const t=(k+start)%4
        p[n]=p[n+1]=tail
        let b=bit
        for(let j=n+1;j>=0;j--){
            const z=p[j]+b
            q[j+1]=z%10
            b=+(z>=10)
        }
        if(!t&&b)return k
        q[0]=(base[t]+b)%10
        let f=forward[t]
        for(let j=0;j<n+2;j++){
            const z=p[j]+f
            q[j]+=z%10
            f=+(z>=10)
        }
        check(q[n+1]===tail)
        b=bit
        for(let j=n+1;j>=0;j--){
            const z=q[j]+b
            p[j]=z%10
            b=+(z>=10)
        }
        if(b!==required[t])return k
        f=0
        for(let j=0;j<n+2;j++){
            const z=q[j]+f
            p[j]+=z%10
            f=+(z>=10)
        }
        n+=2
    }
    throw Error("No failure within the bound")
}
function flatTest(L,start=0) {
    return [0,18].map(tail=>{
        const hist=[]
        let example
        for(const p of L) {
            const k=uniform(p,tail,start)
            if(k>=hist.length)example=p
            hist[k]=(hist[k]??0)+1
        }
        return {tail,example,hist:Array.from(hist,k=>k||0)}
    })
}
function verify() {
    const {certificate,starts,bRows}=structure()
    const uniformTails=flatTest(starts)
    const B={count:bRows.length,uniformTails:flatTest(bRows,2)}
    return {...certificate,prefixCount:starts.length,uniformTails,B}
}

const alphabet=["6456","646","656","66","696"]
const fold=d=>d.map((x,i)=>x+d[d.length-1-i])
const wrap=(w,x)=>w.concat(x,w.slice().reverse())
function emit(p,c) {
    const d=[]
    for(const x of p){d.push((x+c)%10);c=+(x+c>=10)}
    return [d,c]
}

// This update takes no decisions about the incoming reverse bits.
function pair(p,t) {
    const [d,r]=emit(p,forward[t])
    const q=fold(d.concat((base[t]+r)%10))
    return fold(emit(q,0)[0])
}
const atB=p=>pair(pair(p,0),1)
const advance=p=>pair(pair(atB(p),2),3)

function firstReturn(p) {
    check(p[0]===6 && p.every((x,i)=>Number.isInteger(x)&&x>=0&&x<=18&&
        x===p[p.length-1-i]&&(2*i!==p.length-1||!(x%2))))
    let word="6"
    for(let j=1;j<=3;j++) {
        p=advance(p)
        word+=p[0].toString(19)
        if(p[0]===6)return alphabet.includes(word)?{word,middle:p}:null
    }
    return null
}

const reverse=n=>BigInt([...String(n)].reverse().join(""))
const sums=n=>fold([...String(n)].map(Number))
function integer(X,t) {
    const p=wrap(rows[t],X)
    const n=BigInt(p.map((x,i)=>(x+ +(2*i<p.length-1))>>1).join(""))
    eq(sums(n),p)
    return n
}

// Compare the new calculation with full decimal addition, even at
// the first pair whose reverse input fails the required transition.
function replay(p,start=0) {
    let n=integer(p,start),k=0,trace="",q=p
    for(;k<bound;k++) {
        const t=(start+k)%4
        eq(sums(n),wrap(rows[t],q))
        if(!t)trace+=q[0].toString(19)
        n+=reverse(n)
        n+=reverse(n)
        q=pair(q,t)
        const next=wrap(rows[(t+1)%4],q)
        if(sums(n).join()!==next.join())break
    }
    check(k<bound)
    const returns=[]
    if(!start) {
        while(p[0]===6) {
            const r=firstReturn(p)
            if(!r)break
            returns.push(r.word)
            let b=atB(p)
            for(let i=1;i<r.word.length;i++) {
                const step=block(b,"0001")
                check(step.middle)
                b=step.middle
            }
            eq(b,atB(r.middle))
            p=r.middle
        }
    }
    return {pairs:k,trace,returns}
}
// In the 16-pair case start at D with (5,6). Each string labels
// successive words in column 12. Together they cover every allowed edge.
const witnesses=[
    ["010",[5,6,6,2,6,14,3,15,18,18,14,18,18,15,3,14,6,2,6,6,5]],
    ["011",[5,6,6,2,8,5,15,14,12,14,14,12,14,15,5,8,2,6,6,5]],
    ["001",[5,6,6,11,8,9,10,12,9,4,0,4,9,12,10,9,8,11,6,6,5]],
    ["12",[5,6,6,10,5,6,2,3,3,1,10,1,3,3,2,6,5,10,6,6,5]],
    ["23",[5,6,6,11,12,3,11,8,0,17,17,0,8,11,3,12,11,6,6,5]],
    ["30",[5,6,6,8,1,10,1,10,4,4,9,9,4,4,10,1,10,1,8,6,6,5]]
]
function checkWords({itinerary,third}) {
    const covered=new Set()
    for(const [labels,p] of witnesses) {
        let n=integer(p,0)
        for(let i=0;i<16*labels.length;i++) {
            const t=i%4, w=itinerary[(i+12)%16]
            const x=third.words[Number(labels[Math.floor(i/16)])][i%16]
            eq(sums(n).slice(0,13),rows[t].concat(w,x))
            n+=reverse(n)
            n+=reverse(n)
        }
        eq(sums(n).slice(0,10),rows[0])
        for(let i=1;i<labels.length;i++)covered.add(labels.slice(i-1,i+1))
    }
    eq([...covered].sort(),third.edges.map(a=>a.join("")))
}

function replayExamples(saved) {
    checkWords(saved)
    eq(alphabet,saved.alphabet)
    const mixed=[6,18,3,1,14,3,6,13,9,15,0,15,9,13,6,3,14,1,3,18,6]
    const r=replay(mixed)
    eq(r.pairs,51)
    eq(r.returns,["66","696","656","696","6456","646"])
    eq(String(integer(mixed,0)),"97737227853921723758074631701934771272768")
    const alt=wrap([6,13,5,9,13,8,6,10,10,2],[])
    const v=replay(alt)
    eq(v.pairs,102)
    eq(v.returns,Array(6).fill(["656","696"]).flat())
    for(const [start,tests] of [[0,saved.uniformTails],[2,saved.B.uniformTails]]) {
        for(const {example,tail,hist} of tests) {
            const p=wrap(example,Array(6*hist.length).fill(tail))
            eq(uniform(example,tail,start),hist.length-1)
            eq(replay(p,start).pairs,hist.length-1)
        }
    }
}
module.exports={firstReturn,advance,atB,verify}
if(require.main===module) {
    const saved=require("./return_0001.json")
    if(!process.argv.includes("--replay")) {
        eq(verify(),saved)
        console.log("Verified the return graph, restricted branches and uniform continuations.")
    }
    replayExamples(saved)
    console.log("Verified all seven local transitions, both return examples and four uniform runs.")
}
