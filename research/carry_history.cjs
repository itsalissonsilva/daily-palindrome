"use strict"
// Run node research/carry_history.cjs to reproduce the temporal calculations.
const check = require("node:assert/strict")
const eq = check.deepEqual
const {carryTable} = require("./outer_carry.cjs")
const {entries:E,tables:T,outer} = carryTable()
const TT = [[17,13,14],[17,5,0],[17,6,11],[17,8,17]]

// Retain only edges within cyclic components. All graphs have a phase
// advancing modulo four, so a singleton cannot have a self-loop.
// emit(v,add) enumerates edges from v as add(destination,cut).
function recurrent(n,emit) {
    const num=new Int32Array(n), low=new Int32Array(n), index=new Int32Array(n)
    const stack=[], keep=[], path=[], arcs=[], pos=[]
    let time=0, components=0
    function enter(v) {
        num[v]=low[v]=++time
        stack.push(v)
        path.push(v)
        const a=[]
        emit(v,w=>a.push(w))
        arcs.push(a)
        pos.push(0)
    }
    for(let root=0;root<n;root++) {
        if(num[root])continue
        enter(root)
        while(path.length) {
            const i=path.length-1, v=path[i]
            if(pos[i]<arcs[i].length) {
                const w=arcs[i][pos[i]++]
                if(!num[w])enter(w)
                else if(num[w]>0)low[v]=Math.min(low[v],num[w])
                continue
            }
            pos.pop()
            path.pop()
            arcs.pop()
            if(i)low[path[i-1]]=Math.min(low[path[i-1]],low[v])
            if(low[v]!==num[v])continue
            if(stack.at(-1)===v){stack.pop();num[v]=-1;continue}
            components++
            let w
            do {
                w=stack.pop()
                num[w]=-1-components
                index[w]=keep.length
                keep.push(w)
            }while(w!==v)
        }
    }
    const G=keep.map(v=>{
        const a=[]
        emit(v,(w,z)=>{if(num[v]===num[w])a.push([index[w],z])})
        check(a.length)
        return a
    })
    return {G,keep,components}
}

function deeper({G,tags}) {
    const h=recurrent(19*G.length,(v,add)=>{
        for(const [w,z] of G[Math.floor(v/19)])
            for(const [q,k] of T[z][v%19])add(19*w+q,k)
    })
    return {G:h.G,tags:h.keep.map(v=>tags[Math.floor(v/19)].concat(v%19))}
}

// In layer k, a vertex in phase t observes bit 4k+t of the cyclic signal.
function impose({G,tags},bits) {
    let m=1
    while(4*m%bits.length)m++
    const n=G.length
    const h=recurrent(n*m,(v,add)=>{
        const x=v%n, t=tags[x][0], k=Math.floor(v/n)
        const offset=n*((k+ +(t===3))%m)
        const bit=Number(bits[(t+4*k)%bits.length])
        for(const [y,z] of G[x])if(E[z][3]===bit)add(y+offset,z)
    })
    return {G:h.G,tags:h.keep.map(v=>tags[v%n]),count:h.components}
}

function* signals(k) {
    for(let i=0;i<2**k;i++) {
        const w=i.toString(2).padStart(k,"0")
        if((w+w).indexOf(w,1)!==k)continue
        let first=true
        for(let j=4;j<4*k;j+=4)if((w+w).slice(j%k,j%k+k)<w)first=false
        if(first)yield w
    }
}

function shortSignals() {
    let B={G:outer.map((z,t)=>[[(t+1)%4,z]]),tags:outer.map((_,t)=>[t])}
    const sizes=[], counts=[], cases=[]
    for(let j=3;j<9;j++) {
        B=deeper(B)
        sizes.push([B.G.length,B.G.reduce((n,a)=>n+a.length,0)])
    }
    for(let k=1;k<=7;k++) {
        const row={words:0,components:0,live:Array(7).fill(0)}
        for(const bits of signals(k)) {
            let h=impose(B,bits)
            row.words++
            row.components+=h.count
            // A useful check on the nature of the recurrent components.
            check(h.G.every(a=>a.length===1))
            const sizes=[]
            for(let j=0;j<=6&&h.G.length;j++) {
                row.live[j]++
                sizes.push(h.G.length)
                if(j<6)h=deeper(h)
            }
            if(!h.G.length)continue
            const rows=outer.map((_,t)=>{
                const values=new Set(h.tags.filter(a=>a[0]===t).map(a=>a.slice(1,8).join()))
                eq(values.size,1)
                return TT[t].concat([...values][0].split(",").map(Number))
            })
            cases.push({bits,rows,sizes})
        }
        counts.push(row)
    }
    eq(cases.map(c=>c.bits),["0","1","0001"])
    return {sizes,counts,cases}
}

// Direct scans on symmetric words, with digits ordered from the units end.
function emit(p,c) {
    const d=[]
    for(const x of p) {d.push((x+c)%10);c=+(x+c>=10)}
    return [d,c]
}
const fold=d=>d.map((x,i)=>x+d[d.length-1-i])
const wrap=(p,x)=>p.concat(x,p.slice().reverse())
const mirror=n=>fold([...String(n)].map(Number))
const reverse=n=>BigInt([...String(n)].reverse().join(""))
function seed(p) {
    const n=BigInt(p.map((x,i)=>(x+ +(2*i<p.length-1))>>1).join(""))
    eq(mirror(n),p)
    return n
}

// These are the driving data in B,C,D,A order. For the high signal
// the central word is complemented on entry and on exit.
const drives={
    "0":    {x:[10,2,12,9], f:[1,0,1,1], h:[0,0,1,1]},
    "1":    {x:[1,10,9,10], f:[0,1,1,1], h:[0,1,1,0]},
    "0001": {x:[11,7,9,12], f:[1,0,1,1], h:[0,1,1,0]}
}
const orient=(a,bits)=>bits==="1"?a.map(x=>18-x):a

// Input and output use the original orientation. On a failed test,
// the caller gets the first failing phase and no continuation.
function block(X,bits) {
    const {x,f,h}=drives[bits]
    let p=orient(X,bits)
    for(let i=0;i<4;i++) {
        const [d,r]=emit(p,f[i])
        const q=fold(d.concat((x[i]+r)%10))
        const [a,b]=emit(q,0)
        if(x[i]===9&&r===0)eq(b,1)
        if(x[i]===9?r!==0:b!==h[i])return {failed:"BCDA"[i]}
        p=fold(a)
    }
    return {middle:orient(p,bits)}
}

// Direct prefix arithmetic with both reverse inputs unconstrained.
function pair(p,r,h) {
    const [lo]=emit(p,0), [hi]=emit(p.slice().reverse(),r)
    const q=lo.map((v,i)=>v+(i?hi[p.length-i]:1))
    const [a]=emit(q,0),[b]=emit(q.slice().reverse(),h)
    return a.map((x,i)=>x+b[p.length-1-i])
}

function forced(p,growth) {
    let n=p.length
    while(n&&p[n-1]===9)n--
    check(n>0)
    const x=p.slice(0,n), [lo]=emit(x,0), [hi]=emit(x.slice().reverse(),0)
    return lo.slice(0,growth?n:n-1).map((a,i)=>a+(growth&&!i?1:hi[n-1-i+ +growth]))
}

function oneObservation({bits,rows}) {
    const {x,f,h}=drives[bits]
    const target=rows[2],histogram=Array(19).fill(0)
    function go(i,p,history) {
        eq(p[0],17)
        if(i<4) {
            for(const r of [0,1])for(const b of [0,1])
                go(i+1,pair(p,r,b),history.concat([{p,r,b}]))
            return
        }
        histogram[p[9]]++
        const correct=history.every(({r,b},j)=>
            (b^ +(bits==="1"))===h[j] && (x[j]!==9||r===+(bits==="1")))
        eq(p[9]===target[9],correct)
        if(!correct)return
        eq(p,target)
        history.forEach(({p,r},j)=>{
            eq(p,rows[(j+2)%4])
            eq(orient(p,bits)[9],x[j])
            const [d,c]=emit(p,0)
            eq(c^ +(bits==="1"),f[j])
            const [hi]=emit(p.slice().reverse(),r)
            const q=d.map((v,i)=>v+(i?hi[p.length-i]:1))
            eq(emit(q,0)[1],+(bits==="1"))
        })
    }
    go(0,target,[])
    eq(histogram[target[9]],8)
    return histogram
}

// Time is cyclic only in the separate eight-pair calculation.
// M[t][p] lists all possible final sums after starting at (t,p).
function append(row) {
    const n=row.length, M=Array(n+1)
    M[n]=Array.from({length:19},(_,p)=>1<<p)
    for(let t=n-1;t>=0;t--) {
        const g=T[row[t]], a=Array(19).fill(0)
        for(let x=0;x<19;x++) for(const [y] of g[x]) a[x]|=M[t+1][y]
        M[t]=a
    }
    const out=[], w=[], q=[]
    function go(t,x,b) {
        if(t===n){out.push({w:w.slice(),q:q.slice()});return}
        w[t]=x
        for(const [y,z] of T[row[t]][x]) if(M[t+1][y]&b) {
            q[t]=z
            go(t+1,y,b)
        }
    }
    for(let x=0;x<19;x++) if(M[0][x]&(1<<x)) go(0,x,1<<x)
    return out
}

function eight() {
    let A=[{q:outer.concat(outer),rows:Array.from({length:8},(_,t)=>TT[t%4])}]
    const sizes=[]
    for(let i=3;i<9;i++) {
        A=A.flatMap(({q,rows})=>append(q).map(({q,w})=>({
            q,rows:rows.map((p,t)=>p.concat(w[t]))
        })))
        sizes.push(A.length)
    }
    // The next column rules are unchanged by rotating four pairs.
    const heights=new Map()
    function height(q) {
        const first=q.join(),second=q.slice(4).concat(q.slice(0,4)).join()
        const key=first<second?first:second
        if(heights.has(key)) {
            const v=heights.get(key)
            check(v!==-1,"Found a spatial cycle")
            return v
        }
        heights.set(key,-1)
        let v=0
        for(const e of append(q)) v=Math.max(v,1+height(e.q))
        heights.set(key,v)
        return v
    }
    const best={},histogram={}
    for(const {q,rows} of A) {
        let signal=q.map(z=>E[z][3]).join("")
        if(/^0+$|^1+$/.test(signal))continue
        const d=height(q),shift=signal.slice(4)+signal.slice(0,4)
        const name=shift<signal?shift:signal
        histogram[d]=(histogram[d]||0)+1
        if(!best[name]||best[name].d<d) best[name]={signal,d,q,rows}
    }
    function longest(name) {
        let {q,rows,d,signal}=best[name]
        for(let k=d;k>0;k--) {
            const e=append(q).find(a=>height(a.q)===k-1)
            q=e.q
            rows=rows.map((p,t)=>p.concat(e.w[t]))
        }
        // Start at B with the most guaranteed pairs of the two rotations.
        let champion
        for(const t of [2,6]) {
            let p=rows[t].slice(), pairs=0
            while(p.length>=10) {
                eq(p,rows[(t+pairs)%8].slice(0,p.length))
                p=forced(forced(p,true),false)
                if(p.length<10)break
                pairs++
            }
            const bits=signal.slice(t)+signal.slice(0,t)
            const item={signal:bits,pairs,width:9+d,prefix:rows[t]}
            if(!champion||pairs>champion.pairs)champion=item
        }
        return champion
    }
    const winner=Object.keys(best).sort((a,b)=>best[b].d-best[a].d)[0]
    return {sizes,states:heights.size,histogram,examples:[longest("00010001"),longest(winner)]}
}
// Enumerate every legal symmetric middle up to the specified full length.
function* middles(n) {
    const m=19**Math.floor(n/2)*(n%2?10:1)
    for(let j=0;j<m;j++) {
        let r=j
        const half=[]
        for(let i=0;i<Math.floor(n/2);i++) {
            half.push(r%19)
            r=Math.floor(r/19)
        }
        yield wrap(half,n%2?[2*r]:[])
    }
}
function small(bits) {
    const hist=[]
    let longest=[]
    for(let n=0;n<=8;n++) for(const x of middles(n)) {
        let p=x,k=0
        while(true) {
            const v=block(p,bits)
            if(v.failed)break
            p=v.middle
            k++
            check(k<512,"Search ceiling reached")
        }
        if(k>=hist.length)longest=x
        hist[k]=(hist[k]??0)+1
    }
    return {longest,hist:Array.from(hist,x=>x??0)}
}
// Compare the middle-only calculation with eight ordinary decimal additions.
function checkBlock(c,x) {
    const p=c.rows[2]
    let n=seed(wrap(p,x)), a=block(x,c.bits)
    for(let j=0;j<4;j++) {
        if(!a.failed)eq(mirror(n).slice(0,10),c.rows[(j+2)%4])
        const width=String(n).length
        n+=reverse(n)
        eq(String(n).length,width+1)
        n+=reverse(n)
        eq(String(n).length,width+1)
    }
    eq(mirror(n)[9]===p[9],!a.failed)
    if(!a.failed)eq(mirror(n),wrap(p,a.middle))
    return a.middle
}

function controls(result) {
    let count=0
    for(const c of result.short.cases) {
        for(let n=0;n<=4;n++)for(const x of middles(n)) {
            checkBlock(c,x)
            count++
        }
        let x=c.small.longest
        for(let k=0;k<c.small.hist.length;k++) {
            x=checkBlock(c,x)
            eq(!!x,k+1<c.small.hist.length)
            count++
        }
    }
    for(const {prefix,pairs,signal} of result.periodic.examples) {
        for(const x of [[],[0],[9,9],[18,9,2,9,18]]) {
            let n=seed(wrap(prefix,x))
            for(let k=0;k<pairs;k++) {
                const p=mirror(n)
                eq(p.slice(0,3),TT[(k+2)%4])
                n+=reverse(n)
                const q=mirror(n),v=q.slice(9).find(x=>x!==9)
                check(v!==undefined)
                eq(+(v>9),Number(signal[k%8]))
                n+=reverse(n)
                eq(mirror(n).slice(0,3),TT[(k+3)%4])
                count++
            }
        }
    }
    return count
}
function verify() {
    const short=shortSignals()
    for(const c of short.cases) {
        c.histogram=oneObservation(c)
        c.small=small(c.bits)
    }
    return {short,periodic:eight()}
}
// Optional longer-period experiment, with a budget separate from the proof.
function probe(period,limit) {
    check([12,16].includes(period)&&Number.isSafeInteger(limit)&&limit>0)
    const c=require("./carry_history.json").short.cases.find(a=>a.bits==="0001")
    const cut=outer.map((z,t)=>{
        for(let j=3;j<10;j++) {
            const opts=T[z][c.rows[t][j]].filter(e=>e[0]===c.rows[(t+1)%4][j])
            eq(opts.length,1)
            z=opts[0][1]
        }
        return z
    })
    const marks=new Map(), path=[]
    let height=0
    function visit(s) {
        const k=s.join()
        if(marks.has(k)) {
            const start=marks.get(k)
            if(start<0)return null
            return {outcome:"cycle",start,path:path.slice()}
        }
        if(path.length>=1500||marks.size>=limit)return {outcome:"limit"}
        height=Math.max(height,path.length+1)
        marks.set(k,path.length)
        for(const y of append(s)) {
            path.push(y)
            const answer=visit(y.q)
            if(answer)return answer
            path.pop()
        }
        marks.set(k,-1)
        return null
    }
    const outcome=visit(Array(period/4).fill(cut).flat())
    return {cut,period,states:marks.size,height,...(outcome??{outcome:"exhausted"})}
}
module.exports={block,verify,recurrent}
if(require.main===module) {
    if(process.argv[2]==="--probe") {
        console.log(JSON.stringify(probe(Number(process.argv[3]),Number(process.argv[4]??2000000))))
        return
    }
    const saved=require("./carry_history.json")
    if(!process.argv.includes("--replay")) {
        eq(verify(),saved)
        console.log("Verified temporal signals, cyclic strips and the short middle search.")
    }
    for(const c of saved.short.cases)eq(oneObservation(c),c.histogram)
    console.log("Decimal block and pair checks",controls(saved))
}
