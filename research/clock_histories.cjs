"use strict";
const {check,waves,lifts,undo,letters,raw,encode,step,physical3,grow,merge,
       number,trim,index,markMerge} = require("./backward_wave.cjs");
const sources = require("./backward_wave_49.json");

const saved = require("./clock_blocks_21.json");
const masks = [2097151,2097151,516095,2097151,516095,2097151,507135,2097151,524287,2097151,524287,2097151,397567,17215,394111,516095,2097151,507135,2097151,499455,2097151];

// Four slots for an edge. Source and destination are local to the
// adjoining time slices. The other slots are demand and retained tag.
const mod24=t=>(t+24)%24;
function initialLayer(W) {
    return W[0].map((_,t)=>{
        const a=new Int32Array(4*W.length);
        W.forEach((row,i)=>{
            a[4*i]=t===0?0:i;
            a[4*i+1]=t===23?0:i;
            a[4*i+2]=encode(row[t]);
            a[4*i+3]=i;
        });
        return a;
    });
}
function pop(v){
    v-=(v>>>1)&0x55555555;
    v=(v&0x33333333)+((v>>>2)&0x33333333);
    return (((v+(v>>>4))&0x0f0f0f0f)*0x01010101)>>>24;
}
function trimDense(G,counts) {
    const period=G.length, phase=t=>(t+period)%period;
    const flags=new Int32Array(Math.max(...counts));
    let again=true,stamp=0;
    while (again) {
        again=false;
        for (let j=0;j<2*period;j++) {
            const t=j<period?j:2*period-1-j, off=+(j<period);
            const prev=G[phase(t+1-2*off)], a=G[t];
            stamp++;
            for(let k=off;k<prev.length;k+=4) flags[prev[k]]=stamp;
            let n=0;
            for(let k=0;k<a.length;k+=4)if(flags[a[k+1-off]]===stamp){
                a[n++]=a[k]; a[n++]=a[k+1]; a[n++]=a[k+2]; a[n++]=a[k+3];
            }
            if(n!==a.length){again=true;G[t]=a.subarray(0,n);}
        }
    }
    const remap=G.map((a,t)=>{
        const ids=new Int32Array(counts[t]);
        let n=0;
        for(let i=0;i<a.length;i+=4) if(!ids[a[i]]) ids[a[i]]=++n;
        return ids;
    });
    return G.map((a,t)=>{
        const left=remap[t],right=remap[phase(t+1)];
        for(let k=0;k<a.length;k+=4){
            a[k]=left[a[k]]-1; a[k+1]=right[a[k+1]]-1;
            check(a[k]>=0 && a[k+1]>=0);
        }
        return a.slice();
    });
}
function size(G){return G.reduce((v,g)=>v+g.length/4,0)}
function denseStep(G,tagNext=false) {
    check(G.length===24 || G.length===48);
    const choices=raw.map(a=>a.reduce((mask,v)=>mask|(1<<v),0));
    const vertices=G.map(a=>{
        let hi=0;
        for(let i=0;i<a.length;i+=4)hi=Math.max(hi,a[i]+1);
        const m=new Int32Array(hi),b=new Int32Array(hi);
        for(let i=0;i<a.length;i+=4)m[a[i]]|=choices[a[i+2]];
        let n=0;
        for(let i=0;i<hi;i++){b[i]=n;n+=pop(m[i]);}
        return {m,b,n};
    });
    const result=G.map((a,t)=>{
        const A=vertices[t],B=vertices[(t+1)%G.length];
        let data=new Int32Array(a.length*3),n=0;
        for(let i=0;i<a.length;i+=4){
            const x=a[i],y=a[i+1],z=a[i+2];
            for(let v=choices[z];v;v&=v-1){
                const low=v&-v,p=31-Math.clz32(low);
                const from=A.b[x]+pop(A.m[x]&(low-1));
                let to=B.b[y];
                for(let w=B.m[y];w;w&=w-1){
                    const q=31-Math.clz32(w&-w);
                    const vals=step(z,p,t%24===23?18-q:q);
                    for(let j=0;j<vals.length;j++){
                        if(n===data.length){
                            const larger=new Int32Array(n*2);
                            larger.set(data);data=larger;
                        }
                        data[n++]=from;data[n++]=to;data[n++]=vals[j];
                        data[n++]=tagNext?vals[j]:a[i+3];
                    }
                    to++;
                }
            }
        }
        return data.subarray(0,n);
    });
    return trimDense(result,vertices.map(a=>a.n));
}

function rootBlocks(S) {
    const halves=Array.from({length:7},(_,i)=>S[7*i].demands.slice(0,24));
    const flip=([u,F,r,h,e])=>[9-u,1-F,1-r,1-h,e===2?2:1-e];
    for(let i=0;i<49;i++)
        check(String(S[i].demands)===String(halves[Math.floor(i/7)].concat(halves[i%7].map(flip))));
    return halves;
}
function readBlocks(B){
    let word=[[]],src=null;
    for(const a of B){
        let hi=0;
        for(let i=1;i<a.length;i+=4)hi=Math.max(hi,a[i]);
        const dst=new Int32Array(hi+1);
        const found = new Int32Array(32*letters.length),next=[];
        for(let k=0;k<a.length;k+=4){
            let mask = src ? src[a[k]] : 1;
            const tag = a[k+3];
            while(mask){
                const j=31-Math.clz32(mask&-mask),key=32*tag+j;
                if(!found[key]) {
                    check(next.length<31);
                    found[key]=1<<next.length;
                    next.push(word[j].concat([letters[tag]]));
                }
                dst[a[k+1]]|=found[key];
                mask&=mask-1;
            }
        }
        word=next;
        src=dst;
    }
    return word.sort((a,b)=>String(a).localeCompare(String(b),"en"));
}

function opposite([u,F,r,h,e]) {
    return [9-u,1-F,1-r,1-h,e===2?2:1-e];
}

// Check one exact return clock by matching all 48 inversions, including
// the closing transition. Each previous demand already determines its
// reverse growth bit and whether the current raw sum is a 9.
function matchWords(H,J) {
    const p=H.map(([u],i)=>{
        const b=J[i][2],e=J[i][4];
        return u+10*b-(e===2 ? b : e);
    });
    for (let i=0;i<48;i++) {
        if (!lifts(H[i]).includes(p[i])) return null;
        const next=undo(H[i],p[i],p[(i+1)%48]);
        if (!next.some(z=>String(z)===String(J[i]))) return null;
    }
    return p;
}
function classify(S,C) {
    const parents=S.map(()=>0), lines=[];
    const blocks=new Map();
    for (const first of C) for (const second of C) {
        const demands=first.concat(second.map(opposite));
        const hits=[];
        for(let i=0;i<S.length;i++){
            const p=matchWords(S[i].demands,demands);
            if (p) hits.push([i,p]);
        }
        check(hits.length===1);
        const [id,p]=hits[0];
        parents[id]++;
        const record={parent:id,raw:p,demands};
        for(const half of [0,1]) {
            const key=String(half?second:first);
            const value={
                group:half?id%7:Math.floor(id/7),
                raw:half?p.slice(24).map(v=>18-v):p.slice(0,24),
                demands:half?second:first
            };
            if(blocks.has(key))check(JSON.stringify(blocks.get(key))===JSON.stringify(value));
            blocks.set(key,value);
        }
        lines.push(record);
    }
    const list=Array.from(blocks.values()).sort((a,b)=>a.group-b.group||
        (String(a.raw)<String(b.raw)?-1:String(a.raw)>String(b.raw)?1:0));
    const widths=Array(7).fill(0);
    for(const a of list) widths[a.group]++;
    for(let i=0;i<49;i++) check(parents[i]===widths[Math.floor(i/7)]*widths[i%7]);
    return {widths,parents,list,lines};
}
function reproduce(blocks) {
    const all=[];
    for(const first of blocks) for(const second of blocks){
        const id=7*first.group+second.group;
        const demands=first.demands.concat(second.demands.map(opposite));
        const raw=first.raw.concat(second.raw.map(p=>18-p));
        all.push({parent:id,raw,demands});
    }
    return all;
}
function verifySaved(S,C,saved) {
    const R=classify(S,C);
    check(R.widths.join()==="2,2,2,0,6,5,4");
    check(R.list.length===21 && R.parents.filter(Boolean).length===36);
    check(JSON.stringify(saved)===JSON.stringify(R.list));
    const images=new Set(R.lines.map(x=>JSON.stringify(x)));
    const rebuilt=reproduce(saved);
    check(images.size===441 && rebuilt.every(x=>images.has(JSON.stringify(x))));
    return R;
}
function normalized(G,track=false) {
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
                    for (const s of step(z,p,j===0 ? 18-q:q))
                        a.push([index(ids[t],19*x+p),index(ids[j],19*y+q),s,track?p:mark]);
        return a;
    });
    return trim(out);
}



function compact(G) {
    const R=number(G);
    return G.map((g,t)=>{
        const a=new Int32Array(4*g.length);
        for(let j=0;j<g.length;j++){
            let [x,y,z,m]=g[j];
            a[4*j]=R[t].get(x);
            a[4*j+1]=R[(t+1)%24].get(y);
            a[4*j+2]=z;
            a[4*j+3]=m??0;
        }
        return a;
    });
}
function menuStart(W,retain) {
    return merge(W[0].map((_,t)=>W.map((w,i)=>[t===0?0:i,t===23?0:i,encode(w[t]),0]))).map((g,t)=>g.map(([x,y,v])=>[x,y,v,retain?v:0]));
}

function pairMasks(B,W){
    function pass(back){
        let src=null;
        for(let i=0;i<24;i++){
            const t=back?23-i:i;
            const mask=new Int32Array(letters.length);
            W.forEach((w,j)=>{mask[encode(w[t])]|=1<<j;});
            const g=B[t];
            let hi=0;
            for(let k=1-back;k<g.length;k+=4)hi=Math.max(hi,g[k]);
            const out=new Int32Array(hi+1);
            for(let k=0;k<g.length;k+=4)
                out[g[k+1-back]] |= (src?src[g[k+back]]:-1) & mask[g[k+3]];
            src=out;
        }
        return src;
    }
    const a=pass(0),b=pass(1),m=W.map(()=>0);
    check(a.length===b.length);
    for(let k=0;k<a.length;k++)for(let v=a[k];v;v&=v-1)m[31-Math.clz32(v&-v)] |= b[k];
    return m;
}

function joinPhysical(B,A,shift,origin=7,limit=24) {
    const L=number(A),stride=Math.ceil(Math.max(...L.map(m=>m.size))/32);
    const oppositeIndex=letters.map(z=>encode(opposite(z)));
    const masks=A.map((g,t)=>{
        const table=letters.map(()=>[]);
        const lookup=new Map(letters.map((z,i)=>[z.join(),i]));
        for(const [x,y,[u,F,r,h,f]] of g)for(const e of [2,f]){
            const key=lookup.get([u,F,r,h,e].join());
            if(key!==undefined)table[key].push(L[t].get(x),L[(t+1)%4].get(y));
        }
        return table.map(row=>new Uint32Array(row));
    });
    const history=[];
    let src=null;
    for(let k=0;k<limit;k++){
        const t=origin+k, g=B[t%24], row=masks[(t+shift)%4];
        let hi=0;
        for(let i=1;i<g.length;i+=4)hi=Math.max(hi,g[i]);
        const dest=new Uint32Array((hi+1)*stride);
        let count=0;
        for(let i=0;i<g.length;i+=4){
            let idx=g[i+2];
            if(t%48>=24)idx=oppositeIndex[idx];
            const a=stride*g[i],b=stride*g[i+1],pairs=row[idx];
            for(let j=0;j<pairs.length;j+=2) {
                const p=pairs[j],q=pairs[j+1];
                if(src && !(src[a+(p>>>5)]&(1<<(p&31))))continue;
                const addr=b+(q>>>5), bit=1<<(q&31);
                if(dest[addr]&bit)continue;
                dest[addr]|=bit;count++;
            }
        }
        src=dest;
        history.push(count);
        if(!count)break;
    }
    return history;
}
function periodTest(G,d,limit=24,cap=1000000,rawMode=false) {
    const states=number(G), times=48/d;
    const U=Math.max(...states.map(m=>m.size));
    if(U**times>Number.MAX_SAFE_INTEGER) throw Error("unsafe");
    // Different copies must supply the same u,F,H. Ignore e.
    function copies(t){
        return Array.from({length:times},(_,i)=>{
           const p=(t+d*i)%24,flip=Math.floor((t+d*i)/24)%2;
           const rows=new Map();
           for(const [x,y,z,label] of G[p]){
               const [u,F,r,h,e]=letters[z];
               let code=rawMode?label:(u+1)*4+2*F+h;
               if(flip)code=(rawMode?18:47)-code;
               if(!rows.has(code))rows.set(code,[]);
               rows.get(code).push([states[p].get(x),states[(p+1)%24].get(y)]);
           }
           return rows;
        });
    }
    let best=Infinity,t0=0;
    for(let t=0;t<d;t++){
        const C=copies(t);
        let n=0;
        for(let [z,v] of C[0])n+=C.reduce((r,g)=>r*(g.get(z)?.length??0),1);
        if(n<best){best=n;t0=t}
    }
    let counts=[],src=null;
    for(let i=0;i<limit;i++){
        const C=copies(t0+i),out=new Set();
        for(let [z,V] of C[0]){
            let W=C[1].get(z);
            if(!W)continue;
            for(let [x,y] of V)for(let [p,q] of W){
               if(times===2){if(!src||src.has(x*U+p))out.add(y*U+q)}
               else{
                   const Z=C[2].get(z);if(!Z)continue;
                   for(const [a,b] of Z)
                     if(!src||src.has((x*U+p)*U+a))out.add((y*U+q)*U+b);
               }
               if(out.size>cap)return [t0,counts,"large"];
            }
        }
        counts.push(out.size);
        if(!out.size)return [t0,counts];
        src=out;
    }
    return [t0,counts];
}

// A directed 24-step window at the demanded column. Consecutive
// windows can be repeated in either order only if both directed
// adjacencies survive.
function adjacencySummary(masks,saved) {
    const multiplicity=Array(49).fill(0), options=[];
    for (let i=0; i<21; i++) for(let j=0; j<21; j++) {
        if (!(masks[i]&(1<<j)) || !(masks[j]&(1<<i))) continue;
        const parent=7*saved[i].group+saved[j].group;
        multiplicity[parent]++;
        if (parent) options.push([i,j]);
    }
    return {multiplicity,options};
}
function derive(S,depth=17) {
    let B=initialLayer(rootBlocks(S));
    let C=null;
    for(let i=1;i<=depth;i++) {
        B=denseStep(B,i===1);
        if(i>=8) {
            C=readBlocks(B);
            console.log("extension",i,size(B),C.length);
        }
    }
    return C;
}
function projectBack(G){
    let P=G.map(g=>g.map(([x,y,z,m])=>[x,y,m,0]));
    for(let k=0;k<5;k++){
        let n=P.reduce((a,g)=>a+g.length,0);merge(P);
        if(P.reduce((a,g)=>a+g.length,0)===n)break;
    }
    return P;
}

// Follow three time shifts at once without materializing their product.
function raw16(G,start=7,limit=13) {
    const slices=Array.from({length:limit},(_,i)=>{
        const a=[];
        for(let s=start+i;s<start+i+48;s+=16){
            const m=new Map(), sign=Math.floor(s/24)%2;
            for(const [x,y,z,p] of G[s%24]){
                if(!m.has(x))m.set(x,[]);
                m.get(x).push([y,sign?18-p:p]);
            }
            a.push(m);
        }
        return a;
    });
    const n=Array(limit).fill(0);
    function visit(t,x,y,z){
        if(t===limit)return true;
        const A=slices[t],b=A[1].get(y),c=A[2].get(z);
        for(const [a1,k] of A[0].get(x))for(const [b1,l] of b)if(l===k)
            for(const [c1,h] of c)if(h===k){
                n[t]++;
                if(visit(t+1,a1,b1,c1))return true;
            }
        return false;
    }
    const [a,b,c]=slices[0].map(m=>{
        const r=Array.from({length:19},()=>new Set());
        for(const dest of m.values())for(const [y,k] of dest)r[k].add(y);
        return r;
    });
    for(let i=0;i<19;i++)
        for(const x of a[i])for(const y of b[i])for(const z of c[i]){
            n[0]++;
            if(visit(1,x,y,z))return null;
        }
    return n;
}
function rawPeriods(W) {
    const full=a=>[16,24].every(d=>a.some((v,i)=>v!==a[(i+d)%48]));
    for(let j=0;j<12;j++) check(full(waves.map(w=>w.p[j])));
    for(const item of sources) check(full(item.a) && full(item.b));
    for(const item of reproduce(saved)) check(full(item.raw));
    let G=menuStart(W,false);
    for(let i=4; i<=15; i++) {
        G=markMerge(normalized(G,true));
        let H=G;
        if(i>=13){
            H=projectBack(G);
            for(const g of H)for(const e of g)e[3]=e[2];
        }
        const sizes=[];
        for(const d of [16,24]){
            if(i===15 && d===16){
                const trace=raw16(H,7,15);
                check(trace && trace[8]===0);
                sizes.push(trace.indexOf(0)+1);
                continue;
            }
            const [t,path,overflow]=periodTest(H,d,18,2000000,true);
            check(!overflow && path.at(-1)===0);
            sizes.push(path.length);
        }
        console.log("proper raw periods excluded",i,sizes);
    }
}

function primitive(W) {
    rawPeriods(W);
    let G=menuStart(W,false);
    for(let i=0;i<11;i++) G=merge(normalized(G));
    for(const d of [16,24]) {
        const [start,counts,overflow]=periodTest(G,d);
        check(!overflow && counts.at(-1)===0);
        console.log("period",d,start,counts);
    }
}
function build(W,n=19) {
    let G=menuStart(W,true);
    for(let i=1;i<=12;i++)G=markMerge(normalized(G));
    let B=compact(G);
    for(let t=13;t<=n;t++){
        B=denseStep(B);
        console.log("outward",t,size(B));
    }
    return B;
}
function verifyBlocks(S,saved,masks) {
    const R=verifySaved(S,saved.map(row=>row.demands),saved);
    const {multiplicity,options}=adjacencySummary(masks,saved);
    check(options.length===332 && multiplicity.filter(Boolean).length===36);
    check(multiplicity.every((k,i)=>(k===0)===(R.parents[i]===0)));
    console.error("surviving nonstandard pairs",options.length);
    return options;
}

// Check local reconstructions and the stored adjacency mask by default.
// "derive" reconstructs all projected 24-pair words without merging.
// "outer" checks periodicity, adjacency and the physical edge from those words.
function run(mode) {
    const options=verifyBlocks(sources,saved,masks);
    const table = require("./clock_history_pairs.json");
    check(table.length===49);
    for (let k=0;k<49;k++) {
        const entry=table[k];
        check(entry.index===k && String(entry.first)===String(sources[k].first));
        check(String(entry.second)===String(sources[k].second));
        const expected=[];
        for(let i=0;i<21;i++)for(let j=0;j<21;j++)
            if(7*saved[i].group+saved[j].group===k && (masks[i]&(1<<j)) &&
               (masks[j]&(1<<i)))expected.push([i,j]);
        check(JSON.stringify(entry.pairs)===JSON.stringify(expected));
    }
    if(mode==="emit"){
        for(const [i,j] of options){
            const a=saved[i],b=saved[j];
            const demands=a.demands.concat(b.demands.map(opposite));
            const parent=7*a.group+b.group;
            const p=matchWords(sources[parent].demands,demands);
            check(p!==null);
            console.log(JSON.stringify({i,j,parent,raw:p,demands}));
        }
        return;
    }
    if(mode==="derive" || mode==="full"){
        const C=derive(sources);
        verifySaved(sources,C,saved);
    }
    if(mode==="period" || mode==="outer" || mode==="full")
        primitive(saved.map(row=>row.demands));
    if(mode==="outer" || mode==="full"){
        const W=saved.map(row=>row.demands);
        const B=build(W);
        check(String(pairMasks(B,W))===String(masks));
        let A=physical3();
        for(let i=4;i<=7;i++){
            A=grow(A);
            if(i<6)continue;
            for(let shift=0;shift<4;shift++){
                const path=joinPhysical(B,A,shift,7,15);
                console.log("physical",i+22,shift,path);
                check(path.at(-1)===0);
            }
        }
    }
    check(["verify","derive","outer","period","full"].includes(mode),"unknown mode");
}
if (require.main===module) run(process.argv[2]||"verify");
module.exports = {matchWords,opposite,verifyBlocks,adjacencySummary,run,
    size,compact,menuStart,normalized,denseStep,pop};
