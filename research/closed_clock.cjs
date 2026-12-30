"use strict";
// The default check verifies the saved tables. 'fixed' replays fixed histories.
// Use 'trace' and 'physical' to reconstruct the large common graphs.
const {check,letters,encode,number,physical3,grow,merge,markMerge,fourCuts} =
    require("./backward_wave.cjs");
const {run:verifyHistory,size,compact,menuStart,normalized,denseStep,pop} =
    require("./clock_histories.cjs");
const oldRows=require("./clock_history_pairs.json");
const saved=require("./clock_blocks_21.json");
const W=saved.map(w=>w.demands);
const result=require("./closed_clock.json");
const equal=(a,b)=>check(JSON.stringify(a)===JSON.stringify(b));


// Compress a cyclic graph using equal sets of outgoing (or incoming)
// arcs. Hashing only chooses a bucket. Equality compares every member.
function fuseAt(B,t,r,retain) {
    const other=(t+2*r+B.length-1)%B.length,G=B[t],H=B[other];
    let n=0;
    for(let i=r;i<G.length;i+=4) n=Math.max(n,G[i]+1);
    const ix=new Int32Array(n+1);
    for(let i=r;i<G.length;i+=4)ix[G[i]]++;
    let sum=0;
    for(let i=0;i<n;i++){sum+=ix[i];ix[i]=sum}
    ix[n]=sum;
    const data=new Float64Array(sum);
    const factor=retain ? 262144 : 512;
    for(let i=0;i<G.length;i+=4){
        const idx=--ix[G[i+r]],v=G[i+1-r];
        check(G[i+3]<512 && G[i+2]<512);
        const key=v*factor+G[i+3]+(retain?512*G[i+2]:0);
        data[idx]=key;
    }
    const hash=new Int32Array(2*n+1),chain=new Int32Array(n),representative=new Int32Array(n);
    const end=new Int32Array(n);
    let count=0;
    for(let x=0;x<n;x++){
        const a=ix[x],b=ix[x+1];
        // insertion sort on small lists
        if(b-a>30)data.subarray(a,b).sort();
        else for(let k=a+1;k<b;k++){
            const key=data[k];let j=k;
            while(j>a && data[j-1]>key){data[j]=data[j-1];j--}
            data[j]=key;
        }
        let p=a,h=0;
        for(let k=a;k<b;k++){
            const v=data[k];
            if(k>a&&v===data[k-1])continue;
            data[p++]=v;
            h=Math.imul(h^((v|0)+Math.floor(v/4294967296)),16777619);
        }
        end[x]=p;
        h=(h>>>0)%hash.length;
        let eq=-1;
        for(let q=hash[h]-1;q>=0;q=chain[q]-1){
            let j=ix[q];
            if(end[q]-j!==p-a)continue;
            let k=a;
            while(k<p&&data[k]===data[j]){k++;j++}
            if(k===p){eq=q;break}
        }
        if(eq<0){
            representative[x]=count++;
            chain[x]=hash[h];hash[h]=x+1;
        }else representative[x]=representative[eq];
    }
    let k=0,printed=0;
    for(let x=0;x<n;x++){
        if(representative[x]!==printed)continue;
        printed++;
        for(let j=ix[x];j<end[x];j++){
            const e=data[j];
            G[k+r]=representative[x];G[k+1-r]=Math.floor(e/factor);
            G[k+2]=retain?(Math.floor(e/512)%512):0;G[k+3]=e%512;k+=4;
        }
    }
    check(printed===count);
    B[t]=G.subarray(0,k);
    if(count!==n)for(let k=1-r;k<H.length;k+=4)H[k]=representative[H[k]];
}
function fuse(B,retain,iterations=6){
    for(let p=0;p<iterations;p++){
        const start=size(B);
        for(let i=0;i<B.length;i++)fuseAt(B,p%2?i:B.length-1-i,p%2,retain);
        if(size(B)===start&&p>0)break;
    }
    return B.map(g=>g.slice());
}

// Compile one normalized block into relations on its endpoints.
function prepare(B,W) {
 let size=B.map(g=>{let n=0;for(let j=0;j<g.length;j+=4)n=Math.max(n,g[j]+1);return n});
 let mask=B.map((g,t)=>{
    let m=new Uint32Array(letters.length);
    W.forEach((w,i)=>m[encode(w[t])]|=1<<i);
    return m;
 });
 return {size,mask};
}
function skips(B,W,P,i) {
 let G=B.map((g,t)=>{
   let a=new Uint32Array(g.length/2),n=0, m=P.mask[t];
   for(let j=0;j<g.length;j+=4)if((m[g[j+3]]>>>i)&1){
        a[n++]=g[j];a[n++]=g[j+1];
   }
   return a.subarray(0,n);
 });
 // Trim edges that are outside every complete path for this word.
 let C=P.size.map(n=>new Int32Array(n));
 C[0].fill(1);
 for(let t=0;t<24;t++){
   const g=G[t],s=C[t],e=C[(t+1)%24];let k=0;
   for(let j=0;j<g.length;j+=2)if(s[g[j]]){
       g[k++]=g[j];g[k++]=g[j+1];e[g[j+1]]=1;
   }
   G[t]=g.subarray(0,k);
 }
 for(let t=23;t>=0;t--){
   const g=G[t],s=C[t],e=C[(t+1)%24];let k=0;s.fill(0);
   for(let j=0;j<g.length;j+=2)if(e[g[j+1]]){
       g[k++]=g[j];g[k++]=g[j+1];s[g[j]]=1;
   }
   G[t]=g.subarray(0,k);
 }
 return G;
}
function makeMatrix(B,W,P,i) {
 const G=skips(B,W,P,i);
 const ids=new Int32Array(P.size[0]).fill(-1),starts=[];
 for(let k=0;k<G[0].length;k+=2){
    const v=G[0][k];
    if(ids[v]===-1){ids[v]=starts.length;starts.push(v)}
 }
 const width=(starts.length+31)>>>5;
 let bits=new Uint32Array(width*ids.length);
 starts.forEach((v,a)=>bits[v*width+(a>>>5)]|=1<<(a&31));
 for(let t=0;t<24;t++){
   const g=G[t],next=new Uint32Array(width*P.size[(t+1)%24]);
   for(let j=0;j<g.length;j+=2){
       const x=g[j]*width,y=g[j+1]*width;
       for(let k=0;k<width;k++)next[y+k]|=bits[x+k];
   }
   bits=next;
 }
 return {starts,width,bits};
}
function closes(A,B) {
 if(A.starts.length>B.starts.length)return closes(B,A);
 for(let i=0;i<A.starts.length;i++){
    const x=A.starts[i],at=x*B.width;
    for(let k=0;k<B.width;k++){
       let d=B.bits[at+k];
       for(;d;d&=d-1){
           const y=B.starts[32*k+31-Math.clz32(d&-d)];
           if(A.bits[y*A.width+(i>>>5)] & (1<<(i&31)))return [x,y];
       }
    }
 }
 return null;
}
function clockTrace(C,W) {
 const P=prepare(C,W),R=W.map((w,i)=>makeMatrix(C,W,P,i));
 return R.map(a=>R.reduce((r,b,i)=>closes(a,b)?r+(1<<i):r,0))
}

// The witness test only needs a few consecutive times for rejection.
// Follow every joint continuation starting from a compatible pair
// of two-step paths. Count paths, with multiplicity, through extinction.
function csr(g,n) {
    const a=new Int32Array(n+1);
    for(let k=0;k<g.length;k+=4)a[g[k]]++;
    for(let i=1;i<=n;i++)a[i]+=a[i-1];
    const dst=new Int32Array(g.length/4),lbl=new Int32Array(dst.length);
    for(let i=0;i<g.length;i+=4){
        const p=--a[g[i]];dst[p]=g[i+1];lbl[p]=g[i+2];
    }
    return {a,dst,lbl};
}
function physicalTable(A){
    const L=number(A),lookup=new Map(letters.map((z,i)=>[z.join(),i]));
    const table=A.map((g,t)=>{
        const a=[];
        for(const [x,y,[u,F,r,h,f]] of g)for(const e of [f,2]){
            const z=lookup.get([u,F,r,h,e].join());
            if(z!==undefined)a.push(L[t].get(x),L[(t+1)%4].get(y),z,0);
        }
        return csr(a,L[t].size);
    });
    return table;
}
function joinPaths(B,A,origin,limit=15){
    check(origin+limit<=24);
    const R=B.slice(origin,origin+limit).map(g=>{
        let n=0;
        for(let k=0;k<g.length;k+=4)n=Math.max(n,g[k]+1);
        return csr(g,n);
    });
    const L=physicalTable(A);
    return function tryPhase(shift){
        const left=Array.from({length:limit},(_,i)=>L[(i+origin+shift)%4]);
        const counts=Array(limit).fill(0);
        function walk(i,x,y){
            if(i===limit)return true;
            const a=R[i],b=left[i];
            for(let j=a.a[x];j<a.a[x+1];j++)
                for(let k=b.a[y];k<b.a[y+1];k++)if(a.lbl[j]===b.lbl[k]){
                    counts[i]++;
                    if(walk(i+1,a.dst[j],b.dst[k]))return true;
                }
            return false;
        }
        const M=letters.length,seen=new Array(M*M);
        const a=left[0],b=left[1];
        for(let j=0;j<a.dst.length;j++){
            const l=a.dst[j],base=a.lbl[j]*M;
            for(let k=b.a[l];k<b.a[l+1];k++){
                const z=base+b.lbl[k]; (seen[z]??=[]).push(b.dst[k]);
            }
        }
        const c=R[0],d=R[1];
        for(let j=0;j<c.dst.length;j++){
            const l=c.dst[j],base=c.lbl[j]*M;
            for(let k=d.a[l];k<d.a[l+1];k++){
                const hit=seen[base+d.lbl[k]];
                if(!hit)continue;
                counts[1]+=hit.length;
                for(let r=0;r<hit.length;r++)if(walk(2,d.dst[k],hit[r]))return null;
            }
        }
        return counts.slice(1,counts.indexOf(0,1)+1);
    }
}
function side(W,n,notify=()=>{}){
    let G=menuStart(W,false);
    for(let i=0;i<8;i++)G=merge(normalized(G));
    let B=compact(G);
    for(let d=9;d<=n;d++){
        B=denseStep(B);
        if(d%2===0 || d>=19) B=fuse(B,true,4);
        notify([d,size(B)]);
    }
    return B;
}

// Keep an edge only if it lies on a walk of exactly 48 steps returning
// to its starting vertex. Each bit names a possible start at phase s.
function support(B){
 const N=B.map(g=>{let n=0;for(let j=0;j<g.length;j+=4)n=Math.max(n,g[j]+1);return n});
 const s=N.indexOf(Math.min(...N)),w=(N[s]+31)>>>5;
 if(!w)return B;
 const roots=new Uint32Array(w*N[s]);
 for(let i=0;i<N[s];i++)roots[w*i+(i>>>5)]|=1<<(i&31);
 const F=[roots];
 for(let t=0;t<47;t++){
    const k=(s+t)%48,g=B[k],prev=F[t],next=new Uint32Array(w*N[(k+1)%48]);
    for(let j=0;j<g.length;j+=4){
      const a=g[j]*w,b=g[j+1]*w;
      for(let i=0;i<w;i++)next[b+i]|=prev[a+i];
    }
    F.push(next);
 }
 let rev=roots;
 for(let t=47;t>=0;t--){
    const k=(s+t)%48,g=B[k],prev=F[t],back=new Uint32Array(w*N[k]);
    let pos=0;
    for(let j=0;j<g.length;j+=4){
      const a=g[j]*w,b=g[j+1]*w;
      let alive=0;
      for(let i=0;i<w;i++){
         let hit=rev[b+i]&prev[a+i];back[a+i]|=hit;alive|=hit;
      }
      if(alive){for(let r=0;r<4;r++)g[pos++]=g[j+r]}
    }
    rev=back;
    B[k]=g.subarray(0,pos);
 }
 return B;
}
function follow(W,i,j,cap=150000,bound=28,log=()=>{}){
 const edge=[];
 let B=W[i].concat(W[j]).map(z=>Int32Array.of(0,0,encode(z),0)),nums=[];
 for(let d=1;d<=bound;d++){
    B=denseStep(B);
    if(d%2===0 || d>=15)B=fuse(B,true,4);
    let n=size(B);
    if(d>=12 && n && n<400000){
       B=support(B);
       B=fuse(B,true,3);
    }
    if(d>=26&&size(B)){
       const test=joinPaths(B,physical3(),0,24);
       const checks=[0,1,2,3].map(test);
       // A cyclic shift exchanges normalized halves. Physical 17 is
       // fixed, so test it at each possible normalized origin.
       if(i!==j){
          const reverse=joinPaths(B.slice(24),physical3(),0,24);
          checks.push(...[0,1,2,3].map(reverse));
       }
       if(checks.some(v=>!v))return [i,j,nums,edge,"possible"];
       edge.push(checks);
    }
    nums.push(size(B));log([i,j,d,n,size(B)]);
    if(!size(B)||size(B)>cap)break;
 }
 return [i,j,nums,edge];
}


function traceRun(){
    let G=menuStart(W,true);
    for(let i=0;i<8;i++)G=markMerge(normalized(G));
    let B=compact(G);
    for(let t=9;t<=21;t++){
        B=denseStep(B);
        if(t%2===0||t>=19)B=fuse(B,true,4);
        if(t>=19){
            const C=fuse(B.map(g=>g.slice()),false,6);
            const M=clockTrace(C,W);
            console.log("depth",t,"edges",size(B),size(C),"closed",M.reduce((s,v)=>s+pop(v),0));
            equal(M,result.masks[t]);
        }
    }
}
function physicalRun(){
    const B=side(W,20);
    check(size(B)===7350189);
    let A=physical3();
    for(let i=4;i<=8;i++){
        A=grow(A);
        if(i<7)continue;
        const join=joinPaths(B,A,7,17);
        for(let s=0;s<4;s++){
            const counts=join(s);
            console.log("pin",i+23,s,counts);
            equal(counts,result.physical[i+23][s]);
            check(counts.at(-1)===0);
        }
    }
    const gap=joinPaths(B,fourCuts(),7,17)(0);
    console.log("four-pair exterior",gap);
    equal(gap,result.four);
    check(gap.at(-1)===0);
}

function classify(M,excluded){
    const rows=oldRows.map(({index,pairs})=>({index,pairs:[]}));
    for(let i=0;i<21;i++){
        check(M[i]>=0 && M[i]<1<<21);
        for(let j=0;j<21;j++){
            const hit=(M[i]>>>j)&1;
            check(hit===((M[j]>>>i)&1));
            if(!hit)continue;
            const k=7*saved[i].group+saved[j].group;
            check(oldRows[k].pairs.some(([x,y])=>x===i&&y===j));
            if(!excluded.some(([x,y])=>x===Math.min(i,j)&&y===Math.max(i,j)))
                rows[k].pairs.push([i,j]);
        }
    }
    equal(rows[0].pairs,oldRows[0].pairs);
    return rows;
}
function totals(rows){
    const U=rows.slice(1).filter(r=>r.pairs.length);
    return [U.reduce((n,r)=>n+r.pairs.length,0),U.length];
}

// Four distinct starting states. One block advances by one modulo four.
// Two blocks have both join orders, but only four blocks close.
function controls(){
    for(const n of [2,4]){
        const B=W[0].map((z,t)=>{
            const a=[];
            for(let i=0;i<n;i++)a.push(i,t===23?(i+1)%n:i,encode(z),encode(z));
            return Int32Array.from(a);
        });
        const expected=[n===2?1:0];
        equal(clockTrace(B,[W[0]]),expected);
        equal(clockTrace(fuse(B,false),[W[0]]),expected);
    }
    // Also test full-cycle edge support on disjoint loops of length 48 and 96.
    const D=Array.from({length:48},(_,t)=>Int32Array.of(
        0,0,1,0, 1,t===47?2:1,2,0, 2,t===47?1:2,3,0));
    check(support(D).every(g=>g.length===4&&g[2]===1));
}
function verify(replay){
    verifyHistory("verify");
    controls();
    for(let d=19;d<=21;d++){
        const M=result.masks[d];
        check(M.length===21);
        if(d>19)check(M.every((v,i)=>!(v&~result.masks[d-1][i])));
        const count=totals(classify(M,[]));
        equal(count,[[294,35],[259,35],[214,35]][d-19]);
        console.log("closed",d,...count);
    }
    const exclusions=result.fixed;
    for(const [i,j,nums,edge] of exclusions){
        check(i<=j && nums.at(-1)===0);
        check(edge.length===Math.max(0,nums.length-26));
        for(const shifts of edge)check(shifts.length===(i===j?4:8) && shifts.every(c=>c.length>0 && c.at(-1)===0));
        check((result.masks[21][i]>>>j)&1);
        if(replay)equal(follow(W,i,j,Infinity,nums.length),[i,j,nums,edge]);
    }
    const final=classify(result.masks[21],exclusions);
    const expected=final.slice(1).flatMap(r=>r.pairs.filter(([i,j])=>i<=j));
    const seen=new Set(result.frontier.map(([i,j])=>i+','+j));
    check(expected.length===seen.size && expected.every(([i,j])=>seen.has(i+','+j)));
    for(const [i,j,nums] of result.frontier){
        check(nums.length>0 && nums.at(-1)>0);
        if(replay==="all")equal(follow(W,i,j,Infinity,nums.length)[2],nums);
    }
    equal(final,result.rows);
    console.log("remaining histories and parents",...totals(final));
}
function main(mode){
    check(["verify","fixed","trace","physical","full"].includes(mode));
    verify(mode==="full"?"all":mode==="fixed");
    if(mode==="trace"||mode==="full")traceRun();
    if(mode==="physical"||mode==="full")physicalRun();
}
if(require.main===module)main(process.argv[2]||"verify");
module.exports={clockTrace,fuse,joinPaths,support,follow,verify,main};
