"use strict";
const {check,lifts,undo,physical3,waves}=require("./backward_wave.cjs");
const {size,pop}=require("./clock_histories.cjs");
const old=require("./closed_clock.json");
const saved=require("./canonical_cuts.json");
const W=require("./clock_blocks_21.json").map(w=>w.demands);
const equal=(x,y)=>check(JSON.stringify(x)===JSON.stringify(y));

function pruneClock(G,counts) {
    const length=G.length,clockIndex=t=>(t+length)%length;
    const flags=new Int32Array(Math.max(...counts));
    let again=true,stamp=0;
    while (again) {
        again=false;
        for (let j=0;j<2*length;j++) {
            const t=j<length?j:2*length-1-j, off=+(j<length);
            const prev=G[clockIndex(t+1-2*off)], a=G[t];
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
        const left=remap[t],right=remap[clockIndex(t+1)];
        for(let k=0;k<a.length;k+=4){
            a[k]=left[a[k]]-1; a[k+1]=right[a[k+1]]-1;
            check(a[k]>=0 && a[k+1]>=0);
        }
        return a.slice();
    });
}

// Compile inverse to a fixed alphabet. The canonical letter retains the
// code, forward stay bit, reverse stay input and the complete lift set.
function compileAlphabet(){
 const L=[],M=new Map(),lookup=new Map();
 const get=z=>lookup.get(z.join());
 for(let u=-1;u<=10;u++)for(let F=0;F<=1;F++)for(let r=0;r<=1;r++)for(let h=0;h<=1;h++)for(let e=0;e<=2;e++){
   const z=[u,F,r,h,e],ps=lifts(z);
   if(!ps.length)continue;
   const key=[u,F,h,...ps].join();
   if(!M.has(key)){M.set(key,L.length);L.push(z)}
   lookup.set(z.join(),M.get(key));
 }
 check(lookup.size===248&&L.length===128);
 const T=new Int32Array(128*64),mask=new Int32Array(128);
 const physical=physical3(),ok=new Int32Array(128);
 const seen=new Set();
 for(const [s,i] of lookup){
    const z=s.split(',').map(Number),ps=lifts(z);
    let a=0;
    for(let k=0;k<4;k++)if(physical[k].some(([x,y,[u,F,r,h,f]])=>
         z[0]===u&&z[1]===F&&z[2]===r&&z[3]===h&&(z[4]===f||z[4]===2)))a|=1<<k;
    if(seen.has(i))check(ok[i]===a);
    ok[i]=a;
    for(let j=0;j<ps.length;j++){
       const p=ps[j];mask[i]|=1<<p;
       for(let y=0;y<19;y++){
          const next=undo(z,p,y).map(get);
          check(next.length<=2 && !next.includes(undefined));
          const key=(i<<6)+(j<<5)+y;
          let val=0;
          for(let q=next.length-1;q>=0;q--)val=(val<<8)+1+next[q];
          if(seen.has(i))check(T[key]===val);
          T[key]=val;
       }
    }
    seen.add(i);
 }
 return {get,T,mask,ok};
}
const alphabet=compileAlphabet();
function fastStep(G){
 const {T,mask}=alphabet;
 const vertices=G.map(g=>{
    let m=0;
    for(let i=0;i<g.length;i+=4)if(g[i]>=m)m=g[i]+1;
    const p=new Int32Array(m),base=new Int32Array(m);
    for(let i=0;i<g.length;i+=4)p[g[i]]|=mask[g[i+2]];
    let n=0;
    for(let i=0;i<m;i++){base[i]=n;n+=pop(p[i])}
    return {p,base,n};
 });
 const out=G.map((g,t)=>{
    const A=vertices[t],B=vertices[(t+1)%G.length],flip=t%24===23;
    let dst=new Int32Array(g.length*3),n=0;
    for(let j=0;j<g.length;j+=4){
       const x=g[j],y=g[j+1],z=g[j+2];
       let key=z<<6;
       for(let w=mask[z];w;w&=w-1,key+=32){
          const src=A.base[x]+pop(A.p[x]&((w&-w)-1));
          let to=B.base[y];
          for(let b=B.p[y];b;b&=b-1,to++){
              const q=31-Math.clz32(b&-b);
              let v=T[key+(flip?18-q:q)];
              for(;v;v>>>=8){
                  if(n===dst.length){
                     const old=dst;dst=new Int32Array(2*n);dst.set(old);
                  }
                  dst[n]=src;dst[n+1]=to;dst[n+2]=(v&255)-1;n+=4;
              }
          }
       }
    }
    return dst.subarray(0,n);
 });
 return pruneClock(out,vertices.map(v=>v.n));
}
// Every slice of the known physical three-column cycle has one vertex.
// Track its four possible starting phases simultaneously.
function contact(G,offset){
 let src=null,remaining=15;
 const ok=alphabet.ok;
 for(let t=0;t<24;t++){
    const g=G[offset+t];
    let n=0;
    for(let j=1;j<g.length;j+=4)if(g[j]>=n)n=g[j]+1;
    const next=new Uint8Array(n);remaining=0;
    for(let j=0;j<g.length;j+=4){
       const v=ok[g[j+2]];
       if(!v)continue;
       const hit=(src?src[g[j]]:15)&((v|(v<<4))>>>(t%4));
       remaining|=hit;next[g[j+1]]|=hit;
    }
    if(!remaining)return t+1;
    src=next;
 }
 return 0;
}
// Compress a cyclic graph using equal sets of outgoing (or incoming)
// arcs. Hashing only chooses a bucket. Equality compares every member.
function pairedAt(B,t,r) {
    const other=(t+2*r+B.length-1)%B.length,G=B[t],H=B[other];
    let n=0;
    for(let i=r;i<G.length;i+=4) n=Math.max(n,G[i]+1);
    const ix=new Int32Array(n+1);
    for(let i=r;i<G.length;i+=4)ix[G[i]]++;
    let sum=0;
    for(let i=0;i<n;i++){sum+=ix[i];ix[i]=sum}
    ix[n]=sum;
    const data=new Int32Array(sum);
    for(let i=0;i<G.length;i+=4){
        const idx=--ix[G[i+r]],v=G[i+1-r];
        check(G[i+2]<128&&v<16777216);
        const key=(v<<7)+G[i+2];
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
            h=Math.imul(h^v,16777619);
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
            G[k+r]=representative[x];G[k+1-r]=e>>>7;
            G[k+2]=e&127;G[k+3]=0;k+=4;
        }
    }
    check(printed===count);
    B[t]=G.subarray(0,k);
    if(count!==n)for(let k=1-r;k<H.length;k+=4)H[k]=representative[H[k]];
}
function pairedFuse(B,iterations=6){
    for(let p=0;p<iterations;p++){
        const start=size(B);
        for(let i=0;i<B.length;i++)pairedAt(B,p%2?i:B.length-1-i,p%2);
        if(size(B)===start&&p>0)break;
    }
    return B.map(g=>g.slice());
}
// At most 128 start colours. Collisions can only retain extra edges.
function support(B){
 const N=B.map(g=>{let n=0;for(let j=0;j<g.length;j+=4)n=Math.max(n,g[j]+1);return n});
 const s=N.indexOf(Math.min(...N)),w=Math.min(4,(N[s]+31)>>>5);
 if(!w)return B;
 const roots=new Uint32Array(w*N[s]);
 for(let i=0;i<N[s];i++)roots[w*i+((i>>>5)%w)]|=1<<(i&31);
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

function extend(W,i,j,cap,limit,log=()=>{}){
 let B=W[i].concat(W[j]).map(z=>Int32Array.of(0,0,alphabet.get(z),0)),counts=[],tests=[];
 for(let d=1;d<=limit;d++){
   B=fastStep(B);
   if(d%2===0||d>=15)B=pairedFuse(B,4);
   if(d>=15&&size(B)&&d%3===0){
       B=support(B);B=pairedFuse(B,2);
   }
   const n=size(B);
   counts.push(n);log([i,j,d,n]);
   if(!n||n>cap)break;
   if(d>=26){
     const a=contact(B,0),b=i===j?a:contact(B,24);
     tests.push([a,b]);
     if(!a||!b)break;
   }
 }
 return [i,j,counts,tests];
}
function shared(W,ids,d,log=()=>{}){
 let B=Array.from({length:24},(_,t)=>{
   const g=new Int32Array(4*ids.length);
   ids.forEach((v,i)=>{g[i*4]=t?i:0;g[i*4+1]=t===23?0:i;g[i*4+2]=alphabet.get(W[v][t])});
   return g;
 });
 B=pairedFuse(B,6);
 for(let i=1;i<=d;i++){
    B=pairedFuse(fastStep(B),4);
    log([i,size(B)]);
 }
 return B;
}
function cutList() {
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
    return {entries,tables};
}

const {entries:E,tables:rows}=cutList();
const links=rows.map(row=>{
 let r=[];
 for(let p=0;p<19;p++)for(let [y,z] of row[p])r.push(p,y,z);
 return r;
});
function forward(A){
 const counts=A.map(g=>{let n=0;for(let k=0;k<g.length;k+=4)n=Math.max(n,g[k]+1);return 19*n});
 const out=A.map(g=>{
    let n=0;
    for(let k=2;k<g.length;k+=4)n+=links[g[k]].length/3;
    const a=new Int32Array(4*n);let j=0;
    for(let k=0;k<g.length;k+=4){
       const x=g[k]*19,y=g[k+1]*19,l=links[g[k+2]];
       for(let i=0;i<l.length;i+=3){
           a[j]=x+l[i];a[j+1]=y+l[i+1];a[j+2]=l[i+2];j+=4;
       }
    }
    return a;
 });
 return pairedFuse(pruneClock(out,counts),6);
}
function outerRun(k,log=()=>{}){
 let A=physical3().map(g=>{
    const [u,F,r,h,f]=g[0][2];
    const idx=E.findIndex(v=>String(v)===String([u,f,F,h,3]));
    check(idx!==-1); return Int32Array.of(0,0,idx,0);
 });
 for(let n=4;n<=k;n++){
    A=forward(A);log([n,size(A)]);
 }
 return A;
}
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
 const Z=E.map(([u,f,F,h,m])=>{
     let r=new Set();
     for(let k=0;k<2;k++)if(m&(1<<k))for(let e of [f,2]){
        const z=alphabet.get([u,F,k,h,e]);
        if(z!==undefined)r.add(z);
     }
     return [...r];
 });
 return A.map(g=>{
   let n=0,s=0;
   for(let k=0;k<g.length;k+=4){n=Math.max(n,1+g[k]);s+=Z[g[k+2]].length}
   const a=new Int32Array(4*s);let j=0;
   for(let k=0;k<g.length;k+=4){
      let z=Z[g[k+2]];
      for(let q=0;q<z.length;q++){
          a[j]=g[k];a[j+1]=g[k+1];a[j+2]=z[q];j+=4;
      }
   }
   return csr(a,n);
 });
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
        const M=128,seen=new Array(M*M);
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
function widen(W,d,k0,k1,log){
 const B=shared(W,[0,1,2,3,4,5,6,7,8,9,10,11,20],d,log);
 let A=outerRun(k0,log);
 const rows=[];
 for(let k=k0;k<=k1;k++){
    if(k>k0)A=forward(A);
    log(["k",k,size(A)]);
    const checkPhase=joinPaths(B,A,7,17);
    let shifts=[];
    for(let i=0;i<4;i++){
        let hit=checkPhase(i);log([d+3+k,i,hit]);shifts.push(hit);
    }
    rows.push([d+3+k,size(B),size(A),shifts]);
 }
 return rows;
}


// Earlier run on (3,10) used the uncompiled transition and checked
// each physical phase separately. Preserve that run for replay.
function reference310(){
 const {encode,letters,raw}=require("./backward_wave.cjs");
 const {denseStep:fixedStep}=require("./clock_histories.cjs");
 const {fuse}=require("./closed_clock.cjs");
 const pairedFuse=(B,retain,count)=>fuse(B,retain,count);

// Use the raw-lift equivalence to canonicalize the pending demand.
const projection=[], representative=new Map();
function canonical(z){
 if(projection[z]!==undefined)return projection[z];
 const [u,F,r,h]=letters[z];
 const k=[u,F,h,...raw[z]].join();
 if(!representative.has(k)) representative.set(k,z);
 return projection[z]=representative.get(k);
}
function canonStep(B){
 const C=fixedStep(B);
 for(const g of C)for(let j=2;j<g.length;j+=4)g[j]=canonical(g[j]);
 return C;
}
function boundary(B,offset) {
 let out=[];
 const A=physical3(),M=A.map(g=>letters.map(([u,F,r,h,e])=>+g.some(([x,y,[a,b,c,d,f]])=>u===a&&b===F&&c===r&&d===h&&(e===2||e===f))));
 for(let shift=0;shift<4;shift++){
   let prev=null;
   for(let i=0;i<24;i++){
     const g=B[i+offset],ok=M[(shift+i)%4];
     let n=0;
     for(let k=1;k<g.length;k+=4)n=Math.max(n,g[k]+1);
     const next=new Uint8Array(n);
     let alive=false;
     for(let k=0;k<g.length;k+=4)if(ok[g[k+2]]&&(!prev||prev[g[k]])){next[g[k+1]]=1;alive=true}
     if(!alive){out.push(i+1);break}
     prev=next;
   }
 }
 return out;
}

 function probe(W,i,j,cap,limit,log){
 let B=W[i].concat(W[j]).map(z=>Int32Array.of(0,0,encode(z),0)),counts=[],edges=[];
 for(let d=1;d<=limit;d++){
   B=canonStep(B);
   if(d%2===0||d>=15)B=pairedFuse(B,true,4);
   if(d>=15&&size(B)&&d%3===0) {
       B=support(B);B=pairedFuse(B,true,2);
   }
   const n=size(B);
   counts.push(n);log([i,j,d,n]);
   if(!n || n>cap)break;
   if(d>=26){
     let a=boundary(B,0);
     if(i!==j)a.push(...boundary(B,24));
     edges.push(a);
     if(a.length!==(i===j?4:8))break;
   }
 }
 return [i,j,counts,edges];
}
 return probe(W,3,10,1800000,90,()=>{});
}

function separate(){
 const {T,mask}=alphabet;
 const row=Array.from(mask,(bits,x)=>{
    const a=[];
    for(let m=bits,off=x*64;m;m&=m-1,off+=32){
       const p=31-Math.clz32(m&-m);
       for(let y=0;y<19;y++)for(let v=T[off+y];v;v>>>=8)
          a.push([19*p+y,(v&255)-1]);
    }
    return a;
 });
 const width=paths=>new Set(paths.map(a=>[...new Set(a)].sort((x,y)=>x-y).join())).size;
 const one=row.map(a=>a.map(([k])=>k));
 const two=row.map(a=>a.flatMap(([k,x])=>one[x].map(v=>361*k+v)));
 return [row.filter(a=>!a.length).length,width(one),width(two)];
}
function controls(){
    equal(separate(),[4,117,125]);
    // The (1,1) control is the actual ring. Check exact wave demands
    // along a full clock, including the two complement transitions.
    let B=W[1].concat(W[1]).map(z=>Int32Array.of(0,0,alphabet.get(z),0));
    for(let d=0;d<=5;d++){
        const col=9-d;
        let src=new Set([0]);
        // Verify the path from every possible origin after the first layer.
        const starts=new Set();
        for(let k=0;k<B[0].length;k+=4)starts.add(B[0][k]);
        let closed=false;
        for(const x of starts){
            src=new Set([x]);
            for(let t=0;t<48;t++){
                const w=waves[t%24],g=B[t];
                const z=alphabet.get([w.u[col],w.F[col],w.b[col+1],w.H[col+1],
                                     w.p[col+1]===9?w.f[col]:2]);
                const next=new Set();
                for(let k=0;k<g.length;k+=4)
                    if(g[k+2]===z&&src.has(g[k]))next.add(g[k+1]);
                src=next;
                if(!src.size)break;
            }
            if(src.has(x)){closed=true;break}
        }
        check(closed);
        if(d<5)B=pairedFuse(support(pairedFuse(fastStep(B),4)),2);
    }
    // A compatible physical word lasts the whole window in the
    // matching phase. All other phase offsets must fail.
    const A=physical3();
    const C=Array.from({length:24},(_,t)=>{
        const [u,F,r,h,f]=A[t%4][0][2];
        return Int32Array.of(0,0,alphabet.get([u,F,r,h,f]),0);
    });
    const test=joinPaths(C,outerRun(3),0,24);
    check(test(0)===null && contact(C,0)===0);
    for(let k=1;k<4;k++)equal(test(k),[0]);
    C[4]=C[5].slice();
    check(contact(C,0)===5);
    const ids=[...new Set(old.frontier.flatMap(([i,j])=>[i,j]))].sort((a,b)=>a-b);
    equal(ids,[0,1,2,3,4,5,6,7,8,9,10,11,20]);
    check(old.frontier.length===31);
    equal(size(shared(W,ids,4)),998);
    equal(size(outerRun(5)),352);
}
function verify(mode){
    controls();
    const removed=new Set();
    for(const [i,j,n,tests] of saved.extensions){
        check(i<=j && old.frontier.some(([a,b])=>a===i&&b===j));
        if(n.at(-1)===0){
            check(n.slice(0,-1).every(x=>x>0));
            check(tests.length===Math.max(0,n.length-26));
            for(const v of tests)check(v.length===2&&v.every(k=>k>0&&k<=24));
            removed.add(i+','+j);
        }
        if(mode==="full"||(mode==="fixed"&&n.at(-1)===0)){
            const cap=n.at(-1)&&tests.length<n.length-25?n.at(-1)-1:Infinity;
            const R=extend(W,i,j,cap,n.length);
            equal([R[0],R[1],R[2]],[i,j,n]);
            equal(R[3],tests);
            console.log("replayed",i,j,n.length,n.at(-1));
        }
    }
    const [a,b,c,e]=saved.reference;
    check(a===3 && b===10 && c.length===46 && e.length===20);
    for(const row of e)check(row.length===8 && row.every(k=>k>0&&k<=24));
    if(mode==="full"||mode==="reference")equal(reference310(),saved.reference);
    const rest=old.frontier.filter(([i,j])=>!removed.has(i+','+j)).map(([i,j])=>[i,j]);
    equal(rest,saved.remaining);
    equal(saved.widths.map(w=>w[0]),[32,33]);
    for(const [m,right,left,counts] of saved.widths){
        check(right>0&&left>0&&counts.length===4);
        check(counts.every(a=>a.length>0&&a.length<=16&&a.at(-1)===0));
    }
    if(mode==="physical"||mode==="full"){
        equal(widen(W,20,9,10,console.log),saved.widths);
    }
    console.log("unresolved",rest.length,"ordered",rest.reduce((n,[i,j])=>n+1+(i!==j),0));
}
function main(args){
    const [mode="verify",a,b,limit="60",cap="1500000"]=args;
    if(mode==="extend"){
        const i=Number(a),j=Number(b);
        check(old.frontier.some(([x,y])=>x===i&&y===j));
        console.log(JSON.stringify(extend(W,i,j,Number(cap),Number(limit),console.log)));
    }else{
        check(["verify","physical","fixed","full","reference"].includes(mode));
        verify(mode);
    }
}
if(require.main===module)main(process.argv.slice(2));
module.exports={extend,shared,widen,contact,controls};
