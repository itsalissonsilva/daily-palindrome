"use strict";
// Companion to GSSS_REACH.md. All arrays are in units-first order.
// Forward cut [u,f,F,h,M], inverse demand [u,F,r,h,e].
// No imports from or writes to agent work directories.
function check(v,msg="verification failed"){if(!v)throw Error(msg)}
const tau=v=>v===-1?10:v===10?-1:v;
function ring(row){
 const n=row.length,at=i=>(i+n)%n;
 const carry=p=>{
   check(p.some(x=>x!==9));
   let c=0;
   return p.concat(p).map(x=>c=+(x+c>=10)).slice(n);
 };
 let p=row,F=row.map(()=>0),H=row.map(()=>0),st=[];
 for(let j=0;j<4;j++){
    const f=carry(p),b=carry([...p].reverse()).reverse();
    const y=p.map((x,i)=>{
       const k=at(j?i:i-1);
       return (x+f[at(i-1)])%10+(p[k]+b[at(k+1)])%10;
    });
    if(j)for(let i=0;i<n;i++){F[i]|=f[i]<<(j-1);H[i]|=b[i]<<(j-1)}
    st.push({p,f,b,y});p=y;
 }
 const {f,b}=st[0],u=row.map((v,i)=>v+f[i]-10*b[i]);
 const demand=row.map((_,i)=>[u[i],F[i],b[at(i+1)],H[at(i+1)],row[at(i+1)]===9?f[i]:2]);
 return {p:row,f,b,u,F,H,demand,st,y:p}
}
function clock(row,n){
 const w=[];
 let p=row;
 for(let i=0;i<n;i++){let t=ring(p);w.push(t);p=t.y}
 check(String(p)===String(row),'clock '+row+' '+n);
 return w;
}
function lifts([u,F,r,h,e]){
 const out=[];
 for(let p=0;p<=18;p++){
   const b=+(p+r>=10),f=u+10*b-p;
   if((f===0||f===1)&&(e===2||e===f)&&+(p+f>=10)===f)out.push(p);
 }
 return out;
}
function undo([u,F,r,h,e],p,y){
 const b=+(p+r>=10), f=u+10*b-p,ans=[];
 function go(a,k,L,H){
   if(k<0){
     const v=a-tau(u);
     if(v< -1||v>10||(v===-1&&!(L&1))||(v===10&&(L&1)))return;
     const z=[v,L,b,H,p===9?f:2];
     if(lifts(z).length)ans.push(z);
     return;
   }
   const R=(h>>k)&1,J=(F>>k)&1,l=(a&1)^R;
   for(let c=0;c<=1;c++){
     const q=(a-R-l)/2+5*(J+c);
     if(q<0||q>18||+(q+l>=10)!==J||+(q+R>=10)!==c)continue;
     go(q,k-1,L|(l<<k),H|(c<<k));
   }
 }
 go(y,2,0,0);
 return ans;
}
const targets=[[3,18,3],[15,0,15],[0,9,18,9],[0,13,4,13],[2,2,10,10],[9,11,11,9,7,7],[9,15,15,9,3,3],[9,16,12,16,9,2,6,2],[9,10,3,3,10,9,8,15,15,8]];


const letters=[],idx=new Map(),raw=[],cache=[];
function encode(z){
 const k=z.join();
 if(!idx.has(k)){idx.set(k,letters.length);letters.push(z);raw.push(lifts(z))}
 return idx.get(k)
}
function step(z,p,y){
 const k=(z*19+p)*19+y;
 return cache[k]??=undo(letters[z],p,y).map(encode)
}
function trim(B){
 const n=B.length;
 let changed=true;
 while(changed){
   changed=false;
   for(let s=0;s<2*n;s++){
     const t=s<n?s:n*2-1-s,r=+(s<n);
     const have=new Set(B[(t+n+1-2*r)%n].map(e=>e[r]));
     const next=B[t].filter(e=>have.has(e[1-r]));
     if(next.length<B[t].length){B[t]=next;changed=true}
   }
 }
 return B;
}
function expand(B){
 const n=B.length;
 const opts=B.map(g=>{
   const s=new Map();
   for(let [x,y,z] of g){
      if(!s.has(x))s.set(x,new Set());
      for(let p of raw[z])s.get(x).add(p);
   }
   return s;
 });
 const ids=B.map(()=>new Map());
 function id(t,x,p){
    const k=x*19+p,m=ids[t];if(!m.has(k))m.set(k,m.size);
    return m.get(k)
 }
 const C=B.map((g,t)=>{
   let out=[];const k=(t+1)%n;
   for(let [x,y,z] of g)for(let p of raw[z])for(let a of opts[k].get(y))for(let v of step(z,p,a))
       out.push([id(t,x,p),id(k,y,a),v,p]);
   return out;
 });
 return trim(C);
}
function start(w,j){return w.map(t=>[[0,0,encode(t.demand[j])]])}


function phys(v){
 const [u,F,r,h,e]=letters[v];
 return u===1&&F===0&&h===2&&e!==0;
}
function closed(B){
 const n=B.length,root=B.map(g=>new Set(g.map(e=>e[0]))),sizes=root.map(x=>x.size),k=sizes.indexOf(Math.min(...sizes));
 const seen=B.map(()=>new Set());
 for(let x of root[k]){
    let reach=[new Set([x])];
    for(let s=0;s<n;s++){
       const g=B[(s+k)%n],to=new Set();
       for(let e of g)if(reach[s].has(e[0]))to.add(e[1]);
       reach.push(to)
    }
    if(!reach[n].has(x))continue;
    let r=new Set([x]);
    for(let s=n-1;s>=0;s--){
       const t=(k+s)%n,g=B[t],from=new Set();
       for(let e of g)if(reach[s].has(e[0])&&r.has(e[1])){
          seen[t].add(e);from.add(e[0]);
       }
       r=from
    }
 }
 return B.map((g,t)=>g.filter(e=>seen[t].has(e)));
}
function count(B){return B.reduce((n,g)=>n+g.length,0)}
function contact(B){return trim(B.map(g=>g.filter(e=>phys(e[2]))))[0].length>0}
function sign(B){return JSON.stringify(B.map(g=>g.map(([a,b,z])=>[a,b,z])))}
function probe(w,j,n,cap,strict){
 let B=start(w,j),seen=new Map(),s=[];
 for(let d=0;d<=n;d++){
    if(!count(B))return ['empty',d,s];
    if(contact(B))return ['contact',d,s];
    if(count(B)>cap)return ['large',d,count(B),s];
    let k=sign(B);
    if(seen.has(k))return ['repeat',seen.get(k),d,s];
    s.push(count(B));seen.set(k,d);
    B=expand(B);if(strict)B=closed(B);
 }
 return ['open',s];
}

function forwardTable(){
 let E=[],id=new Map(),T=[],amb=0;
 function intern(v){
    let k=v.join();if(!id.has(k)){id.set(k,E.length);E.push(v)}return id.get(k)
 }
 intern([1,1,0,2,3]);
 for(let [u,f,F,H,mask] of E){
    const row=[];
    for(let p=0;p<=18;p++){
      let choices=new Map();
      for(let r=0;r<2;r++){
        let b=+(p+r>=10),g=+(p+f>=10),v=p+g-10*b;
        if(!(mask&(1<<b)))continue;
        for(let h=0;h<8;h++){
           let q=u+tau(v),J=0,C=0;
           for(let k=0;k<3;k++){
              const l=(F>>k)&1,t=(h>>k)&1;
              C|=+(q+t>=10)<<k;J|=+(q+l>=10)<<k;
              q=(q+t)%10+(q+l)%10;
           }
           if(C!==H)continue;
           const opt=[v,g,J,h,1<<r];
           if(!choices.has(q))choices.set(q,[]);
           let a=choices.get(q),b0=a.find(x=>x.slice(0,4).join()===opt.slice(0,4).join());
           if(b0)b0[4]|=1<<r;
           else {if(a.length)amb++;a.push(opt)}
        }
      }
      let edges=[];
      for(let [y,arr] of choices)for(let z of arr)edges.push([y,intern(z)]);
      row.push(edges);
    }
    T.push(row);
 }
 return {T,E,amb};
}
const {T,E,amb}=forwardTable();
function append(X,emit){
 const n=X.length,Y=Array(n),p=Array(n);
 function go(i,x,s){
    p[i]=x;
    for(let [y,v] of T[X[i]][x]){
       Y[i]=v;
       if(i+1===n){if(y===s)emit(Y,p)}
       else go(i+1,y,s)
    }
 }
 for(let s=0;s<19;s++)go(0,s,s)
}


function search(k,cap){
 let roots=[new Array(k).fill(0)],R=new Map([[roots[0].join(),0]]),p=[-1],level=[0],counts=[1],edges=0;
 for(let q=0;q<roots.length;q++){
    append(roots[q],(v,w)=>{
       edges++;
       if(roots.length>=cap)return;
       const id=v.join();
       if(!R.has(id)){
          R.set(id,roots.length);
          roots.push(v.slice());level.push(level[q]+1);p.push(q);
          counts[level[q]+1]=(counts[level[q]+1]||0)+1;
       }
    })
    if(roots.length>=cap)break;
 }
 return {roots,R,p,level,counts,edges}
}

function core(a){
 const {roots,R}=a;
 let graph=roots.map(x=>{
  let e=[];append(x,(v,p)=>{let y=R.get(v.join());check(y!==undefined);e.push([y,p.slice()])});return e;
 });
 let alive=graph.map(()=>true),C=0;
 for(;;){
   const incoming=new Uint8Array(alive.length);
   for(let i=0;i<alive.length;i++)if(alive[i])for(let [y] of graph[i])incoming[y]=1;
   let D=0;
   for(let i=0;i<alive.length;i++)if(alive[i]){
      alive[i]=incoming[i]&&graph[i].some(([y])=>alive[y]);if(alive[i])D++;
   }
   if(C===D)break;C=D;
 }
 let live=alive.flatMap((v,i)=>v?[i]:[]);
 return {graph,alive,live};
}


function cap(C,[u,f,F,H,mask]){
 let c=f,d=[];
 for(let x of C){d.push((x+c)%10);c=+(x+c>=10)}
 if(!(mask&(1<<c)))return null;
 d.push(u-f+c);
 let a=d.map((x,i)=>x+d[d.length-1-i]);
 for(let j=0;j<3;j++){
    c=(F>>j)&1;
    d=a.map(x=>{let y=x+c;c=+(y>=10);return y%10});
    if(c!==((H>>j)&1))return null;
    a=d.map((x,i)=>x+d[d.length-1-i]);
 }
 return a;
}


function local(X,k){
 const U=new Map();
 function rec(row,y,j){
    if(row.length===k){
        if(!U.has(row.join()))U.set(row.join(),[]);
        U.get(row.join()).push(y);return;
    }
    for(let p=0;p<19;p++)if(row.length||p!==9)
      for(let [v,z] of T[j][p])rec(row.concat(p),y.concat(v),z)
 }
 rec([],[],X);
 return U;
}

// Remove prefixes with no compatible continuation.
function prune(M,k){
 let hist=[];
 for(;;){
   let prev=M.map(m=>m.size);
   let ht=[];
   for(let t=0;t<3;t++){
      const A=M[t],B=M[(t+1)%3],S=Array.from({length:k+1},()=>new Set());
      for(let key of B.keys()){
         let p=key.split(',');
         for(let i=0;i<=k;i++)S[i].add(p.slice(0,i).join());
      }
      let dist=Array(k+1).fill(0)
      for(let [key,ys] of A){
        let Z=ys.filter(y=>{
          let j=0;while(y[j]===9)j++;
          if(!S[k-j].has(y.slice(j).join()))return false;
          dist[j]++;return true;
        });
        if(!Z.length)A.delete(key);else A.set(key,Z)
      }
      ht.push(dist)
   }
   const a=M.map(m=>m.size);
   hist.push(a);
   if(String(prev)===String(a))return {hist,M,ht}
 }
}

// Zero-cost arcs complete a partial word. Each other arc advances one round.
function tight(M,k){
 const edges=[],base=new Map(),states=[];
 function id(t,s){let key=t+'|'+s;if(!base.has(key)){base.set(key,states.length);states.push([t,s])}return base.get(key)}
 for(let t=0;t<M.length;t++)for(let [s,Y] of M[t]){
    let a=s.split(','),x=id(t,s);
    for(let i=0;i<k;i++)edges.push([id(t,a.slice(0,i).join()),id(t,a.slice(0,i+1).join()),0]);
    for(let y of Y){
       let j=0;while(y[j]===9)j++;
       edges.push([x,id((t+1)%M.length,y.slice(j).join()),2*j-1])
    }
 }
 const n=states.length,d=new Int32Array(n);
 for(let i=0;i<n;i++){
   let diff=false;
   for(let [x,y,z] of edges)if(d[y]>d[x]+z){diff=true;d[y]=d[x]+z}
   if(!diff)break;
   if(i===n-1)return null;
 }
 let e=edges.filter(([x,y,z])=>d[y]===d[x]+z);
 while(true){
    const f=new Set(e.map(([x])=>x)),b=new Set(e.map(([x,y])=>y));
    const v=e.filter(([x,y])=>b.has(x)&&f.has(y));if(v.length===e.length)break;e=v;
 }
 const U=M.map(()=>new Set()),dist=M.map(()=>new Set());
 for(let [x,y,z] of e)if(z!==0){
    U[states[x][0]].add(states[x][1]);dist[states[x][0]].add((z+1)/2)
 }
 return {U,dist:dist.map(s=>[...s]),e,d,states}
}
function extendFront(m,X){
 const M=X.map(()=>new Map());
 for(let t=0;t<X.length;t++){
  for(let s of m[t]){
     let a=s.split(',').map(Number);
     function rec(i,z,y){
       if(i===a.length){
          for(let p=0;p<19;p++)for(let [v,w] of T[z][p]){
             let key=s+','+p;
             if(!M[t].has(key))M[t].set(key,[]);
             M[t].get(key).push(y.concat(v))
          }
       }else for(let [v,w] of T[z][a[i]])rec(i+1,w,y.concat(v));
     }
     rec(0,X[t],[])
  }
 }
 return M;
}
const CMap=new Map(),CID=[];
// For fixed u and p, 10*b-f is known. The raw lift list is sufficient.
function canonId(v){
 if(CID[v]!==undefined)return CID[v];
 const [u,F,r,h]=letters[v],key=[u,F,h,...raw[v]].join();
 if(!CMap.has(key))CMap.set(key,v);return CID[v]=CMap.get(key)
}
function before(X,emit){
 let n=X.length,V=Array(n);
 function recur(i,p,r){
   const next=i+1===n?[r]:raw[X[i+1]];
   for(let y of next)for(let z of step(X[i],p,y)){
      V[i]=canonId(z);if(i+1===n)emit(V);else recur(i+1,y,r)
   }
 }
 for(let r of raw[X[0]])recur(0,r,r)
}
function rotMin(v){
 const n=v.length;let k=0;
 for(let j=1;j<n;j++)for(let i=0;i<n;i++){
    const d=v[(j+i)%n]-v[(k+i)%n];if(!d)continue;
    if(d<0)k=j;break
 }
 return v.slice(k).concat(v.slice(0,k))
}
function explorePast(tile,n,cap,log){
 let S=Array.isArray(tile[0])?rotMin(tile.map(v=>canonId(encode(v)))):rotMin(clock(tile,n).map(w=>canonId(encode(w.demand[0]))));
 const ids=new Map([[S.join(),0]]),P=[-1],front=[S],counts=[];
 let l=1,d=0;
 for(let i=0;i<front.length;i++){
    if(i===l){d++;l=front.length;log([d,i,l-i])}
    if(front[i].every(phys)){
       let path=[];
       for(let k=i;k>=0;k=P[k])path.push(front[k].map(v=>letters[v]));
       return ['hit',d,path]
    }
    before(front[i],V=>{
       const x=rotMin(V),h=x.join();
       if(!ids.has(h)){ids.set(h,front.length);front.push(x);P.push(i)}
    });
    if(front.length>=cap)return ['large',d,front.length];
 }
 return ['excluded',d,front.length]
}

function reflectWords(n,c,emit){
 const p=new Array(n).fill(-1);
 function rec(i){
    if(i===n){emit(p.slice());return}
    if(p[i]>=0){rec(i+1);return}
    const j=(c-i+n)%n;
    for(let v=0;v<=18;v++) {p[i]=p[j]=v;rec(i+1)}
    p[i]=p[j]=-1;
 }
 rec(0)
}
function rotate(p,i){return p.slice(i).concat(p.slice(0,i))}
function canon(p){let s=p.join();for(let i=1;i<p.length;i++){let t=rotate(p,i).join();if(t<s)s=t}return s}
function fastRound(p){
 const n=p.length,lo=new Int8Array(n),hi=new Int8Array(n),a=p.slice();
 for(let j=0;j<4;j++){
    let s=a.findIndex(x=>x!==9);
    if(s<0)return null;
    let l=+(a[s]>9),r=l;
    for(let k=1;k<=n;k++){
       const x=(s+k)%n,y=(s+n-k)%n;
       const u=a[x]+l,v=a[y]+r;
       lo[x]=u%10;l=+(u>=10);hi[y]=v%10;r=+(v>=10)
    }
    for(let i=0;i<n;i++)a[i]=lo[i]+hi[j?i:(i+n-1)%n]
 }
 return a
}
function symmetric(k){
 let waves=new Map(),ct=0;
 // one representative of each axis type
 for(let c=0;c<(k%2?1:2);c++)reflectWords(k,c,p=>{
    ct++;let a=p;
    for(let t=0;t<k&&a;t++)a=fastRound(a);
    if(!a||String(p)!==String(a))return;
    let b=p;
    for(let t=0;t<k;t++){if(waves.has(canon(b)))return;b=fastRound(b)}
    waves.set(canon(p),p);
 })
 return {ct,waves:[...waves.values()]}
}
function J(u,F,h){
  const w=x=>4*(x&1)+2*((x>>1)&1)+(x>>2);
  return 8*u+w(F)-w(h)
}
function flow(w,j){
 let x=0;
 for(let s of w)x=(x*7+J(s.u[j],s.F[j],s.H[(j+1)%s.p.length]))%9;
 return (x+9)%9;
}

function same(a,b){return JSON.stringify(a)===JSON.stringify(b)}
function physicalStep(P,r,h){
 let a=P,fs=0,g,u;
 const phases=[];
 for(let j=0;j<4;j++){
   phases.push(a[0]);
   const n=a.length,lo=[],hi=[];
   let f=0,b=j?(h>>(j-1))&1:r;
   for(let x of a){lo.push((x+f)%10);f=+(x+f>=10)}
   for(let i=n-1;i>=0;i--){hi[i]=(a[i]+b)%10;b=+(a[i]+b>=10)}
   check(b===+(j===0));
   if(!j){
     g=f;u=hi[n-1]+f-r;
     a=lo.map((x,i)=>x+(i?hi[i-1]:1));
   }else{
     fs|=f<<(j-1);a=lo.map((x,i)=>x+hi[i]);
   }
 }
 check(String(phases)==="10,1,2,5");
 return {a,u,g,fs};
}
// For controls only. Split a symmetric row into ordinary digits and
// check every step using an actual decimal integer.
function replay(row){
 const n=row.length,d=[];
 for(let i=0;i*2<n;i++){
   let x=row[i];check(x===row[n-1-i]);
   if(i===n-1-i)check(!(x%2));
   d[i]=x>>1;d[n-1-i]=x-d[i];
 }
 let N=BigInt(d.reverse().join(""));
 for(let j=0;j<4;j++){
   const s=String(N);N+=BigInt([...s].reverse().join(""));
   check(String(N).length===s.length+ +(j===0));
 }
 const s=String(N);
 return [...s].map((x,i)=>Number(x)+Number(s[s.length-1-i]));
}
function extract(a,graph,idx){
 const ids=a.roots[idx],X=ids.map(v=>E[v]),cols=[];
 for(let k=idx;k;k=a.p[k]){
    const e=graph[a.p[k]].find(([y])=>y===k);cols.unshift(e[1])
 }
 const rows=X.map((_,i)=>[10,...cols.map(q=>q[i])]);
 X.forEach(([u,f,F,h,mask],t)=>{
    for(let r=0;r<2;r++)if(mask&(1<<r)){
       let s=physicalStep(rows[t],r,h);
       check(same(s.a,rows[(t+1)%rows.length])&&s.g===f&&s.u===u&&s.fs===F);
    }
 });
 return {rows,X}
}
function traces3(){
 const a=search(3,30000);check(a.roots.length<30000);
 const {graph,alive,live}=core(a);
 check(live.length===12);
 const pieces=[];
 for(let k of live){
    let i=k,cycle=[],tile=[];
    do{
       check(cycle.length<12);
       const options=graph[i].filter(([v])=>alive[v]);check(options.length===1);
       cycle.push(i);tile.push(options[0][1][0]);i=options[0][0];
    }while(i!==k);
    if(k===Math.min(...cycle))pieces.push({...extract(a,graph,k),tile});
 }
 check(String(pieces.map(v=>v.tile.length))==="9,1,1,1");
 const mixed=pieces[1];
 for(let h=1;h<=3;h++)for(let j=0;j<3;j++)
    check(same(pieces[h].X[j],mixed.X[(j+h-1)%3]));
 return {vertices:a.roots.length,edges:a.edges,asymmetric:pieces[0],mixed}
}
function fronts(cuts){
 const X=cuts.map(v=>E.findIndex(z=>same(z,v)));
 for(let id of X)check(id>=0&&same(T[id][9],[[9,id]]));
 let M=X.map(x=>local(x,3)),table=[];
 for(let k=3;k<=6;k++){
   prune(M,k);
   let v=tight(M,k);check(v!==null);
   table.push({k,rows:M.map(m=>m.size),tight:v.U.map(m=>m.size),shift:v.dist});
   M=extendFront(v.U,X)
 }
 check(table.at(-1).rows.every(n=>!n));
 return table;
}
function physicalTree(k){
 const s=search(k,200000);check(s.roots.length<200000);
 check(s.edges===s.roots.length-1);
 return {k,vertices:s.roots.length,edges:s.edges,maxIndex:s.counts.length-1,levels:s.counts};
}
function mixedLetter(code){
 const f=code&1,F=code>>1;
 return [f?10:-1,f,F,7-F,f?1:2]
}
const centers=[[[[10,11,0,11,10],14,0],[[8,4,17,17,4,8],1,1],[[8,7,18,7,8],1,0],[[10,14,1,1,14,10],14,1]],[[[15,3,16,16,18,16,16,3,15],10,1],[[18,8,3,1,1,3,8,18],2,0]],[[[3,15,2,2,0,2,2,15,3],5,1],[[0,10,15,17,17,15,10,0],13,0]]];
function centerProof(data){
 // Build a separate exterior for each time as a local check.
 const parent=[null];
 for(let i=0;i<E.length;i++)for(let p=0;p<19;p++)for(let [,z] of T[i][p])
    if(parent[z]===undefined)parent[z]=[i,p];
 let tests=0;
 for(let t=0;t<data.length;t++){
    const [C,c,n]=data[t],z=mixedLetter(c),v=E.findIndex(x=>same(x,z));
    check(v>=0&&same(T[v][9],[[9,v]]));
    const R=data[(t+1)%data.length][0],P=[];
    for(let k=v;k;k=parent[k][0])P.unshift(parent[k][1]);
    P.unshift(10);
    const D=physicalStep(P,1-z[1],z[3]);
    check(D.fs===z[2]&&D.g===z[1]&&D.u===z[0]);
    for(let h=0;h<=3;h++){
       const pad=(a,m)=>{let b=Array(m).fill(9);return b.concat(a,b)};
       const src=pad(C,h),dst=pad(R,h+n);
       check(same(cap(src,z),dst));
       check(same(replay(P.concat(src,P.slice().reverse())),D.a.concat(dst,D.a.slice().reverse())));
       tests++;
    }
 }
 return {data,tests};
}

// The flag controls the two larger complete backwards searches.
function classify6(deep){
 const cases=symmetric(6),answers=[];
 check(cases.ct===137180&&cases.waves.length===15);
 for(let p of cases.waves){
    const w=clock(p,6),j=flow(w,0);
    check(p.every((_,i)=>flow(w,i)===j));
    if(j!==0){answers.push([p,"flux",j]);continue}
    const a=probe(w,0,18,500,false);
    if(a[0]==="repeat"){answers.push([p,"strip",a[1],a[2]]);continue}
    const t=p.slice(0,3);
    check(same(t,[2,8,8])||same(t,[8,5,5]));
    const expected=t[0]===2?["excluded",37,1033325]:["excluded",15,51875];
    if(deep){
       const cert=explorePast(t,6,1100000,()=>{});
       check(same(cert,expected),JSON.stringify(cert))
    }
    answers.push([p,"cyclic",expected[1],expected[2]])
 }
 return answers
}
function testTiles(){
 return targets.map((p,i)=>{
    const w=clock(p,2*p.length);
    for(let t of w)for(let j=0;j<p.length;j++){
       let r=(j+p.length-1)%p.length;
       check(undo(t.demand[j],t.p[j],t.y[j]).some(z=>same(z,t.demand[r])));
    }
    if([3,4,7].includes(i))return [p,i===7?"defect":"tree"];
    const a=probe(w,0,20,1000,false);check(a[0]==="repeat");
    return [p,"strip",a[1],a[2],a[3]];
 })
}
function review(deep){
 check(E.length===1084&&amb===20);
 let i=traces3();
 const w=i.asymmetric.tile;
 check(!w.some((_,j)=>same(rotate(w,j),w.slice().reverse())));
 check(same(ring(w).y,rotate(w,3)));
 return {table:E.length,amb,physical:[1,2,4,5,7,8].map(physicalTree),
    paths:i,drift:fronts(i.mixed.X),centers:centers.map(centerProof),
    targets:testTiles(),six:classify6(deep)}
}
function markExpand(B){
 const n=B.length;
 const opts=B.map(g=>{
   const s=new Map();
   for(let [x,y,z,_,m] of g){
      if(!s.has(x))s.set(x,new Set());
      for(let p of raw[z])s.get(x).add(p);
   }
   return s;
 });
 const ids=B.map(()=>new Map());
 function id(t,x,p){
    const k=x*19+p,m=ids[t];if(!m.has(k))m.set(k,m.size);
    return m.get(k)
 }
 const C=B.map((g,t)=>{
   let out=[];const k=(t+1)%n;
   for(let [x,y,z,_,m] of g)for(let p of raw[z])for(let a of opts[k].get(y))for(let v of step(z,p,a))
       out.push([id(t,x,p),id(k,y,a),v,p,m]);
   return out;
 });
 return trim(C);
}

function audit(w,j,n){
 const l=w[0].p.length,b=(j+l-1)%l;
 let B=expand(start(w,j));
 let tags=[];
 for(let [t,g] of B.entries())for(let e of g){
    e[4]=tags.length;tags.push([e[3],letters[e[2]],e[3]===w[t].p[j]&&e[2]===encode(w[t].demand[b])]);
 }
 for(let d=2;d<=n;d++)B=markExpand(B);
 return B.map(g=>[...new Set(g.map(e=>e[4]))].map(i=>tags[i]))
}

function compress(B){
 const N=B.length;
 for(let q=0;q<6;q++){
    let r=q%2,changed=false;
    for(let t=0;t<N;t++){
        const i=r?t:N-1-t,j=(i+2*r-1+N)%N;
        const groups=new Map(),id=new Map(),rep=new Map();
        for(let e of B[i]){
           let x=e[r],k=e[1-r]+','+e[2];
           if(!groups.has(x))groups.set(x,new Set());
           groups.get(x).add(k);
        }
        for(let [x,S] of groups){
           let h=[...S].sort().join('|');if(!id.has(h))id.set(h,x);
           rep.set(x,id.get(h))
        }
        if(rep.size===id.size)continue;
        changed=true;
        B[i]=B[i].filter(e=>rep.get(e[r])===e[r]);
        let used=new Set();
        B[j]=B[j].filter(e=>{
           e[1-r]=rep.get(e[1-r]);const h=e.slice(0,3).join();
           if(used.has(h))return false;used.add(h);return true
        })
    }
    if(!changed&&q>0)break
 }
 return B;
}
function passage(B,max,cap,strict,log){
 let hist=[];
 for(let i=0;i<=max;i++){
    let a=count(B);
    hist.push(a);
    if(!a)return ['dead',hist];
    if(contact(B))return ['contact',hist];
    if(a>cap)return ['large',hist];
    log([i,a]);if(i===max)break;
    B=expand(B);
    for(let g of B)for(let e of g)e[2]=canonId(e[2]);
    B=compress(B);
    if(strict)B=compress(exact(B))
 }
 return ['open',hist]
}

// Each bit identifies an individual starting vertex, without hashing.
function exact(B){
 const n=B.length;
 const I=B.map(g=>{let m=new Map();for(let [x] of g)if(!m.has(x))m.set(x,m.size);return m});
 let N=I.map(x=>x.size),s=N.indexOf(Math.min(...N));
 const C=B.map((g,t)=>{
   const a=new Uint32Array(2*g.length);
   for(let j=0;j<g.length;j++){
     a[2*j]=I[t].get(g[j][0]);a[2*j+1]=I[(t+1)%n].get(g[j][1]);
   }
   return a;
 });
 const keep=B.map(g=>new Uint8Array(g.length));
 for(let start=0;start<N[s];start+=512){
    let width=Math.min(512,N[s]-start),w=(width+31)>>>5;
    const X=new Uint32Array(N[s]*w);
    for(let k=0;k<width;k++)X[(start+k)*w+(k>>>5)]|=1<<(k&31);
    const f=[X];
    for(let l=0;l<n-1;l++){
      let t=(s+l)%n,a=C[t],x=f[l],y=new Uint32Array(N[(t+1)%n]*w);
      for(let j=0;j<a.length;j+=2){
          const p=a[j]*w,q=a[j+1]*w;
          for(let k=0;k<w;k++)y[q+k]|=x[p+k];
      }
      f.push(y);
    }
    let y=X;
    for(let l=n-1;l>=0;l--){
      let t=(s+l)%n,a=C[t],x=f[l],z=new Uint32Array(N[t]*w);
      for(let j=0;j<a.length;j+=2){
          const p=a[j]*w,q=a[j+1]*w;let hit=0;
          for(let k=0;k<w;k++){
             const v=x[p+k]&y[q+k];hit|=v;z[p+k]|=v
          }
          if(hit)keep[t][j>>>1]=1;
      }
      y=z;
    }
 }
 return B.map((g,t)=>g.filter((_,j)=>keep[t][j]))
}

function sixteens(){
 const w=clock(targets[7],16),results=[];
 for(let t=0;t<16;t++)for(let i=0;i<8;i++){
    check(same(w[(t+4)%16].demand[(i+2)%8],w[t].demand[i]));
    check(w[(t+4)%16].p[(i+2)%8]===w[t].p[i]);
 }
 for(let j=0;j<=1;j++){
    let G=start(w,j);
    for(let d=0;d<=8;d++){
      check(!contact(G));G=expand(G);
    }
    const all=audit(w,j,9),active=[];
    for(let t=0;t<16;t++){
       check(all[t].filter(a=>a[2]).length===1);
       if(all[t].length>1)active.push(t);
    }
    check(same(active,j?[4,5,12,13]:[5,13]));
    let choices=[],test=[];
    // Every retained tag fixes both this raw sum and the previous
    // demand. Enforce the next raw sum for all 16 steps together.
    for(let mask=1;mask<(1<<active.length);mask++){
       const selected=all.map((a,t)=>{
          const b=active.indexOf(t);
          check(a.length<=2);
          return a.find(x=>x[2]===!(b>=0&&(mask&(1<<b))));
       });
       if(!selected.every(([p,z],t)=>undo(w[t].demand[j],p,selected[(t+1)%16][0]).some(v=>same(v,z))))continue;
       const B=selected.map(([p,z])=>[[0,0,encode(z)]]);
       const [label,edges]=passage(B,48,50000,true,()=>{});
       check(label==="dead");
       choices.push({times:active.filter((t,i)=>mask&(1<<i)),edges});
    }
    check(choices.length===3);
    results.push({j,options:active.map(t=>[t,all[t]]),choices});
 }
 return results;
}

function mixedDemand(code){
 let f=code&1,F=code>>1;
 return [f?10:-1,F,1-f,7-F,f]
}

function duality(){
 let edges=0,tests=0;
 for(let i=0;i<E.length;i++){
    const [u,f,F,H]=E[i];
    for(let p=0;p<=18;p++)for(let [y,v] of T[i][p]){
       edges++;
       const [a,g,J,h,m]=E[v];
       for(let r=0;r<2;r++)if(m&(1<<r)){
          const z=[a,J,r,h,2],prev=[u,F,+(p+r>=10),H,p===9?g:2];
          check(lifts(z).includes(p)&&undo(z,p,y).some(w=>same(w,prev)));
          tests++;
       }
    }
 }
 return {edges,tests}
}
function build(deep){
 const proof=review(deep);
 proof.inverse=duality();
 proof.sixteen=sixteens();
 proof.prefix=centers.map(data=>{
   const codes=data.map(v=>v[1]);
   const b=passage(codes.map(c=>[[0,0,encode(mixedDemand(c))]]),16,35000,false,()=>{});
   check(b[0]==="large");
   const out={codes,through:b[1].length-1,sizes:b[1]};
   if(codes.length===2){
     const W=Array.from({length:6},(_,i)=>mixedDemand(codes[i%2]));
     out.k6=explorePast(W,6,40000,()=>{});
     check(same(out.k6,["excluded",8,21762]));
   }
   return out
 });
 return proof
}

// Recompute each entire layer, retaining one time rotation per tuple.
function layers(k,maxIndex,limit){
 const sizes=[];
 let A=new Set([String.fromCharCode(...Array(k).fill(0))]);
 while(A.size){
   check(sizes.length<=maxIndex);
   sizes.push(A.size);
   const B=new Set();
   for(let s of A){
     append(Array.from(s,c=>c.charCodeAt(0)),X=>B.add(String.fromCharCode(...rotMin(X))));
     check(B.size<=limit);
   }
   A=B;
 }
 return {k,sizes}
}

function verify(saved,full){
 if(full){
   const r=build(true);
   r.longer=[10,11].map(k=>layers(k,12,450000));
   check(same(saved,r),"full certificate mismatch");
   console.log("Full GSSS certificate verified.");
 }else{
   const p=traces3();
   check(E.length===saved.table&&amb===saved.amb&&same(saved.inverse,duality()));
   check(same(saved.paths,p)&&same(saved.centers,centers.map(centerProof)));
   check(same(saved.drift,fronts(p.mixed.X))&&same(saved.targets,testTiles()));
   check(same(saved.sixteen,sixteens()));
   console.log("Verified local inverses, period 3, drift, centers, strip repetitions and period 16. Use full for the remaining searches.");
 }
}
if(require.main===module){
 const mode=process.argv[2]||"verify";
 check(["verify","full"].includes(mode),"Usage: node research/gsss_reach.cjs [verify|full]");
 const saved=JSON.parse(require("fs").readFileSync(require("path").join(__dirname,"gsss_reach.json"),"utf8"));
 verify(saved,mode==="full");
}
