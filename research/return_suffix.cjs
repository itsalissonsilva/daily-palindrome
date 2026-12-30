// Read immutable lookup tables and construct exact local frame transitions.
// No process management or writes to the generating run.
'use strict';
const fs=require('node:fs'), path=require('node:path'), crypto=require('node:crypto');
const base=path.join(__dirname,'agent_results/mixed-seam-prefix/2026-12-17_0651_agent/checkpoints');
const meta=JSON.parse(fs.readFileSync(path.join(base,'tables_manifest.json')));
const req=[[0,6,1],[0,0,0],[0,6,1],[0,1,0],[1,3,0],[1,9,1],[1,3,0],[1,8,1]];
const mid=[0,1,1,0,1,0,0,1];
const tile=[9,11,14,12,14,11,9,7,4,6,4,7];
const encode=a=>a.reduce((k,x)=>19*k+x,0);
function decode(k,m) {
  const a=Array(m);
  for(let i=m-1;i>=0;i--){a[i]=k%19;k=Math.floor(k/19);}
  return a;
}
const id=(u,f,r)=>4*(u+1)+2*f+r;
const step=Array.from({length:48},(_,k)=>{
  const u=Math.floor(k/4)-1, f=(k>>1)&1, r=k&1;
  return Array.from({length:19},(_,y)=>{
    const out=[],l=(y&1)^r;
    for(let q=0;q<=18;q++) {
      if(Math.floor((q+l)/10)!==f || (q+l)%10+(q+r)%10!==y)continue;
      const v=q-(u===-1||u===10 ? 9-u : u);
      if(v>=-1&&v<=10)out.push(id(v,l,Math.floor((q+r)/10)));
    }
    return out;
  });
});
function accepts(k,n,s){
  while(n>0){
    const y=k%19;
    k=Math.floor(k/19); n--;
    const a=step[s][y];
    if(!a.length)return false;
    if(a.length===2&&accepts(k,n,a[1]))return true;
    s=a[0];
  }
  return true;
}
function domain(p){
  const buf=fs.readFileSync(path.join(base,'rightdp10_p'+p+'.bin'));
  if(crypto.createHash('sha256').update(buf).digest('hex')!==meta.rightdp10.sha256[p])throw Error('table hash');
  const [,u,f]=req[(p+7)%8],s=id(u,f,1-f);
  const out=[];
  for(let j=0;j<buf.length;j+=8){
    const k=buf.readUInt32LE(j)+4294967296*buf.readUInt32LE(j+4);
    if(accepts(k,10,s))out.push(k);
  }
  return out;
}
// Exact two decimal scans on a suffix. Entries preceding it are free.
// Both scans of a stay give raw sums. Growth gives the displaced joins.
function transform(x,n,l,r,growth,out,offset) {
  for(let j=0;j<n;j++){
    if(j>=offset)out[j-offset]=(x[j]+l)%10;
    l=+(x[j]+l>=10);
  }
  for(let j=n-1;j>=0;j--){
    const i=j+growth-offset;
    if(i<n-offset)out[i]+=(x[j]+r)%10;
    r=+(x[j]+r>=10);
  }
  return l;
}

const q=new Int32Array(11), b=new Int32Array(11), z=new Int32Array(10), y=new Int32Array(10);
function successors(k,p,allowed) {
  const [h,t,bit]=req[p], x=decode(k,10), dest=new Set();
  if(x[9]===9 || +(x[9]>9)!==h)return dest;
  for(let l=0;l<=1;l++){
    transform(x,10,l,0,1,q,0);
    q[10]=x[9]+(h?-10:10);
    const d=q[0];
    for(let a=0;a<10;a++){
      q[0]=d+a;
      for(let L=0;L<=1;L++){
        transform(q,11,L,h,0,b,0);
        // Drop the first displaced join. Its outgoing stay bit is free.
        for(let m=0;m<=(b[0]===9?1:0);m++){
          const g=transform(b,11,m,mid[p],1,z,1);
          if(b[10]+g-10*+(b[10]+mid[p]>=10)!==t)continue;
          for(let M=0;M<=1;M++){
            if(transform(z,10,M,1-bit,0,y,0)!==bit)continue;
            const v=encode(y);
            if(allowed.has(v))dest.add(v);
          }
        }
      }
    }
  }
  return dest;
}
function main(){
  const ds=[],counts=[],graph=[];
  for(let p=0;p<8;p++){
    ds.push(new Set(domain(p)));
    console.log('phase',p,ds[p].size);
    counts.push(ds[p].size);
  }
  const last=encode(tile.slice(-10));
  if(!ds[0].has(last))throw Error('lost wave');
  let next=new Set([last]);
  const widths=[1], layers=[[last]];
  for(let r=23;r>=0;r--){
    const p=r%8;
    if(!graph[p]){
      graph[p]=new Map();
      for(const k of ds[p]){
        const out=successors(k,p,ds[(p+1)%8]);
        if(out.size)graph[p].set(k,out);
      }
    }
    const prev=new Set();
    for(const [k,vs] of graph[p]){
      for(const v of vs)if(next.has(v)){prev.add(k);break;}
    }
    next=prev;
    widths.unshift(prev.size);
    layers.unshift([...prev]);
    console.log('frame',r,'survivors',prev.size);
  }
  if(!next.has(last))throw Error('lost full wave');
  if(process.argv[2])fs.writeFileSync(process.argv[2],JSON.stringify({counts,widths,layers}));
}
if(require.main===module)main();
module.exports={successors,domain,encode,accepts,decode,step,id,req,mid,transform,tile,base,meta};
