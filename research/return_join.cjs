// Meet in the middle on the inverse of the last growth/stay pair.
// node --single-threaded research/return_join.cjs <lattice.json> [length ...]
'use strict';
const fs=require('node:fs'), path=require('node:path'), crypto=require('node:crypto');
const {decode,step,id,req,mid,transform,tile,base,meta}=require('./return_suffix.cjs');
const source=id(8,0,1), target=id(8,1,0);
const inverse=step.map(()=>Array.from({length:19},()=>[]));
step.forEach((row,i)=>row.forEach((vs,y)=>vs.forEach(j=>inverse[j][y].push(i))));

function dfa(edges,start){
  const ids=new Map(), sets=[], trans=[];
  function make(a){
    const v=[...new Set(a)].sort((x,y)=>x-y), key=v.join(',');
    if(!ids.has(key)){ids.set(key,sets.length);sets.push(v);trans.push(new Int32Array(19).fill(-1));}
    return ids.get(key);
  }
  make([]);make([start]);
  function go(s,y){
    if(!s)return 0;
    if(trans[s][y]===-1)trans[s][y]=make(sets[s].flatMap(v=>edges[v][y]));
    return trans[s][y];
  }
  return {sets,go};
}

// Forget the first join of each growth. The two forward stay bits are
// arbitrary. This makes a superset of every possible physical continuation.
function canExtend(x, r, D){
  const n=x.length;
  if(n<=10||r>=24)return true;
  const p=r%8,[h,g,bit]=req[p], v=x[n-1];
  if(v===9||+(v>9)!==h)return false;
  const q=new Int32Array(n),b=new Int32Array(n);
  const z=new Int32Array(n-1),y=new Int32Array(n-1);
  for(let l=0;l<=(x[0]===9?1:0);l++){
    transform(x,n,l,0,1,q,1);
    q[n-1]=v+(h?-10:10);
    for(let L=0;L<=1;L++){
      transform(q,n,L,h,0,b,0);
      for(let m=0;m<=(b[0]===9?1:0);m++){
        const f=transform(b,n,m,mid[p],1,z,1);
        if(b[n-1]+f-10*+(b[n-1]+mid[p]>=10)!==g)continue;
        for(let M=0;M<=1;M++){
          if(transform(z,n-1,M,1-bit,0,y,0)!==bit)continue;
          let code=0;
          for(let i=n-11;i<n-1;i++)code=code*19+y[i];
          if(D[r+1].has(code)&&canExtend(y,r+1,D))return true;
        }
      }
    }
  }
  return false;
}

function distribution(layers, widths, batches=[]){
  const buf=fs.readFileSync(path.join(base,'leftcore11.bin'));
  if(crypto.createHash('sha256').update(buf).digest('hex')!==meta.leftcore11.sha256)throw Error('hash');
  const L=dfa(inverse,source), R=dfa(step,target);
  const left=[], lc=new Map(),rc=new Map();
  for(let i=0;i<buf.length;i+=8){
    const k=buf.readUInt32LE(i)+4294967296*buf.readUInt32LE(i+4);
    let s=1;
    for(let j=9;j>=0&&s;j--)s=L.go(s,Math.floor(k/(19**j))%19);
    if(!s)continue;
    if(!left[s])left[s]=[];
    left[s].push(k);
    lc.set(s,(lc.get(s)||0n)+1n);
  }
  function right(k,len){
    let s=1;
    for(let i=0;i<len&&s;i++){s=R.go(s,k%19);k=Math.floor(k/19);}
    return s;
  }
  for(const code of layers[0]){
    const s=right(code,10);
    if(s)rc.set(s,(rc.get(s)||0n)+1n);
  }
  const compat=[];
  function match(s){
    if(!compat[s])compat[s]=[...lc.keys()].filter(t=>L.sets[t].some(x=>R.sets[s].includes(x)));
    return compat[s];
  }
  let cur=rc;
  const summary={left:meta.leftcore11.size,viableLeft:left.reduce((s,a)=>s+a.length,0),
                 leftClasses:lc.size,right:layers[0].length,rightClasses:rc.size,counts:{}};
  for(let n=21;n<=33;n++){
    let total=0n;
    for(const [s,c] of cur)for(const t of match(s))total+=c*lc.get(t);
    summary.counts[n]=total.toString();
    const next=new Map();
    for(const [s,c] of cur)for(let y=0;y<19;y++){
      const r=R.go(s,y);
      if(r)next.set(r,(next.get(r)||0n)+c);
    }
    cur=next;
  }
  console.log(JSON.stringify(summary));
  const memo = Array.from({length:13},()=>new Map());
  function paths(s,depth){
    if(!s)return 0n;
    if(memo[depth].has(s))return memo[depth].get(s);
    let count=0n;
    if(depth===0)for(const t of match(s))count+=lc.get(t);
    else for(let y=0;y<19;y++)count+=paths(R.go(s,y),depth-1);
    memo[depth].set(s,count);
    return count;
  }
  const rightOrder = [...layers[0]].sort((a,b)=>a-b);
  const D=layers.map(x=>new Set(x));
  function batch(n, begin, size){
    if(n<21||n>33||!Number.isInteger(n))throw Error('length');
    const m=n-21, total=BigInt(summary.counts[n]);
    const byRight=rightOrder.map(k=>paths(right(k,10),m));
    if(byRight.reduce((v,x)=>v+x,0n)!==total)throw Error('direction counts disagree');
    if(begin<0n||begin+size>total||size<=0n)throw Error('range');
    const a=new Int32Array(n),alive=Array(25).fill(0);
    const check=replayer(n,D,alive);
    let skip=begin, remain=size, pruned=0n, first=null, last=null;
    function emit(s,h){
      if(!remain)return;
      const mass=paths(s,h);
      if(skip>=mass){skip-=mass;return;}
      if(h<m && !canExtend(a.subarray(11+h),0,D)){
        const discarded=mass-skip<remain?mass-skip:remain;
        skip=0n;remain-=discarded;pruned+=discarded;
        return;
      }
      if(h){
        for(let y=0;y<19&&remain;y++){
          a[10+h]=y;
          emit(R.go(s,y),h-1);
        }
      }else{
        for(const t of match(s)){
          if(skip>=lc.get(t)){skip-=lc.get(t);continue;}
          for(let j=Number(skip);j<left[t].length&&remain;j++){
            a.set(decode(left[t][j],11));
            if(first===null)first=Array.from(a);
            check(a);
            if(!--remain)last=Array.from(a);
          }
          skip=0n;
          if(!remain)return;
        }
      }
    }
    for(let i=0;i<rightOrder.length&&remain;i++){
      if(skip>=byRight[i]){skip-=byRight[i];continue;}
      a.set(decode(rightOrder[i],10),n-10);
      emit(right(rightOrder[i],10),m);
    }
    if(remain||BigInt(alive[0])+pruned!==size)throw Error('incomplete batch');
    console.log(JSON.stringify({n,begin:String(begin),end:String(begin+size),pruned:String(pruned),alive,first,last}));
  }
  for(const [n,offset,size] of batches){
    const total=BigInt(summary.counts[n]);
    const length=BigInt(size);
    let start;
    if(offset==='wave'){
      // Locate the block whose entire tail after column 10 follows the tile.
      const tail=Array.from({length:n-11},(_,j)=>tile[(j+48-(n-11))%12]);
      const k=tail.slice(-10).reduce((v,x)=>v*19+x,0);
      if(!rightOrder.includes(k))throw Error('wave suffix missing');
      start=0n;
      for(const w of rightOrder){
        if(w===k)break;
        start+=paths(right(w,10),n-21);
      }
      let s=right(k,10);
      for(let h=n-21;h>0;h--){
        for(let a=0;a<tail[h-1];a++)start+=paths(R.go(s,a),h-1);
        s=R.go(s,tail[h-1]);
      }
      console.log(JSON.stringify({n,waveStart:String(start),waveCount:String(paths(s,0))}));
      if(length>paths(s,0))throw Error('wave range too large');
    }else start=offset==='middle'?(total-length)/2n:offset==='last'?total-length:BigInt(offset);
    batch(n,start,length);
  }
  for(const n of widths){
    if(n<11||n>21)throw Error("explicit join supports lengths 11 through 21");
    const a=new Int32Array(n);
    const overlap=21-n, mod=19**overlap, buckets=new Map();
    for(const v of layers[0]){
      const s=right(v,10-overlap);
      const key=Math.floor(v/19**(10-overlap));
      for(const t of match(s)){
        const k=t*mod+key;
        if(!buckets.has(k))buckets.set(k,[]);
        buckets.get(k).push(decode(v,10));
      }
    }
    const times=Date.now(), alive=Array(25).fill(0);
    const check=replayer(n,D,alive);
    for(const t of lc.keys())for(const u of left[t]){
      const choices=buckets.get(t*mod+u%mod);
      if(!choices)continue;
      a.set(decode(u,11));
      for(const suffix of choices){
        a.set(suffix,n-10);
        check(a);
      }
    }
    console.log(JSON.stringify({n,alive,seconds:(Date.now()-times)/1000}));
  }
}
function replayer(n,D,alive){
    const q=new Int32Array(n+25), b=new Int32Array(n+25), z=new Int32Array(n+25);
    const work=new Int32Array(n+25);
    return function check(a){
        work.set(a);
        alive[0]++;
        for(let r=0;r<24;r++){
          const i=n+r, p=r%8, [h,g,bit]=req[p], last=work[i-1];
          if(work[0]!==17||last===9||+(last>9)!==h)break;
          transform(work,i,0,0,1,q,0);
          q[0]=8;q[i]=last+(h?-10:10);
          transform(q,i+1,0,h,0,b,0);
          if(b[0]!==17)break;
          const f=transform(b,i+1,0,mid[p],1,z,0);
          if(b[i]+f-10*+(b[i]+mid[p]>=10)!==g)break;
          z[0]=8;
          if(transform(z,i+1,0,1-bit,0,work,0)!==bit||work[0]!==17)break;
          let k=0;
          for(let j=i-9;j<=i;j++)k=k*19+work[j];
          if(!D[r+1].has(k))break;
          alive[r+1]++;
          if(r===23&&work.subarray(0,n).every((v,j)=>v===a[j])&&
              work.subarray(n,n+24).every((v,j)=>v===tile[j%12]))
            console.log(JSON.stringify({prefix:Array.from(a.subarray(0,n)),frames:24,b:1}));
        }
    };
}
if(require.main===module){
  const widths=[],batches=[];
  for(const arg of process.argv.slice(3)){
    if(!arg.includes(':'))widths.push(Number(arg));
    else{
      const [n,b,s]=arg.split(':');
      batches.push([Number(n),b,s]);
    }
  }
  distribution(JSON.parse(fs.readFileSync(process.argv[2])).layers,widths,batches);
}
module.exports={dfa,replayer,distribution,canExtend};
