// Independent full-word simulation for the exact phase-zero prefix search.
'use strict';
const fs = require('node:fs');
const C=[[11,14,12,14,11],[18,5,10,5,18],[15,5,18,5,15],[13,8,4,8,13]];
C.push(...C.map(a=>a.map(x=>18-x)));
const I=[9,...C[0],9,...C[4]];
const front=[[17,13,14],[17,5,0],[17,6,11],[17,8,17]];
const ends=[[3,3],[12,3],[4,7],[13,7],[9,7],[18,7]];
const [maxN=9,minN=1,frames=24,part=0,parts=1]=process.argv.slice(2).map(Number);
if(!(minN>=1&&maxN>=minN&&frames>0&&frames%24===0&&part>=0&&part<parts))throw Error('arguments');
for(let n=minN;n<=maxN;++n){
 const out=__dirname+'/evidence-'+[n,frames,part,parts].join('-')+'.json';
 const p=new Uint8Array(2*(n+frames)+9), d=p.slice(), a=p.slice(0,n);
 let checked=0, survived=Array(frames+1).fill(0), best=[], hits=[];
 function add(w,g){
   let c=0;
   for(let j=0;j<w;j++){
     const v=p[j]+c;
     c=+(v>=10);d[j]=v-10*c;
   }
   if(c!==g)throw Error('growth schedule');
   if(c)d[w++]=1;
   for(let j=0;j<w;j++)p[j]=d[j]+d[w-j-1];
 }
 function one(){
   checked++;
   p.set(a);p[n]=p[n+6]=9;p.set(C[0],n+1);
   for(let j=0;j<n;j++)p[2*n+6-j]=a[j];
   let w=2*n+7;
   for(let t=0;t<frames;t++){
     let k=n+t;
     if(p[0]!==17||p[k-1]===9||(p[k-1]>9)!==((t%8)>=4))return;
     if(!survived[t]++)best[t]=Array.from(a);
     add(w++,1);add(w,0);
     if(p[0]!==17)return;
     add(w++,1);
     if(p[k+1]!==9)return;
     let lo=k,hi=k+2;
     while(p[lo]===9)lo--;
     while(p[hi]===9)hi++;
     if((p[lo]>9)===(p[hi]>9))return;
     add(w,0);
     if(p[0]!==17||p[k+1]!==9)return;
     for(let j=0;j<5;j++)if(p[k+2+j]!==C[(t+1)%8][j])return;
   }
   if(!survived[frames]++)best[frames]=Array.from(a);
   for(let j=0;j<n+frames;j++)if(p[j]!== (j<n?a[j]:I[(j-n)%12]))return;
   hits.push(Array.from(a));
 }
 function fill(j){
   if(j===n){one();return;}
   if(j===0){a[j]=17;fill(1);return;}
   if(j===1&&n>=3){
     for(const x of front){a.set(x);fill(3);}
     return;
   }
   if(j===n-2&&n>=5){
     for(const e of ends){a.set(e,j);one();}
     return;
   }
   for(let v=0;v<19;v++){
     if(j===3&&n>=6&&v%parts!==part)continue;
     a[j]=v;fill(j+1);
   }
 }
 if(n>=6||part===0)fill(0);
 let expected=n<3?19**(n-1):n<5?4*19**(n-3):n===5?24:24*19**(n-6)*(1+Math.floor((18-part)/parts));
 if(n<6&&part!==0)expected=0;
 if(checked!==expected)throw Error('coverage');
 const report={n,frames,part,parts,checked,survived,best,hits};
 fs.writeFileSync(out,JSON.stringify(report,null,2));
 console.log(n,checked,survived.slice(0,best.length+1),hits.length);
}
