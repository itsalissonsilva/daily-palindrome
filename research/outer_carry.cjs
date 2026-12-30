"use strict";
// Reproduce the local carry tests and finite prefix closure calculation.
// Usage: node research/outer_carry.cjs
const check = require("node:assert/strict");
const eq = check.deepEqual;
const TT = [[17,13,14],[17,5,0],[17,6,11],[17,8,17]];
const wanted = [1,0,0,1];
const past = [1,1,3,4];

function carryTable() {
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
    const outer = [[5,1,1,1,3],[0,0,0,0,3],[2,1,0,0,3],[8,1,1,1,3]]
        .map(a => ids.get(a.join()));
    check(outer.every(Number.isInteger));
    return {entries,tables,outer};
}
const {entries:E,tables:T,outer} = carryTable();

// Strip of d preceding pairs. Keep extending only while the current
// growth row is 9. Earlier times have unrestricted inputs on the right.
function local(t) {
    const d = past[t];
    const init = Array.from({length:d}, (_,j) => outer[(4+t+j-d)%4]);
    let M = [{word:[], states:init}], u=E[outer[t]][0];
    const nodes = new Map(), sizes=[];
    while (M.length) {
        const next = new Map();
        for (const {word,states} of M) {
            const key=word.join();
            if (!nodes.has(key)) nodes.set(key,[new Set(),new Set()]);
            function visit(j,p,acc) {
                if (j<d) {
                    for (const [y,z] of T[states[j]][p]) visit(j+1,y,acc.concat(z));
                    return;
                }
                if (p===9) {
                    // For A the previous D pair forces the reverse bit high
                    // whenever column 3 is 9. The note proves this case.
                    const prev=word.length ? word.at(-1) : TT[t][2];
                    check(prev!==9);
                    if (t===1) check(!word.length);
                    else check(u>=1 && u<=8);
                    nodes.get(key)[+(prev<9)].add(p);
                    return;
                }
                const q=u+p-9*+(p>9);
                if (q!==9) nodes.get(key)[+(q>9)].add(p);
                else {
                    const w=word.concat(p);
                    next.set(w.join()+"|"+acc.join(), {word:w,states:acc});
                }
            }
            for(let p=0;p<=18;p++) visit(0,p,[]);
        }
        sizes.push(next.size);
        check(sizes.length<=9);
        M=[...next.values()];
        u=9-u;
    }
    // Propagate possible answers up the tree. When both branches give
    // the same answer no more input is needed.
    function answers(w) {
        const node=nodes.get(w.join());
        if(!node) return [0,0];
        const [low,high]=node;
        let mask=0, depth=0;
        for(let p=0;p<=18;p++) {
            const [bits,k]=answers(w.concat(p));
            check(!(bits && (low.has(p)||high.has(p))));
            mask |= bits | +low.has(p) | (2*+high.has(p));
            depth=Math.max(depth,k);
        }
        return [mask, mask===3 ? depth+1 : 0];
    }
    const [mask,look]=answers([]);
    eq(mask,3);
    return {sizes,look,tree:[...nodes].map(([w,sets])=>
        [w,...sets.map(s=>[...s].sort((a,b)=>a-b))])};
}

// A partial scan on a prefix with free outer bits on the inner side.
function next(p,g){
 let f=0,lo=[],hi=[],b=0
 for(let i=0;i<p.length;i++){let q=p[i]+f;lo[i]=q%10;f=+(q>=10)}
 for(let i=p.length;i-->0;){let q=p[i]+b;hi[i]=q%10;b=+(q>=10)}
 return lo.map((x,i)=>x+(g?i?hi[i-1]:1:hi[i]))
}

function jump(p,r,h){
 let q=[],f=0,a=[],b=r;
 for(let j=p.length-1;j>=0;j--){a[j]=(p[j]+b)%10;b=+(p[j]+b>=10)}
 for(let j=0;j<p.length;j++){q[j]=(p[j]+f)%10+(j?a[j-1]:1);f=+(p[j]+f>=10)}
 f=0;let y=[];b=h
 for(let j=q.length-1;j>=0;j--){a[j]=(q[j]+b)%10;b=+(q[j]+b>=10)}
 for(let j=0;j<q.length;j++){y[j]=(q[j]+f)%10+a[j];f=+(q[j]+f>=10)}
 return y
}

function afterLoss(t) {
    const p=TT[t];
    const starts=new Map();
    for(let r=0;r<2;r++) {
        const x=jump(p,r,1-wanted[t]);
        starts.set(x.join(),x);
        eq(jump(p,r,wanted[t]),TT[(t+1)%4]);
    }
    eq(starts.size,1);
    let M=starts;
    const counts=[];
    while(M.size) {
        counts.push(M.size);
        check(counts.length<=10);
        const N=new Map();
        for(let a of M.values()) for(let r=0;r<2;r++) for(let h=0;h<2;h++) {
            const y=jump(a,r,h);
            if(y[0]===17) N.set(y.join(),y);
        }
        M=N;
    }
    return {miss:[...starts.values()][0],counts};
}

// Exact comparisons of the fourth and fifth columns over a four-pair return.
function returns() {
    const extensions=[];
    function append(row) {
        const out=[];
        function go(i,x,z,p) {
            for (const [y,state] of T[row[i]][x]) {
                const w=p.concat(x), q=z.concat(state);
                if(i<3) go(i+1,y,q,w);
                else if(y===w[0]) out.push({w,q});
            }
        }
        for(let a=0;a<=18;a++)go(0,a,[],[]);
        return out;
    }
    for(const {w,q} of append(outer)) extensions.push([w,append(q).map(a=>a.w)]);
    return extensions;
}

function forced(p,g) {
    // A reset makes every reverse bit to its left independent of the rest.
    while (p.at(-1)===9) p.pop();
    check(p.length>0);
    return next(p,g).slice(0,p.length-1 + +g);
}
function sharpExamples() {
    const data=[
      [[12,8,2],[3,9,0,0]],
      [[18,0,0],[8,2]],
      [[13,15,13,18,15,2,7,3,0],[13,15,13,18,13,1,2,0,3,2]],
      [[17,12,14,0,0,2,0,9,6,0,0],[17,12,14,0,0,4,1,8,0,1]]
    ];
    return data.map((choices,t)=>{
        const d=past[t], start=(4+t-d)%4, width=[5,4,9,9][t];
        const rows=choices.map(w=>{
            const a=TT[start].concat(w);
            let p=a.slice();
            for(let j=0;j<d;j++) {
                eq(p.slice(0,3),TT[(start+j)%4]);
                p=forced(forced(p,true),false);
            }
            eq(p.slice(0,3),TT[t]);
            check(p.length>=width);
            // Test integer addition on a representative at each width parity.
            let bit;
            for (let pad of [20,21]) {
                const row=a.concat(Array(pad).fill(0),a.slice().reverse());
                let n=BigInt(row.map((x,i)=>(x+ +(2*i<row.length-1))>>1).join(""));
                const raw=()=>[...String(n)].map((x,i)=>Number(x)+Number(String(n)[String(n).length-1-i]));
                const step=()=>{n+=BigInt([...String(n)].reverse().join(""))};
                eq(raw(),row);
                for(let j=0;j<d;j++){step();step()}
                eq(raw().slice(0,p.length),p);
                step();
                const x=raw().slice(3).find(v=>v!==9);
                check(x!==undefined);
                if(bit!==undefined) eq(bit,+(x>9));
                bit=+(x>9);
                step();
                eq(raw().slice(0,3),bit===wanted[t]?TT[(t+1)%4]:afterLoss(t).miss);
            }
            return {initial:a,now:p,bit};
        });
        eq(rows[0].now.slice(0,width-1),rows[1].now.slice(0,width-1));
        check(rows[0].bit!==rows[1].bit);
        return rows;
    });
}

function otherExit() {
    const c=[11,14,12,14,11];
    const x=require("./agent_results/2026-12-15_2207_settle-196/evidence/base10_gsgsgsgs_cycles.json").extracted[2];
    const a=x.A0.concat(x.bulk_all_8_steps[0]).slice(0,-1);
    for(let j=21;j>=1;j--) {
        if(j<21)a.push(9);
        a.push(...(j%2?c.map(v=>18-v):c));
    }
    const full=a.concat(9,c,9,a.slice().reverse());
    eq(full.length,373);
    const p0=full.slice(0,215);
    let p=p0.slice();
    for(let k=0;k<188;k++) {
        eq(p.slice(0,3),TT[k%4]);
        p=forced(forced(p,true),false);
    }
    eq(p.slice(0,3),[17,13,13]);
    return {length:p0.length,firstWrongPair:188,triple:p.slice(0,3),prefix:p0};
}

// A prefix invariant would contain a family of prefixes closed under
// every physical completion. It has a recurrent subset even if we
// allow just two completions at each step.
function trim(B) {
    let change=true;
    while(change) {
        change=false;
        for(let t=0;t<4;t++) {
            const ins=new Set(B[(t+3)%4].map(e=>e[1]));
            const outs=new Set(B[(t+1)%4].map(e=>e[0]));
            const g=B[t].filter(([x,y])=>ins.has(x)&&outs.has(y));
            if(g.length!==B[t].length) {change=true;B[t]=g}
        }
    }
    return B;
}
function extend(B) {
    const ids=B.map(()=>new Map());
    function id(t,x,p){
        const k=x*19+p, m=ids[t%4];
        if(!m.has(k))m.set(k,m.size);
        return m.get(k);
    }
    return trim(B.map((g,t)=>g.flatMap(([x,y,i,...xs])=>
        T[i].flatMap((opt,p)=>opt.map(([q,j])=>
            [id(t,x,p),id(t+1,y,q),j,...xs,p])))));
}
function closure() {
    let B=outer.map(i=>[[0,0,i]]);
    for(let i=3;i<9;i++) B=extend(B);
    let F=B.map((g,t)=>{
        const m=new Map();
        for(const edge of g) {
            const w=edge.slice(3);
            if(m.has(w.join()))continue;
            m.set(w.join(),[0,18].map(v=>{
                const a=TT[t].concat(w,[v,v,v]);
                const b=forced(forced(a,true),false);
                check(b.length>=9);
                return b.slice(0,3).join()===TT[(t+1)%4].join()?b.slice(3,9).join():"exit";
            }));
        }
        return m;
    });
    const sizes=[];
    while(true){
        sizes.push(F.map(m=>m.size));
        const keep=F.map((m,t)=>[...m].filter(([k,a])=>a.every(v=>F[(t+1)%4].has(v))));
        if(keep.every((arr,t)=>arr.length===F[t].size))break;
        F=keep.map(arr=>new Map(arr));
    }
    eq(sizes.at(-1),[0,0,0,0]);
    return sizes;
}
function verify() {
    const rules=TT.map((_,t)=>local(t));
    const loss=TT.map((_,t)=>afterLoss(t));
    eq(rules.map(r=>r.look),[2,1,6,6]);
    eq(loss.map(r=>r.counts.length),[5,7,5,6]);
    const period4=returns();
    eq(period4.filter(r=>r[1].length).map(r=>r[0]),[[5,2,4,13],[14,1,2,8]]);
    return {rules,loss,period4,examples:sharpExamples(),otherExit:otherExit(),closure:closure()};
}

function replay() {
    const old=require("./frame15_n26.json").n26_replays;
    const triples=[];
    for(const row of old){
        let n=BigInt(row.seed);
        for(let i=0;i<row.first_wrong_triple-2;i++) n+=BigInt([...String(n)].reverse().join(""));
        const digits=[...String(n)].map(Number);
        const p=digits.map((v,j)=>v+digits[digits.length-1-j]);
        eq(p.slice(0,3),TT[0]);
        check(p[3]<=3);
        eq(forced(forced(p.slice(0,4),true),false).slice(0,3),row.observed);
        triples.push([row.suffix,row.first_wrong_triple,p.slice(0,5)]);
    }
    return triples;
}
// Given the successful history in the note, return the required bit,
// the actual bit and the number of sums read, counting from the units end.
function predictor(rules) {
    const trees=rules.map(({tree})=>{
        const labels=new Map(tree.map(([s,a,b])=>[s,[a,b]]));
        function build(word) {
            const opts=labels.get(word.join());
            if(!opts)return null;
            const arcs=[];
            let mask=0;
            for(let p=0;p<=18;p++){
                let child=build(word.concat(p));
                for(let k=0;k<2;k++)if(opts[k].includes(p)){
                    check(!child);
                    child={mask:1<<k};
                }
                if(child){arcs[p]=child;mask|=child.mask}
            }
            return {mask,arcs};
        }
        return build([]);
    });
    return p=>{
        const t=TT.findIndex(x=>x.join()===p.slice(0,3).join());
        check(t>=0,"Expected one of the four GS triples");
        let node=trees[t], used=3;
        while(node.mask===3){
            check(used<p.length,"Need another mirror sum");
            node=node.arcs[p[used++]];
            check(node,"Prefix inconsistent with assumed history");
        }
        check(node.mask===1||node.mask===2);
        const bit=node.mask-1;
        return {phase:"DABC"[t],used,bit,required:wanted[t],passes:bit===wanted[t]};
    };
}
const predict=predictor(require("./outer_carry.json").rules);
module.exports={predict,carryTable};

function checkSeed(seed,last) {
    let n=BigInt(seed),tested=0;
    for(let k=0;k<last;k+=2){
        const row=[...String(n)].map(Number);
        const p=row.map((x,i)=>x+row[row.length-1-i]);
        const t=TT.findIndex(a=>a.join()===p.slice(0,3).join());
        check(t>=0);
        n+=BigInt([...String(n)].reverse().join(""));
        if(k/2>=past[t]){
            const q=[...String(n)].map(Number);
            const reset=q.map((x,i)=>x+q[q.length-1-i]).slice(3).find(x=>x!==9);
            check(reset!==undefined);
            const r=predict(p.slice(0,9));
            eq(r.bit,+(reset>9));
            eq(r.passes,k+2<last);
            tested++;
        }
        n+=BigInt([...String(n)].reverse().join(""));
    }
    return tested;
}

function testPredictor(cert){
    for(const pair of cert.examples)for(const x of pair)eq(predict(x.now).bit,x.bit);
    const rows=require("./frame15_n26.json").n26_replays;
    let tests=0;
    for(const row of rows)tests+=checkSeed(row.seed,row.first_wrong_triple);
    const a=cert.otherExit.prefix, p=a.concat(a.slice().reverse());
    tests+=checkSeed(p.map((x,i)=>(x+ +(2*i<p.length))>>1).join(""),376);
    return tests;
}

if(require.main===module){
    const result=verify();
    eq(result,require("./outer_carry.json"));
    console.log("Verified all four carry tests, sharp examples, forced exits and prefix closure.");
    console.log("Earlier candidates",replay());
    console.log("Decimal prediction checks",testPredictor(result));
}
