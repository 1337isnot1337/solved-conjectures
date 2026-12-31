// Exact 5h circuit+leaf cut classification; no graph orders.
"use strict";
const assert=(x,m)=>{if(!x)throw Error(m)};
const pc=x=>{let r=0;for(;x;x>>=1)r+=x&1;return r};
const pairs=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)pairs.push([i,j]);
const edges=new Set(["0,2","0,3","1,2","1,3","0,4","1,4","2,4","3,4"]);
const cuts=[];
for(let a=1;a<32;a++)for(let b=a+1;b<32;b++)if(!(a&b)&&pc(a&15)!==1&&pc(b&15)!==1){
 let sep=pairs.map(([i,j])=>Number(Boolean((a&(1<<i))&&(b&(1<<j))||(a&(1<<j))&&(b&(1<<i)))));
 cuts.push({a,b,sep});
}
cuts.push({a:0,b:0,sep:pairs.map(()=>0)});
assert(cuts.length===21,"cuts");
function orth(x,y){if(!x.a||!y.a)return true;let s=(x.a|x.b)&(y.a|y.b),d=s&(x.a^y.a);return pc(d)!==1&&pc(s&~d)!==1}
function inspect(n){let count=0,ok=[];function rec(I,start){if(I.length===n){let cs=pairs.map((_,j)=>I.reduce((s,i)=>s+cuts[i].sep[j],0));if(!cs.every((c,j)=>edges.has(pairs[j].join(","))?c>=(n===2?1:2):n===2?c!==1:c!==1&&c!==2))return;count++;if(I.every((i,k)=>I.slice(k+1).every(j=>orth(cuts[i],cuts[j]))))ok.push(I.map(i=>cuts[i]));return;}for(let i=start;i<cuts.length;i++)rec(I.concat(i),i)}rec([],0);return {count,ok}}
let two=inspect(2),four=inspect(4);
assert(two.count===10&&two.ok.length===7,"three-root count");
assert(four.count===75&&four.ok.length===15,"four-root count");
function cls(c){let s=[c.a,c.b];if(s.includes(3)&&s.includes(12))return {kind:"pure"};
 if(s.includes(16)){let other=s.find(x=>x!==16);return {kind:"leaf",other}}
 if(s.includes(19)&&s.includes(12))return {kind:"mixed",arm:3};
 if(s.includes(28)&&s.includes(3))return {kind:"mixed",arm:12};
 throw Error("unclassified survivor "+s);
}
for(let row of two.ok){let p=row.map(cls),m=p.find(c=>c.kind==="mixed"),q=p.find(c=>c.kind==="leaf");assert(q,"three-root leaf cut");if(m)assert((q.other&m.arm)===m.arm&&pc(q.other)>=3,"mixed three-root witness");else assert(p.some(c=>c.kind==="pure")&&q.other===15,"decoupled three-root")}
for(let row of four.ok){let p=row.map(cls),mix=p.filter(c=>c.kind==="mixed"),leaf=p.filter(c=>c.kind==="leaf"),pure=p.filter(c=>c.kind==="pure");assert(leaf.length===2,"two leaf cuts");if(!mix.length){assert(pure.length===2&&leaf.every(c=>c.other===15),"decoupled four-root");}else if(mix.length===1){assert(pure.length===1&&leaf.every(c=>c.other===15),"one-mixed witness");}else{assert(mix.length===2&&mix[0].arm===mix[1].arm&&leaf.every(c=>(c.other&mix[0].arm)===mix[0].arm),"repeated mixed witness")}}
const fmt=r=>r.ok.map(row=>row.map(c=>[c.a,c.b]));
const result={cuts:cuts.length,threeRootCoverage:two.count,threeRootCompatible:fmt(two),fourRootCoverage:four.count,fourRootCompatible:fmt(four)};

console.log(JSON.stringify(result,null,2));
