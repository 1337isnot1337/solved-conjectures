'use strict';
const assert=require('node:assert/strict');
function cut(n,G){
 const full=(1<<n)-1;
 for(let s=1;s<full;s++){
  let a=0,i=0,o=0,e=0;
  for(const g of G){
   const tail=Boolean(s&(1<<g.u)), crossing=Boolean(g.h&(full^s));
   if(tail&&crossing)a++;
   if(g.p===undefined)continue;
   const head=Boolean(s&(1<<g.p));
   if(tail&&!head)o++;
   if(!tail&&head)i++;
   if(tail&&head&&crossing)e++;
  }
  if(2*a<i+o+2*e)return false;
 }
 return true;
}
function brute(n,G){
 const bal=Array(n).fill(0), remain=[];
 for(const {u,h,p} of G){
  if(p!==undefined){bal[u]--;bal[p]++;continue;}
  remain.push({u,heads:Array.from({length:n},(_,v)=>v).filter(v=>(h>>v)&1)});
 }
 function go(i){
  if(i===remain.length)return bal.every(x=>x===0);
  const {u,heads}=remain[i];
  for(let x=0;x<heads.length;x++)for(let y=x;y<heads.length;y++){
   const v=heads[x],w=heads[y];bal[u]-=2;bal[v]++;bal[w]++;
   const yes=go(i+1);bal[u]+=2;bal[v]--;bal[w]--;
   if(yes)return true;
  }
  return false;
 }
 return go(0);
}
let seed=138648;
function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;}
let pass=0, dedicated=0;
for(let k=0;k<6000;k++){
 const n=2+rand(3),C=1+rand(n-1),m=1+rand(4),G=[];
 for(let v=C;v<n;v++){
  const p=rand(v);G.push({u:v,p,h:(1<<v)|(1<<p)|(k%2===0?0:rand(1<<n))});
 }
 for(let j=0;j<m;j++){
  const u=rand(n);G.push({u,h:(1<<u)|rand(1<<n)});
 }
 const good=cut(n,G);assert.equal(good,brute(n,G),JSON.stringify(G));pass+=Number(good);
 if(k%2===0)dedicated++;
}
assert(pass>0&&pass<6000);
const path=[{u:0,h:3},{u:1,p:0,h:3},{u:1,h:6},{u:2,p:1,h:6}];
assert(cut(3,path)&&brute(3,path));
for(let t=1;t<=5;t++){
 for(let l=2*t;l<=2*t+1;l++){
  const G=[];
  for(let j=0;j<t;j++)G.push({u:0,h:(1<<(l+1))-1});
  for(let v=1;v<=l;v++)for(let j=0;j<t;j++)
   G.push({u:v,h:1|(1<<v),...(j===0?{p:0}:{})});
  assert.equal(cut(l+1,G),l===2*t);
 }
}
console.log('Inward branching: 6000 cuts vs concrete move enumeration ('+pass+' feasible, '+dedicated+' dedicated-gate inputs); path and sharp-width examples checked.');
const outward=[{u:0,p:1,h:3},{u:0,p:2,h:5},{u:1,h:7},{u:2,h:7}];
assert(cut(3,outward)&&brute(3,outward));
for(let s=1;s<7;s++)assert(outward.some(({u,h})=>(s&(1<<u))&&(h&(7^s))));

function components(n,edges){
 const p=Array.from({length:n},(_,i)=>i);
 function root(v){while(p[v]!==v)v=p[v];return v;}
 for(const [a,b] of edges)p[root(a)]=root(b);
 return new Set(p.map((_,i)=>root(i))).size;
}
function minTree(n,moves){
 let best=Infinity;
 function choose(j,edges,cost){
  if(cost>=best)return;
  if(edges.length===n-1){if(components(n,edges)===1)best=cost;return;}
  if(j===moves.length||edges.length+moves.length-j<n-1)return;
  choose(j+1,edges,cost);
  for(const [a,b,w] of moves[j])choose(j+1,[...edges,[a,b]],cost+w);
 }
 choose(0,[],0);
 return best;
}
let strong=0;
for(let i=0;i<1500;i++){
 const n=3+rand(3),c=1+rand(2),m=3+rand(6),G=[];
 for(let k=0;k<m;k++){
  const u=rand(n),v=rand(n);G.push({u,h:(1<<u)|(1<<v)|(k%2?0:rand(1<<n))});
 }
 let positive=true;
 for(let s=1;s<(1<<n)-1;s++)if(!G.some(({u,h})=>(s&(1<<u))&&(h&(((1<<n)-1)^s))))positive=false;
 if(!positive)continue;
 const label=v=>Math.max(0,v-c+1),mv=G.map(({u,h})=>{
  const heads=Array.from({length:n},(_,x)=>x).filter(v=>v!==u&&(h&(1<<v)));
  return heads.filter(v=>label(v)!==label(u)).map(v=>[label(u),label(v),Number(heads.length!==1)]);
 });
 const d=components(n-c+1,mv.flat().filter(x=>x[2]===0));
 assert.equal(minTree(n-c+1,mv),d-1);
 strong++;
}
assert(strong>0);
console.log('Dedicated component formula matched exhaustive minimum-forest search on '+strong+' positive-reserve profiles.');
