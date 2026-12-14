'use strict';
const A=require('node:assert/strict');
function testCuts(n,ret,gs) {
 const l=ret.length, C=(1<<n)-1, U=(1<<l)-1;
 for(let s=0;s<=C;s++) {
  for(let j=0;j<=U;j++) {
   const g=ret.filter(x=>!(x&((C^s)|((U^j)<<n)))).length;
   const h=gs.filter(({o,e})=>((s>>o)&1)&&
     (e&((C^s)|((U^j)<<n)))).length;
   let k=0;for(let z=j;z;z&=z-1) k++;
   if(g>2*h+k)return false;
  }
 }
 return true;
}
// Enumerate actual return heads and unordered pairs of gate choices, with
// retaining the original owner counting as a no-move choice. No flow or cuts.
function enumerate(n,ret,gs) {
 const a=Array(n+ret.length).fill(0);
 for(let v=n;v<a.length;v++)a[v]=-1;
 function gate(i) {
  if(i===gs.length)return a.every(x=>x===0);
  const {o,e}=gs[i], heads=[];
  for(let v=0;v<a.length;v++)if(e&(1<<v))heads.push(v);
  for(let x=0;x<heads.length;x++)for(let y=x;y<heads.length;y++) {
   const p=heads[x],q=heads[y];
   a[o]-=2;a[p]++;a[q]++;
   const ok=(p<n||a[p]<=0)&&(q<n||a[q]<=0)&&gate(i+1);
   a[o]+=2;a[p]--;a[q]--;
   if(ok)return true;
  }
  return false;
 }
 function token(i) {
  if(i===ret.length)return gate(0);
  for(let v=0;v<a.length;v++)if(ret[i]&(1<<v)) {
   a[v]++;const ok=token(i+1);a[v]--;
   if(ok)return true;
  }
  return false;
 }
 return token(0);
}

// Force v's return/transit witness to be one arrow and exact incoming one.
let seed=674549;
function pick(n) {seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>9)%n;}
let positive=0;
for(let i=0;i<5000;i++) {
 const n=2+pick(2), l=1+pick(3), m=1+pick(4);
 const ret=Array.from({length:l},(_,v)=>pick(1<<(n+l))&
      (((1<<n)-1)|(((1<<(l-v-1))-1)<<(n+v+1))));
 const gs=Array.from({length:m},()=>{const o=pick(n);return {o,e:pick(1<<(n+l))|(1<<o)};});
 const a=testCuts(n,ret,gs);
 A.equal(a,enumerate(n,ret,gs),JSON.stringify({n,ret,gs}));
 positive+=Number(a);
}
A(positive>0&&positive<5000);
function reachable(g,start) {
 let mask=1<<start;
 for(let old=-1;old!==mask;) {
   old=mask;
   for(let v=0;v<g.length;v++)if(mask&(1<<v))mask|=g[v];
 }
 return mask;
}
function hasCircuit(g) {
 const all=(1<<g.length)-1;
 function walk(v,seen) {
  if(seen===all)return !!(g[v]&1);
  for(let w=1;w<g.length;w++)if(!(seen&(1<<w))&&(g[v]&(1<<w))&&walk(w,seen|(1<<w)))return true;
  return false;
 }
 return walk(0,1);
}
function split(g) {return [1<<g.length,...g.slice(1),g[0]];}
function someOrder(g,t=1) {
 const c=0,s=g.length-1, vs=Array.from({length:g.length-2},(_,v)=>v+1);
 function search(p,left) {
  if(left.length)return left.some((v,j)=>search([...p,v],left.filter((_,k)=>k!==j)));
  const order=[c,s,...p];
  const remap=m=>order.reduce((out,v,i)=>out|(((m>>v)&1)<<i),0);
  const ret=order.slice(1).map((v,i)=>remap(g[v])&(1|(((1<<(g.length-i-2))-1)<<(i+2))));
  const gs=Array.from({length:t},()=>({o:0,e:1|remap(g[0])}));
  return testCuts(1,ret,gs);
 }
 return search([],vs);
}
let strong=0;
const nd=4, a=[];
for(let i=0;i<nd;i++)for(let j=0;j<nd;j++)if(i!==j)a.push([i,j]);
for(let m=0;m<(1<<a.length);m++) {
 const g=Array(nd).fill(0);
 a.forEach(([i,j],k)=>{if(m&(1<<k))g[i]|=1<<j;});
 if(!g.every((_,v)=>reachable(g,v)===(1<<nd)-1))continue;
 strong++;
 A.equal(hasCircuit(g),someOrder(split(g)));
}
const star=split([14,1,1,1]);
for(const t of [1,2,5,10]) {
 A(!someOrder(star,t));
 for(let s=1;s<(1<<star.length)-1;s++)
  A(t*star.filter((m,v)=>!(s&(1<<v))&&(m&s)).length>=t);
}
console.log('Ordered passage: 5000 cut comparisons ('+positive+' feasible); '+strong+' strong digraph reductions; reserve obstructions verified.');
