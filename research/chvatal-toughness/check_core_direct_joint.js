'use strict';
const A=require('node:assert/strict');
function testCuts(n,ret,gs) {
 const l=ret.length, C=(1<<n)-1, U=(1<<l)-1;
 for(let s=0;s<=C;s++) {
  const g=ret.filter(x=>!(x&(C^s))).length;
  for(let j=0;j<=U;j++) {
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
  for(let v=0;v<n;v++)if(ret[i]&(1<<v)) {
   a[v]++;const ok=token(i+1);a[v]--;
   if(ok)return true;
  }
  return false;
 }
 return token(0);
}
const positive=[{o:0,e:7},{o:1,e:10}];
A(testCuts(2,[1,1],positive));
A(enumerate(2,[1,1],positive));
for(let m=0;m<4;m++) {
 const taken=positive.map(({o,e},i)=>({o,e:(1<<o)|(e&((m>>i)&1?12:3))}));
 A(!enumerate(2,[1,1],taken));
}
const negative=[{o:0,e:7},{o:1,e:30},{o:1,e:30}];
A(!testCuts(2,[1,1,1],negative));
A(!enumerate(2,[1,1,1],negative));
let seed=41687411;
function pick(n) {seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>9)%n;}
let ok=0;
for(let i=0;i<6000;i++) {
 const n=2+pick(2), l=1+pick(3), m=1+pick(4);
 const ret=Array.from({length:l},()=>pick(1<<n));
 const gs=Array.from({length:m},()=>{const o=pick(n);return {o,e:pick(1<<(n+l))|(1<<o)};});
 const pass=testCuts(n,ret,gs);
 A.equal(pass,enumerate(n,ret,gs),JSON.stringify({n,ret,gs}));
 ok+=Number(pass);
}
A(ok>0&&ok<6000);
console.log('Joint direct routing: 6000 cut-vs-enumeration comparisons ('+ok+' feasible); shared-gate examples verified.');
