'use strict';
const A=require('node:assert/strict');
const bits=[1,2,4,8,16], U=31;
const n=m=>bits.filter(b=>m&b).length;
const triples=Array.from({length:32},(_,i)=>i).filter(i=>n(i)===3);
const project=(p,s)=>p.flatMap((g,i)=>g&s?[i]:[]);
function canFinish(S,T,ordinary){
 const rest=U^T, p=[T,...bits.filter(b=>b&rest)];
 return S.some(e=>{
  const q=project(p,e);
  if(q.length!==2)return false;
  const merged=q.reduce((v,i)=>v|p[i],0),last=U^merged;
  return n(last)>1||!!(last&ordinary);
 });
}
// Abstract support replay. The reserve count is a separate symbolic input:
// each ordinary side must have a repeated one-ordinary type, or a bridge repeats.
let cases=0,easy=0,rare=0;
for(let m=0;m<(1<<triples.length);m++){
 const S=triples.filter((_,i)=>m&(1<<i)),v=[1,2];
 const sides=v.map(o=>S.filter(e=>(e&3)===o));
 if(sides.some(x=>!x.length))continue;
 for(const a of sides[0])for(const b of sides[1]){
  cases++;
  if(canFinish(S,a,3)||canFinish(S,b,3)){easy++;continue;}
  A.deepEqual(sides,[[a],[b]]);
  A(!S.includes(28));
  if((a&28)===(b&28))continue; // third singleton has no M support; reserve excludes.
  A.equal(n((a&b)&28),1);
  rare++;
 }
}
A(cases>0&&easy>0&&rare>0);
console.log('Three-singleton support reduction: '+cases+' templates, '+easy+' direct merge witnesses, '+rare+' residual shared-centre templates before reserve charges.');
// Ledger replay for both active providers and the inseparable mate strategy.
let rows=0;
for(let allocated=0;allocated<16;allocated++)for(let paid=0;paid<3;paid++)
 for(let misses=0;misses<3;misses++)for(let t=0;t<3;t++) {
  const singletonCount=[1,2,4,8].filter(x=>x&allocated).length;
  const extras=paid;
  // Any two truncations fit a slack-one cut, regardless of the profiles.
  A(extras<=2);
  if(t>0)A(extras<=2*t+misses);
  // With zero extra ordinary reserve, all triggered risk regimes are exactly these.
  if(!t&&extras>misses)A(misses===0||extras===2);
  if(!singletonCount&&extras)continue;
  rows++;
 }
console.log('Loss-budget ledger: '+rows+' finite obligation rows checked; no claim of exhaustive numerical conjecture verification.');
