'use strict';
const A=require('node:assert/strict');
const id=(u,v)=>Math.min(u,v)*8+Math.max(u,v), key=e=>id(...e);
function feasible(n,r,edges,F){
 const optional=new Set(edges.map(key));
 const links=new Map([...edges,...F].map(e=>[key(e),e]));
 const adj=Array.from({length:n},()=>[]);
 for(const [u,v] of links.values()){adj[u].push(v);adj[v].push(u);}
 const need=Array(64).fill(0);
 for(const e of F)need[key(e)]++;
 let left=[...r], q=r.reduce((s,v)=>s+v,0);
 left[0]--;
 function go(u,m){
  if(!m){
   if(!adj[u].includes(0))return false;
   const k=id(u,0);if(!optional.has(k)&&need[k]<=0)return false;need[k]--;
   const yes=need.every(x=>x<=0);need[k]++;
   return yes;
  }
  for(const v of adj[u])if(left[v]){
   const k=id(u,v);if(!optional.has(k)&&need[k]<=0)continue;need[k]--;left[v]--;
   const found=go(v,m-1);
   need[k]++;left[v]++;
   if(found)return true;
  }
  return false;
 }
 return go(0,q-1);
}
function completeRule(n,r,F){
 const b=r.map(v=>2*v),adj=Array.from({length:n},()=>[]);
 for(const [u,v] of F){b[u]--;b[v]--;adj[u].push(v);adj[v].push(u);}
 if(b.some(x=>x<0)||2*Math.max(...b)>b.reduce((s,x)=>s+x,0))return false;
 const seen=new Set(),parts=[];
 for(let i=0;i<n;i++)if(!seen.has(i)){
  const Q=[i];seen.add(i);
  for(let j=0;j<Q.length;j++)for(const v of adj[Q[j]])if(!seen.has(v)){seen.add(v);Q.push(v);}
  parts.push(Q);
 }
 return parts.length===1||parts.every(Q=>Q.some(v=>b[v]>0));
}
let state=301451;
function rng(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return(state>>>9)%n;}
let compared=0,closures=0,localOnly=0,virtual=0;
for(let i=0;i<4800;i++){
 const n=rng(2)+3,r=Array.from({length:n},()=>1+rng(2)),E=[];
 for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)E.push([u,v]);
 const J=E.filter(()=>rng(5)!==0),I=new Set(J.map(key));
 const pool=i<2400&&J.length?J:E;
 const F=Array.from({length:rng(7)},()=>pool[rng(pool.length)]);
 A.equal(feasible(n,r,E,F),completeRule(n,r,F));compared++;
 for(const [x,y] of E)if(!I.has(id(x,y))){
  const sees=(u,v)=>I.has(id(u,v));
  const d=u=>r.reduce((s,w,v)=>s+(sees(u,v)?w:0),0);
  const b=F.filter(([z,w])=>sees(y,z)&&sees(x,w)||sees(y,w)&&sees(x,z)).length;
  const R=r.reduce((s,v)=>s+v,0);
  if(d(x)+d(y)<R+b)continue;
  const prior=feasible(n,r,J,F);
  A.equal(prior,feasible(n,r,[...J,[x,y]],F));
  closures++;
  if(F.some(e=>!I.has(key(e))))virtual++;
  if(prior&&d(x)+d(y)<R+F.length)localOnly++;
 }
}
A(closures>0&&localOnly>0&&virtual>0);
console.log('Protected weighted closure: '+closures+' exact comparisons, '+localOnly+' positive cases using the local charge, '+virtual+' with exact-use virtual traversals; '+compared+' complete-graph residual comparisons.');
