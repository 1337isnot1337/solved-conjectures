'use strict';
const assert=require('node:assert/strict');
function pop(x){let n=0;while(x){x&=x-1;n++;}return n;}
function components(g,left){
 const out=[];
 while(left){
  let q=left&-left,s=0;
  while(q){const bit=q&-q;q^=bit;if(s&bit)continue;s|=bit;q|=g[31-Math.clz32(bit)]&left&~s;}
  left^=s;out.push(s);
 }
 return out;
}
function kappa(g,s){
 let k=pop(s)-1;
 for(let d=s;;d=(d-1)&s){
   if(pop(d)<k&&components(g,s^d).length>=2)k=pop(d);
   if(!d)return k;
 }
}
let seed=24586213;
function rnd(n){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return (seed>>>8)%n;}
let fixtures=0, subsets=0, proofs=0, nonGlobal=0, pathCount=0;
function test(J,b,missing,routed=[]){
 const part=b.flatMap((m,i)=>Array(m).fill(i)),n=part.length,a=(1<<n)-1;
 const groups=b.map((_,v)=>part.reduce((s,u,i)=>s|(u===v?1<<i:0),0));
 const X=part.map(u=>part.reduce((s,v,i)=>s|(((J[u]>>v)&1)<<i),0));
 const F=X.map(()=>0), load=X.map(()=>b.map(()=>0));
 function del(u,v){
   if(((X[u]>>v)&1)&&!(F[u]&(1<<v))&&!load[u][part[v]]&&!load[v][part[u]]){
     F[u]|=1<<v;F[v]|=1<<u;load[u][part[v]]++;load[v][part[u]]++;
   }
 }
 if(Array.isArray(missing))missing.forEach(([u,v])=>del(u,v));
 else for(let i=0;i<n*7;i++)del(rnd(n),rnd(n));
 const Y=X.map((s,i)=>s&~F[i]);
 const d=b.map((_,v)=>Math.max(...load.map(x=>x[v])));
 nonGlobal+=F.filter(x=>pop(x)>Math.max(...d)).length;
 let gone=0;
 for(const P of routed){
   P.forEach((u,i)=>{assert.ok(!(gone&(1<<u)));gone|=1<<u;for(let j=i+1;j<P.length;j++)assert.equal(!!(Y[u]&(1<<P[j])),j===i+1);});
   pathCount++;
 }
 if(!routed.length&&missing===true)gone=1<<rnd(n);
 const r=groups.map(f=>pop(f&gone)), m=a^gone;
 let h=0;
 b.forEach((x,i)=>{assert.ok(x-r[i]>=2*d[i]+1);if((x-r[i]-2*d[i])*b[h]<(b[h]-r[h]-2*d[h])*x)h=i;});
 const num=b[h]-r[h]-2*d[h],den=b[h], k=kappa(X,a);
 const ky=kappa(Y,m);assert.ok(ky*den>=num*k);
 for(let s=m;;s=(s-1)&m){
   const rem=m^s,cs=components(Y,rem);
   if(cs.length>=2||pop(rem)<=1){
     const D=groups.reduce((w,f,i)=>w|(pop(f&rem)<=2*d[i]?f:0),0);
     assert.ok(pop(D)*num<=pop(s)*den);
     const thick=rem&~D, comps=components(Y,thick);
     let t=D;
     if(thick&&comps.length===1&&pop(rem)>1){
       const outside=cs.find(c=>!(c&thick));assert.ok(outside);
       const u=part[31-Math.clz32(outside&-outside)];
       t=groups.reduce((w,f,v)=>w|(((J[u]>>v)&1)?f:0),0);
     }
     assert.equal(t&~D,0);
     assert.ok(pop(a^t)<=1||components(X,a^t).length>=2);
     proofs++;
   }
   subsets++;
   if(s===0)break;
 }
 fixtures++;
}
for(let t=0;t<28;t++)test(t%2?[6,5,3]:[2,5,2],t%3?[4,4,4]:[3,5,4],true);
test([2,5,2],[4,4,4],[],[[0,4,8]]);
test([6,5,3],[5,5,5],[[0,5],[0,10]],[[0,6,1,5]]);
test([6,5,3],[5,5,5],[[0,5],[0,10],[1,6]],[[0,7,1]]);
test([2,5,2],[5,5,5],[],[[0,5,10],[1,6,11]]);
assert.ok(nonGlobal>0);
console.log('Fibre connectivity: '+fixtures+' fixtures, '+subsets+' residual subsets, '+proofs+' rounded cut witnesses, '+pathCount+' induced paths, '+nonGlobal+' clones above the per-interface budget globally.');
