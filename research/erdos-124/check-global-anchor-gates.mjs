// Exact diagnostic for the classwise congruence at anchor gates.
import assert from "node:assert/strict";
const cases=[[3n,4n,7n],[3n,4n,6n],[3n,5n,7n,13n],[4n,8n,16n,5n,25n],[3n,9n,27n,5n,25n,125n]];
function primitive(b){
 for(let t=2n;t<=b;t++)for(let x=t,e=1n;x<=b;x*=t,e++)if(x===b)return [t,e];
}
const gcd=(a,b)=>b?gcd(b,a%b):a;
let state=124;
function rand(m){state=(Math.imul(state,1664525)+1013904223)>>>0;return state % m;}
let relations=0,skipped4=0,earlyActualZero=0;
for(const D of cases){
 const meta=new Map(D.map(b=>[b,primitive(b)]));
 const groups=new Map();
 for(const b of D){const [t,e]=meta.get(b);if(!groups.has(t))groups.set(t,[]);groups.get(t).push([b,e]);}
 const cap=D.reduce((a,b)=>a<b?a:b)**32n;
 const val=new Map();
 for(const b of D)for(let a=b;a<=cap;a*=b){
   if(!val.has(a))val.set(a,[]);
   val.get(a).push(b);
 }
 const all=[...val.keys()].sort((a,b)=>a<b?-1:1);
 const prefix=new Map(),G=new Map();
 let total=0n;
 for(const a of all){
   G.set(a,{prefix:new Map(prefix),r:total-a});
   for(const b of val.get(a)){
     const [t]=meta.get(b);
     prefix.set(t,(prefix.get(t)||0n)+a);
     total+=a;
   }
 }
 const anchors=[];
 for(const [t,g] of groups){
   const b=g.reduce((a,[b])=>a<b?a:b,g[0][0]),e=meta.get(b)[1],L=g.reduce((v,[,w])=>v/gcd(v,w)*w,1n);
   for(let k=1n;;k++){
     const j=k*L-e;
     if(j<=0n)continue;
     const a=t**j;
     if(a*b>cap)break;
     assert(val.get(a).length===1&&val.get(a)[0]===b);
     const next=all.find(x=>x>a&&meta.get(val.get(x)[0])[0]===t);
     assert(next===a*b);
     anchors.push({a,b,t});
   }
 }
 for(let i=0;i<1800;i++){
   const {a,b,t}=anchors[rand(anchors.length)];
   const pool=all.filter(x=>x>a);
   if(pool.length<4)continue;
   const list=[a];let left=[...pool];
   for(let k=0;k<4;k++)list.push(left.splice(rand(left.length),1)[0]);
   const z=1n+BigInt(rand(2));
   if((2n*z)%b===0n){skipped4++;continue;}
   const c=[z,-z,1n,1n,-2n];
   let v=0n,r=0n;
   for(let k=0;k<list.length;k++){
     const x=list[k],g=G.get(x), cls=meta.get(val.get(x)[0])[0];
     v+=c[k]*((g.prefix.get(t)||0n)-(cls===t?x:0n));
     r+=c[k]*g.r;
   }
   assert((v+2n*z*a)%(b*a)===0n && v!==0n);
   if(r===0n)earlyActualZero++;
   relations++;
 }
}
console.log({relations,skipped4,earlyActualZero});
