import assert from "node:assert/strict";
// Erdős #132: exact checks for transfer through a collapsed diameter.
// The quotient diameter argument is combinatorial; coordinates here are test fixtures.
const add=([x,y],[a,b])=>[x+a,y+b],sub=([x,y],[a,b])=>[x-a,y-b];
const mul=([x,y],[a,b])=>[x*a-y*b,x*b+y*a],norm=([x,y])=>x*x+y*y;
const conj=([x,y])=>[x,-y];
const q=[[5,0],[-13,0],[5,0]];
const good=[[1,1],[0,0],[1,0]],bad=[[1,0],[0,0],[1,0]];
const sig=p=>[p.reduce((a,x)=>a+norm(x),0),...add(mul(p[1],conj(p[0])),mul(p[2],conj(p[1]))),...mul(p[2],conj(p[0]))].join(",");
const pr=p=>p.join(",");
const rng=(()=>{let s=132;return n=>{s=(Math.imul(1664525,s)+1013904223)>>>0;return (s>>>8)%n}})();
function grid(n){const a=[];while(a.length<n){const w=[rng(11)-5,rng(11)-5];if(!a.some(v=>pr(v)===pr(w)))a.push(w)}return a}
let edges=0,matchingChecks=0,forestChecks=0,degreeTwo=0,weightedPairs=0;
for(let t=0;t<800;t++){
 const A=grid(1+rng(20)),B=grid(1+rng(20));
 for(const [g,isGood] of [[good,true],[bad,false]]){
  const labels=new Map();
  for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++){
   const delta=sub(B[j],A[i]);
   const label=sig(g.map((v,k)=>add(v,mul(delta,q[k]))));
   if(!labels.has(label))labels.set(label,[]);labels.get(label).push([i,j]);edges++;
  }
  for(const L of labels.values()){
   const v=A.length+B.length,root=Array.from({length:v},(_,i)=>i),D=root.map(()=>0);
   const find=x=>x===root[x]?x:(root[x]=find(root[x]));
   for(const [i,j0] of L){
    const j=j0+A.length;
    D[i]++;D[j]++;
    const u=find(i),w=find(j);assert(u!==w);root[u]=w;
   }
   assert(L.length<=Math.min(A.length,B.length)*(isGood?1:2));
   if(isGood) {assert(Math.max(...D)<=1);matchingChecks++;}
   else {assert(Math.max(...D)<=2);forestChecks++;degreeTwo+=Number(Math.max(...D)===2);}
  }
 }
 const Q=grid(2+rng(20)),W=Q.map(()=>1+rng(15)),D=[];
 for(let i=0;i<Q.length;i++)for(let j=0;j<i;j++)D.push([i,j,norm(sub(Q[i],Q[j]))]);
 const mx=Math.max(...D.map(e=>e[2]));
 const E=D.filter(e=>e[2]===mx),charge=E.reduce((s,[i,j])=>s+Math.min(W[i],W[j]),0);
 assert(charge<=W.reduce((a,b)=>a+b,0));
 let layer=0;
 for(let k=1;k<=Math.max(...W);k++){const e=E.filter(([i,j])=>Math.min(W[i],W[j])>=k).length;
  assert(e<=W.filter(w=>w>=k).length);layer+=e;}
 assert(layer===charge);weightedPairs+=D.length;
}
assert(degreeTwo>0);
console.log({edges,matchingChecks,forestChecks,degreeTwo,weightedPairs});
