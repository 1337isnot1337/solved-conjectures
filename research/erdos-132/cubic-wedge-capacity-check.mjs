import assert from "node:assert/strict";
// #132: exact finite checks for mixed-wedge and repeated-tip capacity bounds.
const N=([a,b])=>a*a+b*b;
const add=([a,b],[c,d])=>[a+c,b+d], sub=([a,b],[c,d])=>[a-c,b-d];
let rhombi=0,large=0,graphs=0,wedges=0;
for(let a=-12;a<=12;a++)for(let b=-12;b<=12;b++)
for(let c=-12;c<=12;c++)for(let d=-12;d<=12;d++){
 const f=[a,b],g=[c,d],l=N(f);
 if(!l||N(g)!==l||!N(sub(f,g))||!N(add(f,g)))continue;
 const r=N(sub(f,g)),s=N(add(f,g));
 assert(r+s===4*l);
 const D=Math.max(l,r,s);
 assert(2*l<=D);rhombi++;
 if(2*l>Math.max(l,r)){assert(s>Math.max(l,r));large++;}
}
// Generate abstract line layers with each connected component a tree or unicycle.
// This tests the combinatorial inequality separately, not geometric realizability.
let seed=132;
const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
for(let t=0;t<2500;t++){
 const n=5+rand(35), w=Array.from({length:n},()=>rand(4)),K=2+rand(5);
 const L=Array.from({length:K},()=>Array(n).fill(0));
 let M=0;
 for(let j=0;j<K;j++){
   const A=Array.from({length:n},(_,i)=>i).filter(i=>w[i]===j%4&&rand(4));
   for(let i=1;i<A.length;i++){
      const u=A[i],v=A[rand(i)];L[j][u]++;L[j][v]++;M++;
   }
   if(A.length>=3 && rand(2)){L[j][A[0]]++;L[j][A.at(-1)]++;M++;}
 }
 let active=0,W=0;
 for(let i=0;i<n;i++){
   const v=L.map(d=>d[i]).filter(x=>x>0);
   active+=Number(v.length>0);
   for(let j=0;j<v.length;j++)for(let k=0;k<j;k++)W+=v[j]*v[k];
 }
 assert(M<=active+W);wedges+=W;graphs++;
}
assert(large>0&&wedges>0);
console.log({rhombi,large,graphs,wedges});
