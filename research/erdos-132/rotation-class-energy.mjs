import assert from "node:assert/strict";

// Erdős #132 partial. Verify the class-overlap count and the integer
// kernel identity for the rank-three step. Does not test ESS or unit distances.
let seed=87655;
const rnd=n=>(seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n;
const dot=(x,y)=>x.reduce((s,t,i)=>s+t*y[i],0);
const det=([a,b,c])=>a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]);
let matrices=0,classFixtures=0,overlapping=0;
for(let k=0;k<10000;k++){
  const M=Array.from({length:3},()=>Array.from({length:4},()=>rnd(5)-2));
  const alpha=Array.from({length:4},(_,j)=>(j%2?-1:1)*det(M.map(row=>row.filter((_,i)=>i!==j))));
  if(alpha.every(a=>a===0))continue;
  assert(M.every(row=>dot(row,alpha)===0));
  for(let i=0;i<2;i++)for(let j=2;j<4;j++)if(alpha[i]&&alpha[j]){
    const v=[0,0,0,0];v[i]=alpha[j];v[j]=-alpha[i];
    assert(dot(v,alpha)===0);
    assert(det(M.map(row=>row.filter((_,x)=>x!==i)))!==0);
  }
  matrices++;
}
for(let test=0;test<3000;test++){
  const L=2+rnd(21),classes=1+rnd(L+2), cls=Array.from({length:L},()=>rnd(classes));
  const B=Array.from({length:classes},()=>0);
  for(const v of cls)B[v]++;
  const w=Math.max(...B), E=[];
  for(let i=0;i<L;i++)for(let j=0;j<i;j++)E.push([i,j]);
  let bad=0;
  for(const p of E)for(const q of E)if(p.some(i=>q.some(j=>cls[i]===cls[j])))bad++;
  assert(bad<=B.reduce((t,x)=>t+x*x,0)*(L-1)**2);
  assert(bad<=L**3*w);
  overlapping+=bad;classFixtures++;
}
console.log({matrices,classFixtures,overlapping});
