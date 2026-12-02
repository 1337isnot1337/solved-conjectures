// Erdős #132: exact fixtures for a shortest hull diagonal and paired circular runs.
import assert from "node:assert/strict";
const P=[[0,0],[5,12],[10,0],[5,-12]];
const sub=([x,y],[u,v])=>[x-u,y-v],dot=([x,y],[u,v])=>x*u+y*v;
const d2=(x,y)=>dot(sub(x,y),sub(x,y));
const lengths=P.flatMap((x,i)=>P.slice(i+1).map(y=>d2(x,y)));
assert.equal(Math.min(...lengths),100);
assert.equal(d2(P[0],P[2]),100);
for(const w of [P[1],P[3]])assert(2*dot(sub(P[0],w),sub(P[2],w))>=169);
const C=[7n,-3n], pts=[];
for(let q=0n;q<=12n;q++){
  const V=[144n-q*q,24n*q], B=144n+q*q;
  const x=C.map((c,i)=>B*c+V[i]), y=C.map((c,i)=>B*c-V[i]);
  assert(x.every((c,i)=>c+y[i]===2n*B*C[i]));
  assert(V[0]**2n+V[1]**2n===B*B);
  pts.push({x,y,B});
}
assert.equal(pts.length,13);
console.log("shortest-diagonal and split antipodal-run checks passed");
