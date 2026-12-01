// Erdős #132: exact regression of diameter-isolate arc truncation.
// Fixtures use an integer two-pin lens; no floating point is used in the support test.
import assert from "node:assert/strict";
const dot=([x,y],[u,v])=>x*u+y*v, cross=([x,y],[u,v])=>x*v-y*u;
const sub=([x,y],[u,v])=>[x-u,y-v];
const d2=(x,y)=>{const z=sub(x,y); return dot(z,z)};
const pairs=a=>a.flatMap((x,i)=>a.slice(i+1).map(y=>[x,y]));
function truncate(C,X,D2,R2,wantRank){
  const partners=C.map(c=>C.find(d=>d2(c,d)===D2));
  assert(partners.every(Boolean));
  assert(X.every(x=>C.every(c=>d2(c,x)<=R2)));
  const xx=pairs(X); assert(xx.every(([x,y])=>d2(x,y)<=R2));
  const lengths=[...new Set(xx.map(([x,y])=>d2(x,y)))].sort((a,b)=>b-a);
  const j=lengths[0]===R2?2:1, e2=lengths[j-1]; assert.equal(j,wantRank);
  const keep=new Set(X.filter(x=>C.every(c=>d2(x,c)<R2)));
  C.forEach((c,i)=>{
    const u=sub(partners[i],c);
    const on=X.filter(x=>d2(x,c)===R2);
    assert(on.every(x=>dot(u,sub(x,c))>0));
    on.sort((x,y)=>cross(sub(y,c),sub(x,c)));
    for(const x of on.slice(0,j).concat(on.slice(-j)))keep.add(x);
    for(const x of X)for(const y of on)assert(dot(sub(x,c),sub(y,c))>0);
  });
  assert(keep.size<X.length); // fixture does exercise deletion
  for(const [x,y] of xx)if(d2(x,y)===e2)assert(keep.has(x)&&keep.has(y));
  return {rank:j,e2,retained:keep.size};
}
const pins=[[-50,0],[50,0]];
const boundary=[[-15,0],[-13,16],[-13,-16],[-10,25],[-10,-25]];
const base=boundary.concat(boundary.map(([x,y])=>[-x,y]),[[0,-32]]);
const a=truncate(pins,base,10000,4225,1);
const b=truncate(pins,base.concat([[0,33]]),10000,4225,2);
assert.equal(a.retained,5);assert.equal(b.retained,10);
const rStar=1/Math.sqrt(5-2*Math.sqrt(3));
assert(rStar>.806&&rStar<.808);
console.log("rank-one and rank-two isolate support checks passed",a,b,rStar);
