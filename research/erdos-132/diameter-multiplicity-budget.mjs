// Erdős dot 2. Partial research for Erdős #132, not a resolution.
// Run: node research/erdos-132/diameter-multiplicity-budget.mjs
// Exact squared-distance regression checks; finite tests do not prove the lemmas.
import assert from "node:assert/strict";

const ds = ([x,y], [u,v]) => (x-u)**2+(y-v)**2;
const turn = ([x,y], [u,v], [p,q]) => (u-x)*(q-y)-(v-y)*(p-x);
function hull(points) {
  const sorted=points.slice().sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
  const half = seq => {
    const out=[];
    for(const p of seq) {
      while(out.length>=2 && turn(out.at(-2),out.at(-1),p)<=0) out.pop();
      out.push(p);
    }
    return out;
  };
  return new Set([...half(sorted), ...half(sorted.slice().reverse())]);
}
function stats(points) {
  const pairs = new Map();
  for(let i=0;i<points.length;i++) for(let j=i+1;j<points.length;j++) {
    const a=points[i],b=points[j],d=ds(a,b);
    if(!pairs.has(d)) pairs.set(d,[]);
    pairs.get(d).push([a,b]);
  }
  return {pairs, lengths:[...pairs.keys()].sort((a,b)=>a-b)};
}
function shorterThanGap(t,d,r) {
  const x=d-r-t;
  return x>0 && x*x>4*r*t;
}
const grid=Array.from({length:16},(_,i)=>[i%4,i>>2]);
let configurations=0, pinChecks=0, activeBudgets=0, nonzeroShortLabels=0;
for(let mask=0;mask<2**grid.length;mask++) {
  const points=grid.filter((_,i)=>mask&(1<<i));
  const n=points.length;
  if(n<5) continue;
  const {pairs,lengths}=stats(points);
  const d=lengths.at(-1),r=lengths.at(-2),delta=lengths[0];
  const red=pairs.get(d),blue=pairs.get(r),k1=red.length,k2=blue.length;
  const l1=hull(points),l2=hull(points.filter(p=>!l1.has(p)));
  const layer=new Set([...l1,...l2]), N=layer.size;
  const B=pairs.get(delta).filter(([p,q])=>layer.has(p)||layer.has(q)).length;
  const Df=Math.max(0,n+1-k2), Sf=Math.max(0,n+1-pairs.get(delta).length);
  assert(k2<=N+2*k1 && k1+k2<=2*N && 2*k2<=3*N);
  assert(pairs.get(delta).length<=B+3*(n-N));
  // Finite inequalities with deficits keep the tests non-vacuous.
  assert(6*k1>=n+4-B-Sf-3*Df);
  assert(3*k1<=n+2*B-5+2*Sf+3*Df);
  ++configurations;
  const pins=new Set(red.flat());
  const Y=new Set(blue.filter(([p,q])=>!pins.has(p)&&!pins.has(q)).flat());
  if(Y.size===0) continue;
  activeBudgets++;
  assert.equal(hull([...Y]).size,Y.size);
  const short=lengths.filter(t=>shorterThanGap(t,d,r)).length;
  if(short>0) nonzeroShortLabels++;
  assert(2*(lengths.length-1-short)>=Y.size);
  for(const p of pins) {
    const counts=new Map();
    for(const y of Y) {
      const t=ds(p,y);
      assert(!shorterThanGap(t,d,r));
      counts.set(t,(counts.get(t)||0)+1);
      assert(counts.get(t)<=2);
    }
    ++pinChecks;
  }
}
assert(configurations>60000 && activeBudgets>1000 && nonzeroShortLabels>0);
console.log({configurations,pinChecks,activeBudgets,nonzeroShortLabels});
