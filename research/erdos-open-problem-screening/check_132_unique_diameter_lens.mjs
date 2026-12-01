import assert from 'node:assert/strict';

// Erdős #132: exact arithmetic sanity checks, not a proof of the conjecture.
// (x,y,d) denotes (sqrt(3)*x/(2d), y/(2d)).
const samples = [[-1n,0n,1n],[1n,0n,1n],[0n,1n,1n],[0n,-1n,1n]];
for(const t of [-4n,-5n,-6n,-8n]){
  const den=3n+t*t, x=-6n-2n*t, y=den+t*x;
  for(const sx of [-1n,1n]) for(const sy of [-1n,1n]){
    samples.push([sx*x,sy*y,den]);
  }
}
const scale=samples.reduce((a,p)=>a*p[2],1n);
const pts=samples.map(([x,y,d])=>[x*(scale/d),y*(scale/d)]);
function norm(i,j){
  const [a,b]=pts[i], [c,d]=pts[j];
  return 3n*(a-c)**2n+(b-d)**2n;
}
const unit=4n*scale**2n;
const diameter=3n*unit;
const sq=pts.map((_,i)=>pts.map((_,j)=>norm(i,j)));
let tested=0;
function check(subset){
  const edges=new Map();
  for(let p=0;p<subset.length;++p) for(let q=p+1;q<subset.length;++q){
    const i=subset[p], j=subset[q], k=sq[i][j];
    assert(k>0n && k<=diameter);
    const a=edges.get(k)??[]; a.push([i,j]); edges.set(k,a);
  }
  assert.equal(edges.get(diameter).length,1);
  assert.equal(edges.get(unit).length,subset.length+1);
  const third=[...edges.keys()].filter(k=>k<unit).reduce((a,b)=>a>b?a:b,0n);
  assert(third>0n && edges.get(third).length<=4);
  for(const [i,j] of edges.get(third)) assert(i<2 && j>=4);
  ++tested;
  return edges.get(third).length;
}
assert.equal(check([0,1,2,3,4,5,6,7]),4);
for(let mask=1;mask<1<<16;++mask){
  check(pts.map((_,i)=>i).filter(i=>i<4 || mask&(1<<(i-4))));
}
console.log(`${tested} exact checks; sharp four-fold third distance attained`);
