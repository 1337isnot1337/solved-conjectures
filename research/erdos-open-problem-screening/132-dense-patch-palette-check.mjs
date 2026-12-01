// Erdős #132: exact diagnostics for the compact-core palette contradiction.
// Run: node 132-dense-patch-palette-check.mjs
import assert from 'node:assert/strict';
const N=(a,b)=>a*a-a*b+b*b;
const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
const inc=(m,k)=>m.set(k,1+(m.get(k)??0));
let pairs=0, hullChecks=0;
for(const s of [5,11,20,42]) for(const D of [1n,3n,13n]){
  const X=[], S=[];
  // Numerators on a strictly convex parabola, all with denominator D.
  for(let i=-s;i<=s;i++){
    const i0=BigInt(i);
    X.push([i0,1n+i0*i0]);
  }
  for(let i=-s;i<=s;i++)for(let j=-s;j<=s;j++)S.push([BigInt(i),BigInt(j)]);
  const edge=new Map();
  for(const [i,j] of X) for(const [a,b] of X)
    if(i!==a) inc(edge,[i-a,j-b].join());
  for(const v of edge.values()) {assert.ok(v<=2);hullChecks++;}
  const vectors=new Map(),norms=new Map();
  for(const [i,j] of X) for(const [a,b] of S){
    const v=[i-D*a,j-D*b];
    const key=v.join();
    if(!vectors.has(key)){
      const n=N(...v), g=gcd(n,D*D);
      inc(norms,[n/g,D*D/g].join());
    }
    inc(vectors,key);
    pairs++;
  }
  const total=X.length*S.length;
  const energy=[...vectors.values()].reduce((acc,t)=>acc+t*t,0);
  assert.ok(energy<=total+2*S.length*(S.length-1));
  assert.ok(total*total<=energy*vectors.size);
  assert.equal([...norms.values()].reduce((a,b)=>a+b,0),vectors.size);
}
console.log({pairs,hullChecks});
