// Erdős #132: exact hexagonal threshold and projection-budget regressions.
import assert from "node:assert/strict";
// Sign of 3r^2 - 1 - sqrt(3)r for r=u/v when 3r^2-1>=0.
const hex=(u,v)=>{const a=3n*u*u-v*v;assert(a>=0n);return a*a-3n*u*u*v*v};
assert(hex(933n,1000n)<0n);
assert(hex(934n,1000n)<0n);
assert(hex(935n,1000n)>0n);
assert(hex(94n,100n)>0n);
// On the six-pin shell the biggest nonunit core chord has length sqrt(3)/2.
assert(4n*94n**2n>3n*100n**2n);
// Averaging the two absolute axial shifts gives max(abs(a),abs(b)).
const abs=x=>x<0n?-x:x,max=(x,y)=>x>y?x:y;
for(let a=-32n;a<=32n;a++)for(let b=-32n;b<=32n;b++)
  assert.equal(abs(a+b)+abs(a-b),2n*max(abs(a),abs(b)));
console.log("hexagonal threshold and two-point projection identity passed");
