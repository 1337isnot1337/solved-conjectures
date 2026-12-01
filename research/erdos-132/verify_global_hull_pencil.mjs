// Erdős #132: strict hull support and an exact wide-pencil obstruction.
import assert from "node:assert/strict";
const C=[[-40,0],[40,0]],X=[[0,-32],[0,33],[-8,-20],[8,20]],S=C.concat(X);
const sub=([x,y],[u,v])=>[x-u,y-v], dot=([x,y],[u,v])=>x*u+y*v;
const d2=(x,y)=>dot(sub(x,y),sub(x,y));
for(const x of X)assert(S.every(y=>d2(x,y)<=65**2));
assert.equal(d2(X[0],X[1]),65**2);
for(const [x,y] of [[X[0],X[1]],[X[1],X[0]]])
 for(const w of S)if(w!==x)assert(2*dot(sub(x,y),sub(w,x))<=-d2(w,x));
// r=3/4, tan(phi/2)=3/8, sin(phi)=48/73, cos(phi)=55/73.
// sin(beta)=1-sqrt(2/3) is between 18/100 and 19/100.
assert(81**2*3<2*100**2&&2*100**2<82**2*3);
assert(100**2-19**2>98**2); // hence cos(beta)>98/100
assert(4*(48*98+55*18)>3*73*100);
assert(4*36< (3/4)**2*4*73); // leaf separation 6/sqrt(73)<r
console.log("global exposed-support and wide-pencil checks passed");
