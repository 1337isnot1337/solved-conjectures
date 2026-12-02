// Erdős #132: exact outward bounds bracketing the horizontal cutoff in two P4 lenses.
import assert from "node:assert/strict";
const S=10n**12n;
function isqrt(n){let a=0n,b=n+1n;while(b-a>1n){const m=(a+b)/2n;if(m*m<=n)a=m;else b=m;}return a;}
function sqrtInterval(num,den){const lo=isqrt(num*S*S/den);return [lo,lo+1n];}
function width(r,t,b){
  // r and t are represented with the same integer denominator b.
  const X=sqrtInterval(4n*r*r-b*b,4n*b*b);
  const Y=sqrtInterval(4n*r*r*b*b-(b*b-t*t)**2n,4n*b**4n);
  const L=sqrtInterval(t*t*(4n*b*b-t*t),4n*b**4n);
  return [X[0]+Y[0]-L[1],X[1]+Y[1]-L[0]];
}
for(const [r,tLo,tHi,b] of [[92n,83n,84n,100n],[95n,89n,90n,100n]]){
  assert(width(r,tLo,b)[0]*b>r*S);
  assert(width(r,tHi,b)[1]*b<r*S);
}
console.log("P4 horizontal cutoff brackets certified");
