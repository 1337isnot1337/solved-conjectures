// Erdős #132: exact arithmetic for the finite-pin moment obstruction.
import assert from "node:assert/strict";
const choose=(n,k)=>{let x=1n;for(let j=1n;j<=k;j++)x=x*(n+1n-j)/j;return x};
for(let p=1n;p<=64n;p++){
  // a_p / a_(p-1) = (2p-1)/(2p), where a_p = binom(2p,p)/4^p.
  assert.equal(choose(2n*p,p)*2n*p,4n*(2n*p-1n)*choose(2n*p-2n,p-1n));
}
for(const [num,den,wantP,wantK] of [[9n,10n,3n,89n],[19n,20n,5n,149n],[99n,100n,25n,749n]]){
  const v=2n*num-den; // lambda=(2r-1)/r
  const p=num*num/(2n*(num*num-v*v))+1n;
  assert.equal(p,wantP);
  assert((2n*p-1n)*num*num>2n*p*v*v);
  if(p>1n)assert((2n*p-3n)*num*num<=2n*(p-1n)*v*v);
  assert.equal(30n*p-1n,wantK);
}
const poly=(u,v)=>6n*u**3n-4n*u*u*v-2n*u*v*v+v**3n;
assert(poly(825n,1000n)<0n&&poly(826n,1000n)>0n);
console.log("projection moment ratios, effective pin cutoffs, and cubic bracket passed");
