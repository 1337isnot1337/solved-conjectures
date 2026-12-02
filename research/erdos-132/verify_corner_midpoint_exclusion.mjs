// Erdős #132: exact positive margin for the midpoint exclusion at r=0.92.
import assert from "node:assert/strict";
const S=10n**12n;
function root(n){let a=0n,b=n+1n;while(b-a>1n){const m=(a+b)/2n;if(m*m<=n)a=m;else b=m;}return a;}
const I=(n,d)=>{const x=root(n*S*S/d);return [x,x+1n]};
const b=1000n,r=920n;
function lens(t){
  const X=I(4n*r*r-b*b,4n*b*b);
  const Y=I(4n*r*r*b*b-(b*b-t*t)**2n,4n*b**4n);
  const L=I(t*t*(4n*b*b-t*t),4n*b**4n);
  return {X,Y,L,H:[X[0]+Y[0]-L[1],X[1]+Y[1]-L[0]]};
}
const a=lens(836n),z=lens(840n),R=92n*S/100n;
assert(a.H[0]>R&&z.H[1]<R);
assert(a.H[1]-R<41n*S/100000n);
assert(2n*a.X[0]>154n*S/100n&&z.L[1]<763n*S/1000n);
assert(10n*836n**2n*(2n*b*b-836n**2n)>9n*b**4n);
assert(9n*(1000n*154n-100n*763n)*100n>7n*80n*763n*154n);
const gain=23n*(a.H[1]**2n-R**2n);
assert(a.H[1]-R+root(gain)+1n<134n*S/1000n);
console.log("centroid displacement > .070; corner-midpoint radius < .067");
