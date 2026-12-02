// Erdős #132: exact arithmetic behind a four-pin trapezoid separator.
import assert from "node:assert/strict";
for(let b=10n;b<=90n;b++)for(let a=(9n*b+9n)/10n;a<b;a++){
  // L^2 - X_R^2 = (1-r^4)/4.
  assert(b**4n>a**4n);
  // Positive difference after squaring the vertical-corner inequality.
  assert.equal(b**4n+2n*a*b**3n-3n*a*a*b*b-a**3n*b+a**4n,
    (b-a)*(b**3n+3n*a*b*b-a**3n));
  assert((b-a)*(b**3n+3n*a*b*b-a**3n)>0n);
}
// At r=23/25 the old direction-only test A(r)>=L deliberately passes.
const a=23n,b=25n;
assert((3n*a*a-b*b)**2n>a**4n*(4n*b*b-a*a)/(b*b));
assert((3n*a*a-b*b)**2n*b*b>a**4n*(4n*b*b-a*a));
console.log("trapezoid identities and direction-only separation passed");
