// Erdős #132: integer fixture for external-pin contact on an inner r-forest.
import assert from "node:assert/strict";
const C=[[-40,0],[40,0]], R2=65**2, D2=80**2;
const d2=([x,y],[u,v])=>(x-u)**2+(y-v)**2;
const p=[-16,-33], A=[[-16,-32],[-24,-8],[-24,8],[-16,32]], X=[p,...A];
assert.equal(d2(...C),D2);
assert(X.every(x=>C.every(c=>d2(c,x)<=R2)));
assert(X.every(x=>X.every(y=>d2(x,y)<=R2)));
assert(A.every(x=>d2(x,C[1])===4160));
assert.deepEqual(A.filter(x=>X.some(y=>d2(x,y)===R2)),[A.at(-1)]);
// Both middle points are genuine contacts with the external pin, but neither
// is an endpoint of an internal r-edge, as the support lemma requires.
const h=X.flatMap((x,i)=>X.slice(i+1).filter(y=>d2(x,y)===R2)).length;
assert.equal(h,1);
console.log("external-pin angular-support check passed; 4 contacts, 1 r-active");
