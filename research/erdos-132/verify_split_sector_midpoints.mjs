// Erdős #132: exact split-sector budget and a sharp midpoint fixture.
import assert from "node:assert/strict";
// At r=43/50: A=3047/4300; sin(2epsilon)=2A^2-1.
const u=3047n,v=4300n,z=2n*u*u-v*v;
assert(z>0n&&235n*z<v*v);
// (26/43)/cos(epsilon)^2 <= (26/43)/(1-1/(2*235^2)) < .605.
const d=2n*235n**2n;
assert(26n*d*200n<121n*43n*(d-1n));
// Inner distance 13: a common top endpoint, bottoms at separation 10.
// Midpoint spread attains half the same-side spread.
const top=[0,12], left=[-5,0], right=[5,0];
const d2=([x,y],[u,v])=>(x-u)**2+(y-v)**2;
assert.equal(d2(top,left),169);assert.equal(d2(top,right),169);
const doubledMid=x=>[top[0]+x[0],top[1]+x[1]];
assert.equal(d2(doubledMid(left),doubledMid(right)),d2(left,right));
console.log("orthogonal split-sector bounds and sharp midpoint fixture passed");
