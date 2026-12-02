// Erdős #132: exact threshold and antipodal midpoint variance checks.
import assert from "node:assert/strict";
// A(r)<1/sqrt(2) iff 3r^2-1 < sqrt(2)r for r>=1/sqrt(3).
const test=(u,v)=>{const z=3n*u*u-v*v;assert(z>0n);return z*z-2n*u*u*v*v};
assert(test(859n,1000n)<0n&&test(860n,1000n)>0n);
assert(test(85n,100n)<0n);
assert(4n*86n**2n<3n*100n**2n); // the entire threshold lies below sqrt(3)/2
const d2=([x,y],[u,v])=>(x-u)**2+(y-v)**2;
const A=[0,0],B=[0,1],U=[5,0],V=[4,3],rho=5;
const p=[1,-1].flatMap(i=>[1,-1].map(j=>d2(A.map((x,k)=>x+i*U[k]),B.map((x,k)=>x+j*V[k]))));
assert(Math.max(...p)<=4*rho*rho);
assert(d2(A,B)<=2*rho*rho-2*(U[0]*V[0]+U[1]*V[1]));
console.log("projective moment threshold and antipodal center constraint passed");
