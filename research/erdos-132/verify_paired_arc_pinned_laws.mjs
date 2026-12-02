// Erdős #132: modular phase-orbit and two-center reflection fixtures.
import assert from "node:assert/strict";
const gcd=(a,b)=>b===0?a:gcd(b,a%b);
for(let m=2;m<=80;m++)for(let a=1;a<m;a++)if(gcd(a,m)===1){
  const H=new Set(Array.from({length:m},(_,k)=>(2*k*a)%m));
  const U=new Set([...H,...Array.from(H,k=>(k+a)%m)]);
  assert.equal(U.size,m);
  for(let j=1;j<=3*m;j++){
    const terms=[0,j*a%m,2*j*a%m];
    if(new Set(terms).size<=2)assert.equal(2*j*a%m,0);
  }
}
const A=[[-3,0],[3,0]], C=[[-4,-5],[-4,5],[4,-5],[4,5]];
const d2=([x,y],[u,v])=>(x-u)**2+(y-v)**2;
for(const p of C)assert.deepEqual(A.map(a=>d2(a,p)).sort((x,y)=>x-y),[26,74]);
for(const p of C)assert.equal(C.filter(q=>d2(p,q)===164).length,1);
console.log("pin phase orbits and exact rectangle fixtures passed");
