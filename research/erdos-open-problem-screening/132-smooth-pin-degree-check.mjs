// Erdős 132: exact normalized-circle trace and norm checks.
import assert from 'node:assert/strict';
const gmul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const pow=(z,n)=>{let w=[1n,0n];for(let i=0;i<n;i++)w=gmul(w,z);return w;};
const N=([a,b])=>a*a+b*b;
const dot=([a,b],[c,d])=>a*c+b*d;
const sub=([a,b],[c,d])=>[a-c,b-d];
const units=[[1n,0n],[0n,1n],[-1n,0n],[0n,-1n]];
let pinPairs=0,circles=0;
for(let h=1;h<=24;h++)for(let j=0;j<=7;j++){
  const r=5n**BigInt(h)*2n**BigInt(j), M=r*r, P=[];
  for(let k=0;k<=2*h;k++)for(const u of units){
    const p=gmul(gmul(u,pow([2n,1n],k)),pow([2n,-1n],2*h-k))
      .map(a=>a*2n**BigInt(j));
    assert.equal(N(p),M);
    P.push(p);
  }
  assert.equal(new Set(P.map(String)).size,4*(2*h+1));
  const a=P[0], ac=[a[0],-a[1]];
  for(const b of P){
    const z=gmul(b,ac);
    assert.equal(2n*z[0],2n*M-N(sub(a,b)));
    assert.equal(N(z),M*M);
    for(const c of P){
      const w=gmul(c,ac);
      assert.equal(dot(z,w),M*dot(b,c));
      pinPairs++;
    }
  }
  circles++;
}
console.log({circles,pinPairs});
