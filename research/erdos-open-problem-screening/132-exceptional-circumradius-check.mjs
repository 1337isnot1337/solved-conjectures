// Erdős 132: exact circumradius identities for the closest cyclic triple.
import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):a;
const N=([a,b])=>a*a+b*b;
const diff=([a,b],[c,d])=>[a-c,b-d];
const det=([a,b],[c,d])=>a*d-b*c;
const family=[];
for(let s=1n;s<=42n;s++){
  // Rational points from slopes s/43. Clearing by a shared denominator
  // makes every chord square integral in this diagnostic.
  family.push([43n*43n-s*s,86n*s,43n*43n+s*s]);
}
const M=family.reduce((a,t)=>a*t[2]/gcd(a,t[2]),1n);
const P=family.map(([a,b,d])=>[M/d*a,M/d*b]);
let triples=0;
for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++)
  for(let k=j+1;k<P.length;k++){
    const u=diff(P[j],P[i]),v=diff(P[k],P[i]);
    const a=N(u),b=N(v),c=N(diff(v,u));
    const G=4n*det(u,v)**2n;
    assert.ok(G>0n);
    assert.equal(G*M*M,a*b*c);
    assert.equal(2n*(a*b+a*c+b*c)-a*a-b*b-c*c,G);
    for(const t of [2n,3n,5n,7n,11n]){
      // A rational rescaling tests reduced numerator and denominator,
      // on those triples whose three chord squares stay integral.
      const d=t*t;
      if([a,b,c].some(v=>v%d))continue;
      const gn=gcd(M*M,d),A=M*M/gn,B=d/gn;
      assert.equal((G/(d*d))%B,0n);
      assert.equal(((a/d)*(b/d)*(c/d))%A,0n);
    }
    triples++;
  }
assert.ok(triples>10000);
let rationalTests=0;
for(const [a,b,c] of [[1n,1n,2n],[1n,4n,5n],[5n,5n,8n],[25n,29n,10n]]){
  const G=2n*(a*b+a*c+b*c)-a*a-b*b-c*c;
  assert.ok(G>0n);
  const g=gcd(a*b*c,G),A=a*b*c/g,B=G/g;
  assert.equal(G%B,0n);assert.equal(a*b*c%A,0n);
  if(B>1n)rationalTests++;
}
assert.ok(rationalTests>0);
console.log({triples,rationalTests});
