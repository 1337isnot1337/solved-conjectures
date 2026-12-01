// Erdős #132: test large-prime signatures of reduced distance denominators.
// Run: node 132-denominator-signatures-check.mjs
import assert from 'node:assert/strict';
const V=(a,b)=>[BigInt(a),BigInt(b)];
const sub=([a,b],[c,d])=>[a-c,b-d];
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c-b*d];
const norm=([a,b])=>a*a-a*b+b*b;
const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
function primePowers(n){
  const entries=[];
  for(let p=2n;p*p<=n;p++){
    let q=1n;
    while(n%p===0n){n/=p;q*=p;}
    if(q>1n)entries.push([p,q]);
  }
  if(n>1n)entries.push([n,n]);
  return entries;
}
function ppow(n,p){let q=1n;while(n%p===0n){n/=p;q*=p;}return q;}
const b7=V(3,1), b13=V(4,1), b19=V(5,2);
const examples=[
  V(5,0),V(1,-1),b7,V(7,0),mul(b7,b7),
  mul(V(5,0),b7),mul(b7,mul(b13,b19)),
  mul(V(7,0),mul(b7,b13)),mul(V(1,-1),mul(b13,b19)),
];
let pairs=0,losses=0,lossless=0;
for(const L of [4,13,40]) for(const b of examples) for(const a of [V(1,0),V(0,1)]){
  const H=norm(b), ps=primePowers(H);
  const lost=new Map(ps.map(([p])=>[p,0]));
  for(let i=-L;i<=L;i++)for(let j=-L;j<=L;j++){
    const M=norm(sub(a,mul(b,V(i,j))));
    assert.ok(M>0n);
    const d=H/gcd(H,M);
    for(const [p,P] of ps){
      const loss=pdiv(d,p,P);
      assert.equal(loss,M%p===0n);
      if(loss){
        assert.equal(p%3n,1n);
        assert.ok(b.some(t=>t%p!==0n));
        lost.set(p,lost.get(p)+1);
        losses++;
      }else{lossless++;}
    }
    pairs++;
  }
  const width=2n*BigInt(L)+1n;
  for(const [p,k] of lost)
    assert.ok(BigInt(k)<=width*((width+p-1n)/p));
}
function pdiv(d,p,P){return ppow(d,p)<P;}
assert.ok(losses>0&&lossless>0);
console.log({pairs,losses,lossless});
