// Erdős #132: deterministic exact checks of circle-chord budgets with a noncompact rational remainder.
// Coefficient points lie on x^2+3y^2=1 and are represented on a common integer grid.
// Masses are integer numerators over a common denominator N.
import assert from 'node:assert/strict';
const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
const rationals=Array.from({length:68},(_,i)=>{
  const t=BigInt(i),d=1n+3n*t*t;
  return [1n-3n*t*t,2n*t,d];
});
const Q=rationals.reduce((r,[,,d])=>r/gcd(r,d)*d,2n);
const P=[[Q,0n],[Q/2n,Q/2n],[Q/2n,-Q/2n],...rationals.slice(1).map(([x,y,d])=>[x*(Q/d),y*(Q/d)])];
const d2=(i,j)=>{const [x,y]=P[i],[u,v]=P[j];return (x-u)**2n+3n*(y-v)**2n;};
const R=Q*Q;
const N=10000;
const cut=(n,r)=>Array.from({length:r},(_,j)=>Math.floor(n/r)+(j<n%r?1:0));
let tests=0,edges=0;
const branches=[0,0,0,0,0];
function check(s,t,w){
  assert.ok(t<N && s<=t && 2*s*N+t*t>N*N);
  const k=N-t;
  assert.equal(w.reduce((a,b)=>a+b),k);
  const a=Math.max(...w),i=w.indexOf(a);
  const colors=new Map();
  for(let x=0;x<w.length;x++)if(w[x])for(let y=0;y<x;y++)if(w[y]){
    const d=d2(x,y);
    colors.set(d,(colors.get(d)??0)+w[x]*w[y]);
    edges++;
  }
  let type=0,j=-1,d=R,palette2=Math.max(a,s)+2*Math.min(a,s);
  if(t>=N/2){
    j=w.findIndex((b,r)=>r!==i&&b>0&&d2(i,r)!==R);
    if(j>=0){type=1;d=d2(i,j);palette2=a+2*w[j];}
    else{
      type=2;
      assert.ok(3*a>=k && (colors.get(R)??0)===a*(k-a));
      palette2=Math.max(a,s)+3*Math.min(a,s);
    }
  } else if(a<N/8){
    type=3;
    j=w.findIndex((b,r)=>r!==i&&10*b>=a&&d2(i,r)!==R);
    if(j<0){
      type=4;
      j=w.findIndex((b,r)=>b>0&&r!==i&&d2(i,r)!==R&&d2(i,r)!==3n*R);
      assert.ok(j>=0);
    }
    d=d2(i,j);
    palette2=a+2*w[j];
  }
  let budget=colors.get(d)??0;
  if(d===R)budget+=t*k;
  if(type===4)assert.ok(5*budget<=a*k);
  assert.ok(N*palette2>2*budget);
  tests++;branches[type]++;
}
for(let t=4143;t<=9900;t+=31){
  const s=Math.floor((N*N-t*t)/(2*N))+1,k=N-t;
  check(s,t,[k]);
  check(s,t,cut(k,3));
  check(s,t,cut(k,13));
  check(s,t,cut(k,68));
  if(t<N/2)check(s,t,[1100,1100,1100,...cut(k-3300,65)]);
}
assert.ok(branches.every(Boolean));
console.log(JSON.stringify({tests,edges,branches}));
