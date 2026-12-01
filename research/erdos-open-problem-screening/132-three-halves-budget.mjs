// Erdős #132: deterministic exact checks of three-halves compact-core shell budgets, including two radii.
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
let cases=0, pairCases=0, branches=[0,0,0,0,0,0];
const cut3=(n,r)=>Array.from({length:r},(_,j)=>Math.floor(n/r)+(j<n%r?1:0));
function gain(s,t,w){
  const k=N-t;assert.ok(s<=t && t*t+3*s*N>N*N && t<N);
  assert.equal(w.reduce((x,y)=>x+y),k);
  const a=Math.max(...w),i=w.indexOf(a),col=new Map();
  for(let x=0;x<w.length;x++)if(w[x])for(let y=0;y<x;y++)if(w[y]){
    const d=d2(x,y); col.set(d,(col.get(d)??0)+w[x]*w[y]);
  }
  let d=R,H=Math.max(a,s)+3*Math.min(a,s),type=0;
  if(t>=N/2){
    const j=w.findIndex((b,r)=>r!==i&&b>0&&d2(i,r)!==R);
    if(j>=0){d=d2(i,j);H=a+2*w[j];type=1;}
    else {assert.equal(col.get(R)??0,a*(k-a));type=2;}
  } else if(a*7<N){
    let j=w.findIndex((b,r)=>r!==i&&4*b>=a&&d2(i,r)!==R);
    type=3;
    if(j<0){
      j=w.findIndex((b,r)=>b>0&&r!==i&&d2(i,r)!==R&&d2(i,r)!==3n*R);
      assert.ok(j>=0);type=4;
    }
    d=d2(i,j);H=a+2*w[j];
  }
  const budget=(col.get(d)??0)+(d===R?t*k:0);
  assert.ok(H*N>2*budget);
  cases++;branches[type]++;
}
function double(s,t,A,B,g){
  const k=N-t,a=Math.max(...A),b=Math.max(...B);
  const core=A.reduce((x,y)=>x+y)+B.reduce((x,y)=>x+y);
  assert.equal(core,k);
  assert.ok(a>0&&b>0);
  const p=[...A.map((m,j)=>({m,z:P[j]})),...B.map((m,j)=>({m,z:P[j].map(x=>x*BigInt(g))}))];
  let pairs=0;
  for(let i=0;i<p.length;i++)for(let j=0;j<i;j++){
    const dx=p[i].z[0]-p[j].z[0],dy=p[i].z[1]-p[j].z[1],d=dx*dx+3n*dy*dy;
    if(d===R||d===BigInt(g*g)*R)pairs+=p[i].m*p[j].m;
    pairCases++;
  }
  assert.ok(pairs<=2*(a+b)*k);
  let H;
  const star=t*k;
  if(Math.max(a,b)>s)H=Math.max(a,b)+3*s;
  else H=2*s+3*(a+b);
  assert.ok(H*N>2*(star+pairs));
  cases++;branches[5]++;
}
for(let s=2501;s<5400;s+=49){
  for(let t=s;t<9500;t+=149){
    if(t*t+3*s*N<=N*N)continue;
    const k=N-t;
    gain(s,t,[k]);
    gain(s,t,cut3(k,3));
    gain(s,t,cut3(k,17));
    if(k>3333)gain(s,t,[1050,1050,1050,...cut3(k-3150,65)]);
    const a=Math.floor(k/3),b=k-a;
    for(const g of [2,3])double(s,t,cut3(a,5),cut3(b,7),g);
  }
}
assert.ok(branches.every(Boolean));
console.log(JSON.stringify({cases,pairCases,branches}));
