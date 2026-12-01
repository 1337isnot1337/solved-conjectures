// Erdős #132: projection and real-conjugate diameter certificates.
// Exact integer and Q(sqrt(2)) arithmetic only.
// Run: node 132-projection-conjugation.mjs
import assert from 'node:assert/strict';

function labels1(P) {
  const map=new Map();
  let max=0;
  for(let i=0;i<P.length;i++) for(let j=0;j<i;j++) {
    const a=Math.abs(P[i][0]-P[j][0]),b=Math.abs(P[i][1]-P[j][1]);
    const d=a*a+b*b;
    max=Math.max(max,d);
    if(!map.has(d))map.set(d,{a,b,n:0,uniform:true});
    const f=map.get(d);
    if(f.a!==a||f.b!==b) f.uniform=false;
    f.n++;
  }
  return [max,map];
}
const G=Array.from({length:12},(_,i)=>[i%4,Math.floor(i/4)]);
let grids=0,cornerCases=0,midpointCases=0;
for(let mask=1;mask<1<<G.length;mask++) {
  const P=G.filter((_,i)=>mask>>i&1),N=P.length;
  if(N<3)continue;
  const [dia,L]=labels1(P);
  if(![...L.values()].every(x=>x.uniform))continue;
  grids++;
  const A=Math.max(...[...L.values()].map(x=>x.a)),B=Math.max(...[...L.values()].map(x=>x.b));
  const E=[...L.entries()].filter(([,v])=>v.a===A||v.b===B);
  assert.ok(E.every(([,v])=>v.n<=N));
  if(E.length>1||A===0||B===0) {
    assert.ok([...L].some(([d,v])=>d<dia&&v.n<=N));
    continue;
  }
  cornerCases++;
  const a=Math.max(...[...L.values()].filter(v=>v.a<A).map(v=>v.a));
  assert.ok(2*a>=A);
  if(2*a===A)midpointCases++;
  assert.ok([...L.values()].filter(v=>v.a===a).every(v=>v.n<=N-1));
  assert.ok([...L].some(([d,v])=>d<dia&&v.n<=N));
}
function sign(a,b) { // sign(a+b sqrt(2)); all inputs are exact small integers.
  if(!a)return Math.sign(b);
  if(!b||Math.sign(a)===Math.sign(b))return Math.sign(a);
  return Math.sign(a)*Math.sign(a*a-2*b*b);
}
const cmp=(x,y,s)=>sign(x[0]-y[0],s*(x[1]-y[1]));
function measure(P) {
  const L=new Map();
  for(let i=0;i<P.length;i++)for(let j=0;j<i;j++){
    let r=0,b=0;
    for(const t of [0,2]){
      const u=P[i][t]-P[j][t],v=P[i][t+1]-P[j][t+1];
      r+=u*u+2*v*v;b+=2*u*v;
    }
    const key=r+','+b;
    if(!L.has(key))L.set(key,{n:0,z:[r,b]});
    L.get(key).n++;
  }
  const values=[...L.values()];
  const plus=values.reduce((x,y)=>cmp(x.z,y.z,1)<0?y:x);
  const minus=values.reduce((x,y)=>cmp(x.z,y.z,-1)<0?y:x);
  if(plus!==minus) {
    assert.ok(plus.n<=P.length&&minus.n<=P.length);
    assert.ok(cmp(minus.z,plus.z,1)<0);
  }
  return [plus,minus];
}
let embeddings=0,switches=0;
let seed=314159265;
const next=()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return (seed>>>16)%17-8};
for(let i=0;i<1500;i++){
  const P=[],seen=new Set(),N=5+i%19;
  while(P.length<N){
    const p=[next(),next(),next(),next()],k=p.join(',');
    if(!seen.has(k)){seen.add(k);P.push(p)}
  }
  const [a,b]=measure(P);
  embeddings++;
  switches+=+(a!==b);
}
assert.ok(switches>0&&midpointCases>0);
console.log(JSON.stringify({grids,cornerCases,midpointCases,embeddings,switches}));
