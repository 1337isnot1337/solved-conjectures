// Erdős dot 2. Exact diagnostics for the Erdős #132 separated-cluster lemma.
// Run: node 132-separated-cluster-amplification.mjs
import assert from 'node:assert/strict';

const sub=(a,b)=>[a[0]-b[0],a[1]-b[1]];
const sq=([x,y],d)=>x*x+d*y*y;
const scale=(t,[x,y])=>[t*x,t*y];
const add=([x,y],[u,v])=>[x+u,y+v];
const det=([x,y],[u,v])=>x*v-y*u;
const inc=(m,k)=>m.set(k,(m.get(k)||0)+1);

let seed=32;
const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;};
const big=x=>BigInt(x);
const grid=Array.from({length:16},(_,i)=>[big(i%4),big(i>>2)]);
const T=1048576n;
let models=0,allPairs=0,shellPairs=0,triples=0,mergers=0,diameterTies=0,rareLabels=0;
function verify(C,A,d){
  const k=C.length,m=A[0].length,n=k*m;
  const sizes=new Set(A.map(s=>s.length));assert.equal(sizes.size,1);
  const centers=[];
  for(let i=0;i<k;i++)for(let j=0;j<i;j++){
    const c=sub(C[i],C[j]);centers.push([i,j,c,sq(c,d)]);
  }
  const D=centers.reduce((a,e)=>e[3]>a?e[3]:a,0n);
  const H=centers.filter(e=>e[3]===D);
  assert.ok(H.length<=k);
  diameterTies+=+(H.length>1);
  let smallMax=0n,topMin=null,topMax=0n;
  const W=A.flatMap((p,i)=>p.map(x=>[i,add(x,scale(T,C[i]))]));
  const frequencies=new Map(), shell=new Map();
  for(let a=0;a<n;a++)for(let b=0;b<a;b++){
    const [i,p]=W[a],[j,q]=W[b],l=sq(sub(p,q),d);
    assert.ok(l>0n);
    inc(frequencies,l);allPairs++;
    if(sq(sub(C[i],C[j]),d)===D){
      inc(shell,l);shellPairs++;
      if(topMin===null||l<topMin)topMin=l;
      if(l>topMax)topMax=l;
    }else if(l>smallMax)smallMax=l;
  }
  assert.ok(topMin>smallMax);
  assert.equal([...shell.values()].reduce((a,b)=>a+b,0),H.length*m*m);
  const [i,j,c]=H[0],v=scale(T,c), w2=sq(v,d);
  const P=[...new Map(A[i].flatMap(p=>A[j].map(q=>{
    const x=sub(p,q);return [x.join(','),x];
  }))).values()];
  assert.ok(P.length>=3*m-3);
  const count=new Map();
  for(const w of P)inc(count,sq(add(v,w),d));
  // Euclidean cross^2 in metric diag(1,d) equals d times coordinate cross^2.
  if(models%4===0)for(let a=0;a<P.length;a++)for(let b=0;b<a;b++)for(let z=0;z<b;z++){
    const x=sub(P[a],P[z]),y=sub(P[b],P[z]),cross=det(x,y);
    if(cross===0n)continue;
    assert.ok(4n*d*cross*cross*w2>sq(x,d)*sq(y,d)*sq(sub(x,y),d));
    triples++;
  }
  for(const x of count.values()){assert.ok(x<=2);mergers+=+(x===2);}
  assert.ok(count.size>=Math.ceil((3*m-3)/2));
  const observed=[...shell.entries()].filter(([l,c])=>l!==topMax&&c<=n).length;
  assert.ok(observed>=count.size-Math.floor(H.length*m*m/(n+1))-1);
  assert.ok(observed>=Math.ceil((3*m-3)/2)-m);
  for(const [l,c] of shell)assert.equal(frequencies.get(l),c);
  rareLabels+=observed;models++;
}
const equilateral=[[0n,0n],[2n,0n],[1n,1n]];
const square=[[0n,0n],[0n,3n],[3n,0n],[3n,3n]];
const strip=[[0n,0n],[1n,0n],[2n,0n],[0n,1n],[1n,1n],[2n,1n]];
// A forced two-vector merger: vertical center link, horizontal reflection.
verify([[0n,0n],[0n,5n]],[strip,strip],1n);
for(let t=0;t<420;t++){
  const d=t%3===0?3n:1n, m=5+(t%5);
  const C=d===3n?equilateral:t%3===1?square:grid.filter((_,i)=>i===0||i===15||rnd(5)===0);
  const A=C.map((_,i)=>{
    if(t%2===0){
      const P=grid.filter((_,j)=>j===0||j===1||j===4||rnd(4)===0);
      for(const p of grid)if(P.length<m&&!P.includes(p))P.push(p);
      return P.slice(0,m);
    }
    const P=grid.slice(0,m),x=i%2?1n:-1n,y=i%3?1n:-1n;
    return P.map(([u,v])=>[u*x,v*y]);
  });
  verify(C,A,d);
}
assert.ok(mergers>0&&diameterTies>0&&triples>0);
console.log(JSON.stringify({models,allPairs,shellPairs,triples,mergers,diameterTies,rareLabels}));
