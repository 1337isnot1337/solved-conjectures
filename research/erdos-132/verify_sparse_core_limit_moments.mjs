// Erdős #132: exact regression for the pinned-distance moment and acute-cap lemmas.
import assert from "node:assert/strict";
const R=2n;
const terms=[[0,1,1,1n],[0,0,0,R*R],[-1,1,0,-R],[1,0,1,-R]];
const key=(t,p,q)=>[t,p,q].join(",");
const choose=(n,k)=>{let b=1n;for(let i=1;i<=k;i++)b=b*BigInt(n+1-i)/BigInt(i);return b};
let P=new Map([[key(0,0,0),1n]]);
for(let m=1;m<=18;m++){
  const next=new Map;
  for(const [index,v] of P){
    const [t,p,q]=index.split(",").map(Number);
    for(const [u,i,j,w] of terms){
      const id=key(t+u,p+i,q+j);
      next.set(id,(next.get(id)??0n)+v*w);
    }
  }
  P=next;
  for(let l=1;l<=m;l++){
    assert.equal(P.get(key(-l,m,m-l)),choose(m,l)*(-R)**BigInt(l));
    for(const [index,value] of P){
      const [t,p,q]=index.split(",").map(Number);
      if(t===-l&&value!==0n)assert(p-q===l&&q<=m-l);
    }
  }
}
// Strict outward normals in an acute cone imply an ordered acute chord cone.
const V=Array.from({length:16},(_,i)=>[100*i,i*i]), N=V.map((_,i)=>[2*i,-100]);
const dot=([x,y],[u,v])=>x*u+y*v, sub=([x,y],[u,v])=>[x-u,y-v];
for(let i=0;i<V.length;i++)for(let j=0;j<V.length;j++)if(i!==j)
  assert(dot(N[i],sub(V[j],V[i]))<0);
for(let i=0;i+1<V.length;i++)for(let j=i+1;j+1<V.length;j++)
  assert(dot(sub(V[j+1],V[i]),sub(V[j+1],V[i]))>dot(sub(V[j],V[i]),sub(V[j],V[i])));
console.log("pinned moment triangularity and monotone acute cap checks passed");
