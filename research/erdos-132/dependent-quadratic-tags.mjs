// Erdős #132: exact overlapping quadratic field tags in a rank-three square-class group.
import assert from "node:assert/strict";
const primes=[2n,5n,13n],A=[[5n,0n],[4n,3n],[3n,4n],[0n,5n],[-3n,4n],[-4n,3n],[-5n,0n],[-4n,-3n],[-3n,-4n],[0n,-5n],[3n,-4n],[4n,-3n]];
const mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u];
function data(k) {
  let d=1n,g=[1n,0n];
  for(let i=0;i<3;i++)if(k&(1<<i)) {
    d*=primes[i];g=mul(g,[[1n,1n],[2n,1n],[3n,2n]][i]);
  }
  return {d,g};
}
const scale=Array.from({length:7},(_,i)=>data(i+1).d).reduce((s,d)=>s*d*(d+1n),1n);
function point(k,a,mode){
  const {d,g}=data(k),pure=mode!=="generic"&&(mode==="pure"||k%2===0);
  const base=mode==="pure"?0n:BigInt(k%3);
  const [x,y]=pure?[0n,0n]:mul(a,[(1n-d)*scale/(d+1n),0n]);
  const [v,w]=mul(a,pure?g.map(t=>t*scale/d):[0n,2n*scale/(d+1n)]);
  return [[0,x+base*scale,y],[k,v+BigInt(k)*scale,w]];
}
function diff(P,Q){
  const v=new Map(),h=new Map();
  for(const [l,s] of [[P,1n],[Q,-1n]])for(const [k,x,y] of l){
    const [a,b]=v.get(k)??[0n,0n];v.set(k,[a+s*x,b+s*y]);
  }
  for(const [k,[a,b]] of v)for(const [l,[x,y]] of v) h.set(k^l,(h.get(k^l)??0n)+data(k&l).d*(a*x+b*y));
  return [...h].filter(([,x])=>x!==0n).sort(([k],[l])=>k-l);
}
let cases=0,edges=0,mixedEdges=0,twoTagEdges=0;
for(const mode of ["generic","hybrid","pure"])for(let T=3;T<=7;T++)for(const m of [4,6,9,12]){
  const labels=new Map();
  for(let i=1;i<=T;i++)for(let j=i+1;j<=T;j++){
    let mixed=0,double=0;
    const good=mode==="generic"||(mode==="hybrid"&&(i%2||j%2||i%3!==j%3));
    for(const a of A.slice(0,m))for(const b of A.slice(0,m)){
      const d=diff(point(i,a,mode),point(j,b,mode));edges++;
      if(!d.some(([s])=>s===(i^j)))continue;
      mixed++;mixedEdges++;
      const key=d.join(";"),e=labels.get(key)??{tags:new Set(),pairs:new Set()};
      e.tags.add(i^j);
      if(d.filter(([s])=>s!==0).length>=2){double++;twoTagEdges++;e.pairs.add(i+","+j);}
      labels.set(key,e);
    }
    assert(mixed>=m*(m-3));
    if(good)assert(double>=m*(m-6));
    if(mode==="pure")assert(double===0);
  }
  for(const {tags,pairs} of labels.values())assert(tags.size<=3&&pairs.size<=3);
  cases++;
}
console.log({cases,edges,mixedEdges,twoTagEdges});
