// Erdős #132: exact mixed-label degrees after square-class coarsening.
import assert from "node:assert/strict";
const primes=[2,3,5,7];
const mp=k=>primes.reduce((a,p,j)=>a*((k>>j)&1?p:1),1);
const circ=[[5,0],[4,3],[3,4],[0,5],[-3,4],[-4,3],[-5,0],[-4,-3],[-3,-4],[0,-5]];
function d2(P,Q){
  const v=new Map(),h=Array(16).fill(0);
  for(const [L,s] of [[P,1],[Q,-1]])for(const [k,x,y] of L){
    const [a,b]=v.get(k)??[0,0];v.set(k,[a+s*x,b+s*y]);
  }
  for(const [k,[x,y]] of v)for(const [l,[a,b]] of v)h[k^l]+=mp(k&l)*(x*a+y*b);
  return h;
}
const parity=(x)=>{let b=0;for(;x;x>>=1)b^=x&1;return b;};
let screens=0,edges=0,moved=0,maxDegree=0;
for(let mask=1;mask<16;mask++)for(let m=5;m<=10;m++)for(let u=1;u<=6;u++){
  const H=Array.from({length:16},(_,k)=>k).filter(k=>!parity(k&mask));
  const tag=Array.from({length:16},(_,k)=>k).find(k=>parity(k&mask));
  const P=circ.slice(0,m).map(([x,y])=>[[tag,x,y]]);
  for(let j=1;j<=u;j++)P.push([[0,j,-j],[H[1+j%(H.length-1)],1,j]]);
  P.push([[0,0,0]]);
  const f=new Map(),pin=new Set();
  for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++){
    const d=d2(P[i],P[j]);edges++;
    if(!d.some((x,k)=>x&&parity(k&mask)))continue;
    moved++;const key=d.join(",");
    const a=f.get(key)??new Map();
    for(const id of [i,j]){
      const z=(a.get(id)??0)+1;
      assert(z<=2);maxDegree=Math.max(maxDegree,z);a.set(id,z);
    }
    f.set(key,a);
    if(i<m&&j===m)pin.add(key);
  }
  assert(pin.size>=2);screens++;
}
const x=[[0,1,0]],y=[[1,3,4]],z=[[1,3,-4]];
assert(d2(x,y).join(",")===d2(x,z).join(",")&&d2(x,y)[1]!==0);
console.log({screens,edges,moved,maxDegree,explicitDegreeTwo:true});
