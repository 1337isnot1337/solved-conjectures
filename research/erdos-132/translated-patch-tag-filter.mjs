// Erdős #132: exact tag filters for a translated base-field outsider patch.
import assert from "node:assert/strict";
const primes=[2,3,5,7];
const rad=k=>primes.reduce((x,p,j)=>x*((k>>j)&1?p:1),1);
function sq(P,Q){
  const v=new Map(),f=new Map();
  for(const [L,s] of [[P,1],[Q,-1]])for(const [k,x,y] of L){
    const [b,c]=v.get(k)??[0,0];v.set(k,[b+s*x,c+s*y]);
  }
  for(const [k,[x,y]] of v)for(const [j,[b,c]] of v)f.set(k^j,(f.get(k^j)??0)+rad(k&j)*(x*b+y*c));
  return [...f].filter(([,x])=>x!==0).sort(([k],[j])=>k-j);
}
const V=[[[1,1,0]],[[1,1,0],[2,0,1]],[[1,1,0],[2,0,1],[3,1,1]],[[1,1,0],[2,1,0],[3,0,1]]];
let cases=0,evaluations=0,eligible=0,rankTwoExcluded=0;
for(const v of V)for(let r=1;r<=4;r++){
  const S=new Set([0,...v.map(([k])=>k)]),triple=new Set();
  for(const i of S)for(const j of S)for(const k of S)triple.add(i^j^k);
  const xy=[];for(let x=-r;x<=r;x++)for(let y=-r;y<=r;y++)xy.push([x,y]);
  const counts=new Map();
  for(let i=0;i<xy.length;i++)for(let chi=0;chi<16;chi++)for(let j=0;j<xy.length;j++){
    const [x,y]=xy[j];if(!x&&!y)continue;
    const d=sq([[0,...xy[i]],...v],[[chi,x,y]]);evaluations++;
    const support=d.filter(([k])=>k!==0);
    if(support.length!==1||triple.has(support[0][0]))continue;
    eligible++;
    const tag=support[0][0],psi=tag^chi;
    assert(S.has(psi)&&!S.has(chi));
    for(const [k,a,b] of v)if(k!==psi)assert(a*x+b*y===0);
    if(v===V[2])throw Error("rank-two complement permits no neighbor");
    const key=d.join(";"),h=counts.get(key)??{p:new Map(),q:new Map()};
    for(const [M,k] of [[h.p,i],[h.q,chi+","+j]]){const m=(M.get(k)??0)+1;assert(m<=2);M.set(k,m);}
    counts.set(key,h);
  }
  if(v===V[2])rankTwoExcluded++;
  cases++;
}
assert(eligible>0);
console.log({cases,evaluations,eligible,rankTwoExcluded});
