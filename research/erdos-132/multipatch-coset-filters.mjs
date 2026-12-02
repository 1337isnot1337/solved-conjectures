// Erdős #132: exact distance and coefficient filters between base-field cosets.
import assert from "node:assert/strict";
const prod=[1,2,3,6,5,10,15,30];
const shifts=[
 [[1,1,0],[2,1,0]], // radical tag 3 generated in the square, not in the shift
 [[1,1,0],[2,0,1]], // the potential mixed coefficient instead vanishes
 [[1,2,1],[2,1,-1],[3,1,0]],
 [[3,2,0],[4,1,0]], [[7,1,0]]
];
function coeff(w,x,y) {
  const a=[[0,x,y],...w],c=Array(8).fill(0);
  for(const [k,u,v] of a)for(const [l,s,t] of a)c[k^l]+=prod[k&l]*(u*s+v*t);
  return c;
}
let cases=0,edges=0,pureEdges=0,maxDeltas=0,constantCoeffPairs=0;
for(const w of shifts)for(let r=1;r<=5;r++){
  const pts=[];for(let x=-r;x<=r;x++)for(let y=-r;y<=r;y++)pts.push([x,y]);
  const F=new Map(),support=new Set(w.map(([k])=>k)),square=coeff(w,0,0);
  const seen=Array.from({length:8},()=>new Set());
  for(const [x,y] of pts)for(const [s,t] of pts){
    const a=x-s,b=y-t,c=coeff(w,a,b),sig=c.join(",");
    const h=F.get(sig)??{count:0,deltas:new Set()};
    h.count++;h.deltas.add(a+","+b);F.set(sig,h);
    const tags=c.map((v,k)=>k&&v?k:0).filter(Boolean);
    if(tags.length===1){const k=tags[0];pureEdges++;seen[k].add(c[k]);if(!support.has(k))assert(c[k]===square[k]);}
    edges++;
  }
  for(const q of F.values()){
    assert(q.deltas.size<=2&&q.count<=2*pts.length);
    maxDeltas=Math.max(maxDeltas,q.deltas.size);
  }
  for(let k=1;k<8;k++)if(!support.has(k)){
    assert(seen[k].size<=(square[k]!==0?1:0));
    if(seen[k].size)constantCoeffPairs++;
  }
  cases++;
}
assert(constantCoeffPairs>0);
console.log({cases,edges,pureEdges,maxDeltas,constantCoeffPairs});
