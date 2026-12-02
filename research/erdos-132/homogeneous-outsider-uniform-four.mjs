// Erdős #132: exact uniform outsider cap and nonbase extremizer.
import assert from "node:assert/strict";
const primes=[2,5,13,17];
function norm(k){return primes.reduce((d,p,j)=>d*((k>>j)&1?p:1),1);}
function key(P,Q){
  const a=new Map(),h=new Map();
  for(const [list,s] of [[P,1],[Q,-1]])for(const [k,x,y] of list){
    const [u,v]=a.get(k)??[0,0];a.set(k,[u+s*x,v+s*y]);
  }
  for(const [k,[x,y]] of a)for(const [l,[u,v]] of a){
    const t=k^l;h.set(t,(h.get(t)??0)+norm(k&l)*(x*u+y*v));
  }
  return [...h].filter(([,x])=>x!==0).sort(([k],[l])=>k-l).join(";");
}
let evaluations=0,screens=0,maxOutside=0,maxInside=0,attains=0;
for(let T=2;T<=8;T++)for(let range=1;range<=3;range++){
  const Q=[[[0,0,0]]];
  for(let k=0;k<T;k++)for(let x=-range;x<=range;x++)for(let y=-range;y<=range;y++)if(x||y)Q.push([[k,x,y]]);
  for(let i=0;i<T;i++)for(let j=i+1;j<T;j++)for(let f=0;f<4;f++){
    const P=[[i,1,f%2],[j,f-2,1]];
    if(f===3)P.push([8,1,-1]); // outside the chosen rank-three field.
    const S=new Set(P.map(([k])=>k)),out=f===3;
    const hits=new Map();
    for(const q of Q){
      const k=key(P,q);evaluations++;
      const [a,x,y]=q[0],inSupport=(x||y)&&S.has(a);
      const v=hits.get(k)??{all:0,miss:0,byClass:new Map()};
      v.all++;
      if(inSupport)v.byClass.set(a,(v.byClass.get(a)??0)+1);else v.miss++;
      hits.set(k,v);
    }
    for(const v of hits.values()){
      if(out){assert(v.all<=2);maxOutside=Math.max(maxOutside,v.all);}
      else{
        assert(v.miss<=2 && [...v.byClass.values()].every(x=>x<=2));
        assert(v.all<=4);maxInside=Math.max(maxInside,v.all);
        if(v.all===maxInside&&v.miss===2&&v.byClass.size===2)attains++;
      }
    }
    screens++;
  }
}
// Explicit extremizer over Q(sqrt(2),sqrt(3)).
const opposite=[[1,11,3],[1,-9,3],[2,3,9],[2,3,-7]];
primes[1]=3;
const pivot=[[1,1,0],[2,0,1]];
for(const q of opposite)assert(key(pivot,[q])==="0,221;3,-6");
console.log({evaluations,screens,maxOutside,maxInside,extremizerDegree:opposite.length});
