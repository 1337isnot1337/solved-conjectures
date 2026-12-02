// Erdős #132: nonbase labels for pure square-class point sets (exact).
import assert from "node:assert/strict";
const primes=[2,5,13,17];
function norm(k){let d=1;for(let j=0;j<primes.length;j++)if(k&(1<<j))d*=primes[j];return d;}
const circle=[[5,0],[4,3],[3,4],[0,5],[-3,4],[-4,3],[-5,0],[-4,-3],[-3,-4],[0,-5],[3,-4],[4,-3]];
let cases=0,edges=0,nonbaseEdges=0,orthogonal=0,maxDegree=0;
for(let T=2;T<=12;T++)for(let m=5;m<=12;m++)for(let variant=0;variant<4;variant++){
  const points=[];
  for(let k=0;k<T;k++)for(let j=0;j<m;j++){
    const [x,y]=circle[j];
    points.push([k,x+(variant===1?k:0),y+(variant===2?k*k%7:0)]);
    if(variant===3)points.push([k,2*x,2*y]);
  }
  const labels=new Map();
  for(let i=0;i<points.length;i++)for(let j=i+1;j<points.length;j++){
    const [k,x,y]=points[i],[l,a,b]=points[j];
    edges++;
    if(k===l)continue;
    const h=-2*norm(k&l)*(x*a+y*b);
    if(h===0){orthogonal++;continue;}
    nonbaseEdges++;
    const key=[k^l,norm(k)*(x*x+y*y)+norm(l)*(a*a+b*b),h].join(",");
    const s=labels.get(key)??{deg:new Map(),n:0};
    for(const v of [i,j]){const d=(s.deg.get(v)??0)+1;s.deg.set(v,d);assert(d<=2);maxDegree=Math.max(d,maxDegree);}
    s.n++;
    labels.set(key,s);
  }
  assert(labels.size>=2);
  for(const s of labels.values())assert(s.n<=points.length);
  cases++;
}
console.log({cases,edges,nonbaseEdges,orthogonal,maxDegree});
