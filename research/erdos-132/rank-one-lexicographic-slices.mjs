// Erdős #132: exact lexicographic distance counts over a cubic-or-higher field.
import assert from "node:assert/strict";
const cmp=(a,b)=>b[0]-a[0]||b[1]-a[1]||b[2]-a[2];
function check(groups){
  const top=new Map(),local=[];
  let diameter=0;
  for(let i=0;i<groups.length;i++)for(let j=i+1;j<groups.length;j++){
    const [x,y,A]=groups[i],[z,w,B]=groups[j],v=x-z,h=y-w,C=v*v+h*h;
    diameter=Math.max(diameter,C);
    const m=new Map();
    for(const [p,q] of A)for(const [r,s] of B){
      const u=p-r,t=q-s,k=[C,2*(u*v+t*h),u*u+t*t].join(",");
      m.set(k,(m.get(k)??0)+1);top.set(k,(top.get(k)??0)+1);
    }
    const v2=[...m].map(([z,f])=>[z.split(",").map(Number),f]).sort(([a],[b])=>cmp(a,b));
    assert(v2[0][1]<=2);
    if(v2[1])assert(v2[1][1]<=4);
    local.push([C,v2]);
  }
  const d=local.filter(([C])=>C===diameter).length;
  const largest=[...top].map(([k,v])=>[k.split(",").map(Number),v]).sort(([a],[b])=>cmp(a,b));
  assert(largest[0][1]<=2*d);
  if(largest[1]&&largest[1][0][0]===diameter)assert(largest[1][1]<=4*d);
  return largest;
}
const g=[[-1,0],[0,0],[1,0],[0,1],[0,-1],[2,1],[-1,-1]];
let edges=0,cases=0;
for(let t=2;t<=7;t++)for(let k=0;k<75;k++){
  const groups=g.slice(0,t).map(([x,y],i)=>{
    const points=[];
    for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)if((23*a+13*b+7*i+17*k+100)%7<k%5+2)points.push([a,b]);
    return [x,y,points];
  });
  for(let i=0;i<t;i++)for(let j=0;j<i;j++)edges+=groups[i][2].length*groups[j][2].length;
  check(groups);cases++;
}
const A=[[0,-1],[0,0],[0,1]];
assert(check([[0,0,A],[1,0,A]])[1][1]===4);
console.log({cases,edges,sharpLocalSecond:true});
