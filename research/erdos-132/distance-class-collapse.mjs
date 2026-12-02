// Erdős #132: exact collision-cluster and collinear specialization tests.
import assert from "node:assert/strict";
const gram=(a,b,c,d)=>[a*a+c*c,2*(a*b+c*d),b*b+d*d].join(",");
function check(P,mode){
  const n=P.length,E=[],count=new Map(),spec=new Map();
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    const [a,b,c,d]=P[i].map((x,k)=>x-P[j][k]),g=gram(a,b,c,d);
    const at0=a*a+c*c,atT=(a+17*b)**2+(c+17*d)**2;
    E.push({g,at0,atT});count.set(g,(count.get(g)??0)+1);
    spec.set(at0,(spec.get(at0)??0)+1);
  }
  if(mode==="collapse"){
    const z=E.filter(e=>e.at0===0);
    assert(z.length>0);
    const f=z.reduce((a,b)=>a.atT>b.atT?a:b);
    assert(f.atT>0&&count.get(f.g)<=n);
    assert(E.every(e=>e.g!==f.g||e.at0===0));
  }else{
    assert(!spec.has(0));
    const sorted=[...spec.keys()].sort((a,b)=>b-a);
    assert(sorted.length>=2&&spec.get(sorted[1])<=2);
    for(const e of E)if(e.at0===sorted[1])assert(count.get(e.g)<=2);
  }
  return E.length;
}
let grids=0,edges=0;
for(let n=5;n<=27;n++)for(let k=1;k<=24;k++){
  const collapse=Array.from({length:n},(_,j)=>[j%4,j,j%3,(j*j+k*j)%13]);
  collapse[1][0]=collapse[0][0];collapse[1][2]=collapse[0][2];
  const collinear=Array.from({length:n},(_,j)=>[j*j+j, (j*j+k)%17,0,(j*k)%11]);
  edges+=check(collapse,"collapse")+check(collinear,"line");grids+=2;
}
console.log({grids,edges});
