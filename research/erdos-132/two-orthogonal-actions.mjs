// Erdős #132: exact degree check for two fixed orthogonal actions.
import assert from "node:assert/strict";
const D=([a,b],[c,d])=>a*c+b*d;
const sub=([a,b],[c,d])=>[a-c,b-d];
function pt(axis,a,b){
  if(!axis)return [[a,b],[0,0]];
  const [x,y]=axis;
  return [[x*a,y*a],[-y*b,x*b]];
}
function sq([a,b],[c,d]){
  const x=sub(a,c),y=sub(b,d);
  return [D(x,x)+2*D(y,y),2*D(x,y)];
}
let cases=0,edges=0,moved=0,maxDegree=0;
const types=[[null,[1,0]],[[1,0],[0,1]],[[1,0],[3,4]],[[3,4],[4,3]]];
for(const [A,B] of types)for(let m=2;m<=6;m++)for(let tweak=0;tweak<5;tweak++){
  const P=[];
  for(let i=-m;i<=m;i++)for(let j=-m;j<=m;j++){
    if(i===0&&j===0)continue;
    P.push(pt(A,i,j+tweak+10));
    P.push(pt(B,i+2*m+1,j+tweak+10));
  }
  assert(new Set(P.map(p=>p.flat().join(","))).size===P.length);
  const f=new Map();
  for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++){
    const d=sq(P[i],P[j]);edges++;
    if(!d[1])continue;
    assert((i^j)&1);
    moved++;
    const s=d.join(","),h=f.get(s)??new Map();
    for(const t of [i,j]){
      const v=(h.get(t)??0)+1;
      assert(v<=2);maxDegree=Math.max(v,maxDegree);h.set(t,v);
    }
    f.set(s,h);
  }
  cases++;
}
console.log({cases,edges,moved,maxDegree});
