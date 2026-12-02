// Erdős #132: kernel witnesses for simultaneous diameter impossibility.
import assert from "node:assert/strict";
const cross=([a,b,c],[x,y,z])=>[b*z-c*y,c*x-a*z,a*y-b*x];
const dot=(x,y)=>x.reduce((s,p,i)=>s+p*y[i],0);
const sub=(a,b)=>a.map((x,i)=>x-b[i]);
function norm(E,x){return dot(E[0],x)**2+dot(E[1],x)**2;}
function gram([a,b]){
  return [0,1,2].flatMap(i=>Array.from({length:3-i},(_,t)=>a[i]*a[i+t]+b[i]*b[i+t])).join(",");
}
let state=71,cases=0,witnesses=0,twoDiameters=0,edgeChecks=0;
const gen=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return ((state>>>8)%17)-8;};
for(let k=0;k<300;k++){
  const p=Array.from({length:5+k%8},()=>[[gen(),gen(),gen()],[gen(),gen(),gen()]]);
  const es=[],m=new Map();
  for(let i=0;i<p.length;i++)for(let j=i+1;j<p.length;j++){
    const E=[sub(p[i][0],p[j][0]),sub(p[i][1],p[j][1])];
    const g=gram(E),h=m.get(g)??{E,count:0};h.count++;m.set(g,h);
    es.push(E);
  }
  const v0=[1,2,3],list=[...m.values()].sort((a,b)=>norm(b.E,v0)-norm(a.E,v0));
  const A=list[0].E;
  const v=cross(...A);
  if(!v.some(Boolean))continue;
  assert(norm(A,v)===0);
  if(!es.some(e=>norm(e,v)>0))continue;
  witnesses++;
  for(let s=1;s<=200;s++){
    const w=[101*v[0]+1,101*v[1]+s,101*v[2]+s*s%37];
    const m2=new Set(list.map(e=>norm(e.E,w)));edgeChecks+=list.length;
    if(m2.size!==m.size||m2.has(0))continue;
    const B=list.reduce((a,b)=>norm(a.E,w)>norm(b.E,w)?a:b);
    if(B.E===A)continue;
    assert(B.count<=p.length);
    twoDiameters++;break;
  }
  cases++;
}
assert(twoDiameters===witnesses&&witnesses>0);
console.log({cases,witnesses,twoDiameters,edgeChecks});
