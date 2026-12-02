// Erdős #132: exact distance counts in towers of quadratic extensions.
import assert from "node:assert/strict";
const primes=[3,5,7,11,13,17,19];
const scale=primes.reduce((a,p)=>a*((p+1)/2),1);
const A=[[5,0],[4,3],[3,4],[0,5],[-3,4],[-4,3],[-5,0],[-4,-3],[-3,-4],[0,-5],[3,-4],[4,-3]];
function pt(j,a,phase) {
  const [x,y]=A[a],p=primes[j],bit=1<<j;
  if(!phase)return [[0,(j+x)*scale,(j*j%4+y)*scale],[bit,scale,0]];
  const s=scale/((p+1)/2),t=(p-1)/2*s;
  return [[0,7*j*scale+t*x,(j*j%5)*scale+t*y],[bit,-s*y,s*x]];
}
function dist(a,b) {
  const v=new Map();
  for(const [list,s] of [[a,1],[b,-1]])for(const [k,x,y] of list){
    const [u,w]=v.get(k)??[0,0];v.set(k,[u+s*x,w+s*y]);
  }
  const d=new Map();
  for(const [k,[x,y]] of v)for(const [l,[z,w]] of v){
    let mult=1,mask=k&l;
    for(let j=0;j<primes.length;j++)if(mask&(1<<j))mult*=primes[j];
    d.set(k^l,(d.get(k^l)??0)+mult*(x*z+y*w));
  }
  return [...d].filter(([,x])=>x!==0).sort(([k],[l])=>k-l);
}
let grids=0,edges=0,oldEdges=0;
for(const phase of [false,true])for(let T=2;T<=7;T++)for(let m=4;m<=12;m++) {
  const seen=new Set();
  for(let j=1;j<T;j++){
    const fresh=new Set();
    for(let i=0;i<j;i++)for(let a=0;a<m;a++)for(let b=0;b<m;b++){
      const d=dist(pt(j,a,phase),pt(i,b,phase));
      edges++;
      if(!d.some(([k])=>k&(1<<j))){oldEdges++;continue;}
      fresh.add(d.map(term=>term.join(",")).join(";"));
    }
    assert(fresh.size>=j*(phase?(m-1)*(m-2):m*(m-3))/4);
    for(const k of fresh){assert(!seen.has(k));seen.add(k);}
  }
  grids++;
}
// Local old-field cases: fix rational pins, so the quadratic coefficient really can vanish.
let localOld=0;
for(const phase of [false,true]){
  const P=[];
  for(let x=-5;x<=5;x++)for(let y=-5;y<=5;y++)P.push([x,y]);
  const fresh=new Set();let old=0;
  for(let a=0;a<A.length;a++)for(const [x,y] of P){
    const d=dist(pt(0,a,phase),[[0,x*scale,y*scale]]);
    if(!d.some(([k])=>k&1)){old++;continue;}
    fresh.add(d.map(term=>term.join(",")).join(";"));
  }
  assert(old>0 && old<=2*P.length+A.length);
  assert(fresh.size>=A.length*A.length/4);
  localOld+=old;
  edges+=A.length*P.length;
}
console.log({grids,edges,oldEdges,localOld});
