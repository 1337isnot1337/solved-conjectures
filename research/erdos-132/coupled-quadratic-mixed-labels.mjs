// Erdős #132: exact mixed coefficients for coupled quadratic placements.
import assert from "node:assert/strict";
const primes=[3,5,7,11,13,17,19];
const scale=primes.reduce((a,p)=>a*((p+1)/2),1);
const A=[[5,0],[4,3],[3,4],[0,5],[-3,4],[-4,3],[-5,0],[-4,-3],[-3,-4],[0,-5],[3,-4],[4,-3]];
function pt(j,a) {
  const [x,y]=A[a],p=primes[j],bit=1<<j;
  
  const s=scale/((p+1)/2),t=(p-1)/2*s;
  return [[0,7*j*scale+t*x,(j*j%5)*scale+t*y],[bit,(j%3+1)*scale-s*y,(j%2)*scale+s*x]];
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
let cases=0,edges=0,active=0,total=0;
for(let T=2;T<=7;T++)for(let m=4;m<=12;m++) {
  const all=new Set();
  for(let j=1;j<T;j++)for(let i=0;i<j;i++){
    const mix=(1<<i)|(1<<j),keys=new Set();let pairs=0;
    for(let a=0;a<m;a++)for(let b=0;b<m;b++){
      const d=dist(pt(j,a),pt(i,b));
      edges++;
      if(!d.some(([k])=>k===mix))continue;
      pairs++;active++;
      keys.add(d.map(term=>term.join(",")).join(";"));
    }
    assert(pairs>=(m-1)*(m-2));
    for(const k of keys){assert(!all.has(k));all.add(k);}
  }
  total+=all.size;cases++;
}
console.log({cases,edges,active,total});
