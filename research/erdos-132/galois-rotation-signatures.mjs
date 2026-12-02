// Erdős #132: exact five-iterate distance signatures for fixed rotations.
import assert from "node:assert/strict";
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const bar=([a,b])=>[a,-b];
const norm=([a,b])=>a*a+b*b;
const pow=(z,k)=>{let w=[1n,0n];for(let i=0;i<k;i++)w=mul(w,z);return w;};
const G=Array.from({length:33},(_,j)=>j<16?pow([3n,-4n],16-j):pow([3n,4n],j-16));
const scale=5n**16n;
function sig(P,Q){
  const [n,s,p]=P,[m,t,q]=Q,rel=n-m,w=mul(p,bar(q)),S=(norm(p)+norm(q))*scale;
  return Array.from({length:5},(_,j)=>S-2n*BigInt((s*t)**j)*mul(w,G[16+rel*j])[0]*(5n**BigInt(16-Math.abs(rel*j))));
}
let grids=0,edges=0,moved=0,maxDegree=0;
for(let r=1;r<=4;r++)for(let k=0;k<20;k++){
  const P=[];
  for(let x=-r;x<=r;x++)for(let y=-r;y<=r;y++)if(x||y)
    P.push([(3*x+5*y+k+50)%5-2,(x*y+k)%2?-1:1,[BigInt(x),BigInt(y)]]);
  P.push([0,1,[0n,0n]]);
  const labels=new Map();
  for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++){
    const z=sig(P[i],P[j]);edges++;
    if(P[i][0]!==P[j][0]&&norm(P[i][2])&&norm(P[j][2]))assert(z.some(x=>x!==z[0]));
    if(z.every(x=>x===z[0]))continue;
    moved++;const key=z.join(","),h=labels.get(key)??new Map();
    for(const p of [i,j]){const d=(h.get(p)??0)+1;h.set(p,d);assert(d<=2);maxDegree=Math.max(maxDegree,d);}
    labels.set(key,h);
  }
  grids++;
}
assert(sig([0,1,[1n,0n]],[1,1,[0n,1n]]).join(",")===sig([0,1,[1n,0n]],[-1,1,[0n,-1n]]).join(","));
console.log({grids,edges,moved,maxDegree});
