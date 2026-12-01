// Erdős #132: verify cyclic-span arithmetic and short-unit-arc disk redundancy.
import assert from "node:assert/strict";
for(let n=8;n<=100;n++)for(let s=4;s<=n;s++){
  const L=Math.ceil(n/2)-1,H=Math.floor(s/2);
  const A=Array.from({length:s-1},(_,i)=>i+1).filter(j=>j-1<=L&&s-j-1<=L);
  assert(A.length<=Math.max(0,2*L-s+3));
  for(const j of A)assert(Math.abs(j-H)<=Math.ceil((n-s)/2)+2);
}
const W=[[56,-33],[60,-25],[63,-16],[65,0],[63,16],[60,25],[56,33]],a=[0,0],r=55;
const d2=([x,y],[u,v])=>(x-u)**2+(y-v)**2;
assert(W.every(w=>d2(w,a)===65**2));
let count=0;
for(let x=-r;x<=r;x++)for(let y=-r;y<=r;y++){
  const p=[x,y],M=Math.max(d2(p,W[0]),d2(p,W.at(-1)));
  if(d2(p,a)>r*r||M>r*r)continue;
  count++;
  for(const w of W.slice(1,-1))assert(d2(p,w)<M);
}
assert(count>=100);
console.log("cyclic-span and strict disk redundancy checks passed");
