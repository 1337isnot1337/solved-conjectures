// Erdős #132: exact algebraic-phase distance budget at degree five.
import assert from "node:assert/strict";
const Z=[0,0],O=[1,0],I=[0,1];
const add=([x,y],[u,v])=>[x+u,y+v];
const mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u];
const neg=([x,y])=>[-x,-y];
const bar=([x,y])=>[x,-y];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const vec=(...x)=>Array.from({length:5},(_,j)=>x[j]??Z);
const plus=(a,b)=>a.map((x,j)=>add(x,b[j]));
const times=(a,b)=>{
  const c=vec();
  for(let j=0;j<5;j++)for(let k=0;k<5;k++){
    const term=mul(a[j],b[k]),r=(j+k)%5;
    c[r]=add(c[r],j+k>=5?mul(term,[2,0]):term);
  }
  return c;
};
// t^5=2 (Eisenstein over Q, stays degree 5 over Q(i) by degree coprimality).
// u=(1+it)/(1-it); U=5u because (1-it)*sum(it)^j=1-2i.
const U=times(times(vec(O,I),vec(O,I,[-1,0],[0,-1],O)),vec([1,2]));
assert(eq(times(U,U.map(bar)),vec([25,0])));
const A=[[5,0],[4,3],[3,4],[0,5],[-3,4],[-4,3],[-5,0],[-4,-3],[-3,-4],[0,-5],[3,-4],[4,-3]];
const grid=[];
for(let x=-6;x<=6;x++)for(let y=-6;y<=6;y++)grid.push([x,y]);
const centers=[
  vec([1,2],O), vec(Z,Z,O), vec([17,-3],Z,Z,I), U, U.map(bar),
  times(U,U), times(U,vec(neg(A[0]))), plus(times(U,vec(Z,O)),vec(Z,[5,0])),
  plus(times(U,vec(O,Z,Z,Z,I)),vec([3,2],Z,Z,I)),
];
let cases=0,edges=0,maxFibre=0;
for(const C of centers)for(const m of [2,3,6,12])for(const P of [[[0,0],[1,2]],A.map(bar),grid]){
  const f=new Map();let fresh=0;
  for(const a of A.slice(0,m))for(const p of P){
    const y=plus(plus(C,times(U,vec(a))),vec(mul([-5,0],p)));
    const d=times(y,y.map(bar));
    edges++;assert(d.every(v=>v[1]===0));
    if(d.slice(1).every(v=>eq(v,Z)))continue;
    fresh++;
    const k=d.map(v=>v[0]).join(",");
    f.set(k,(f.get(k)??0)+1);
  }
  assert(fresh>=(m-1)*(P.length-1));
  assert(f.size>=m*P.length/16);
  for(const v of f.values()){assert(v<=4);maxFibre=Math.max(maxFibre,v);}
  cases++;
}
console.log({cases,edges,maxFibre});
