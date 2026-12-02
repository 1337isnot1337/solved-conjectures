// Exact checks for nonrational center motions, including the reflected fibre.
// X is a unit indeterminate; T is real with T^2=3+X+X^-1.
// The quadratic is irreducible over Q(i)(X) by the simple pole at X=0.
import assert from "node:assert/strict";
const Z=[0,0], O=[1,0], I=[0,1];
const add=([x,y],[u,v])=>[x+u,y+v];
const neg=([x,y])=>[-x,-y];
const bar=([x,y])=>[x,-y];
const mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u];
const zero=([x,y])=>!x&&!y;
function label(v,w,a,p) {
  const g=new Map();
  function put(t,k,z){const key=t+","+k;g.set(key,add(g.get(key)??Z,z));}
  for(const [k,z] of v)put(0,k,z);
  for(const [k,z] of w)put(1,k,z);
  put(0,1,a);put(0,0,neg(p));
  const h=new Map();
  function acc(t,k,z){const key=t+","+k;h.set(key,add(h.get(key)??Z,z));}
  for(const [e,z] of g)for(const [f,b] of g) {
    const [s,i]=e.split(",").map(Number),[t,j]=f.split(",").map(Number),q=mul(z,bar(b));
    if(s+t===2){acc(0,i-j-1,q);acc(0,i-j,mul([3,0],q));acc(0,i-j+1,q);}
    else acc(s+t,i-j,q);
  }
  return [...h].filter(([,z])=>!zero(z)).sort().map(([k,z])=>k+","+z.join(",")).join(";");
}
const A=[[5,0],[4,3],[3,4],[0,5],[-3,4],[-4,3],[-5,0],[-4,-3],[-3,-4],[0,-5],[3,-4],[4,-3]];
const conjA=A.map(bar),grid=[];
for(let x=-6;x<=6;x++)for(let y=-6;y<=6;y++)grid.push([x,y]);
const centers=[
  [[],[[0,O]]], // real quadratic center
  [[],[[0,O],[1,O]]], // reflected antipodal fibres are genuinely repeated
  [[[2,I]],[[0,O],[1,O]]], // coupled polynomial and radical components
  [[[0,[3,2]],[1,neg(A[0])]], [[-3,I],[1,O]]],
  [[[1,I]], [[-2,[4,1]],[3,[1,2]]]],
  [[],[[0,I],[1,neg(I)]]],
];
assert(label(...centers[1],A[0],bar(A[0]))===label(...centers[1],A[6],bar(A[6])));
let cases=0,edges=0,largest=0;
for(const c of centers)for(const m of [2,3,6,12])for(const P of [[[0,0],[1,2]],conjA,grid]){
  const f=new Map();let varying=0;
  for(const a of A.slice(0,m))for(const p of P){
    edges++;
    const k=label(...c,a,p);
    if(!k.split(";").some(e=>e&&!e.startsWith("0,0,")))continue;
    varying++;f.set(k,(f.get(k)??0)+1);
  }
  assert(varying>=(m-1)*(P.length-1));
  for(const v of f.values()){assert(v<=4);largest=Math.max(largest,v);}
  assert(f.size>=m*P.length/16);
  cases++;
}
console.log({cases,edges,largest});
