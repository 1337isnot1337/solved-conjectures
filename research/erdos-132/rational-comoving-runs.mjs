// Exact rational-function distance checks for Erdős #132.
import assert from "node:assert/strict";
const Z=[0,0], ONE=[1,0], I=[0,1];
const add=([x,y],[u,v])=>[x+u,y+v];
const neg=([x,y])=>[-x,-y];
const bar=([x,y])=>[x,-y];
const mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u];
const zero=([x,y])=>!x&&!y;
const pol=(...v)=>new Map(v.map((a,k)=>[k,a]));
function power(g) {
  const h=new Map();
  for(const [i,a] of g)for(const [j,b] of g)h.set(i-j,add(h.get(i-j)??Z,mul(a,bar(b))));
  return [...h].filter(([,a])=>!zero(a)).sort(([i],[j])=>i-j);
}
function dist(C,D,a,p) {
  const G=new Map(C);
  for(const [k,b] of D){
    G.set(k,add(G.get(k)??Z,mul(neg(p),b)));
    G.set(k+1,add(G.get(k+1)??Z,mul(a,b)));
  }
  return power(G);
}
function constant(n,d) {
  if(!n.length)return true;
  if(n.length!==d.length)return false;
  return n.every(([k,a],i)=>k===d[i][0]&&zero(add(mul(a,d[0][1]),neg(mul(n[0][1],d[i][1])))));
}
const source=[[5,0],[4,3],[3,4],[0,5],[-3,4],[-4,3],[-5,0],[-4,-3],[-3,-4],[0,-5],[3,-4],[4,-3]];
const grid=[];
for(let x=-6;x<=6;x++)for(let y=-6;y<=6;y++)grid.push([x,y]);
const examples=[
  [pol(ONE),pol([-1,0],ONE)], // pole on the unit circle, growth zero
  [pol(ONE),pol([-2,0],ONE)], // sole non-unit finite pole
  [pol(ONE,[2,0],[-5,0]),pol([-1,0],ONE)], // linear slope meets source circle
  [pol(I,[2,0],[-3,0]),pol([-1,0],ONE)], // linear slope misses source circle
  [pol(ONE,[2,0],[-3,0],ONE),pol([-1,0],ONE)], // higher growth at infinity
  [pol(ONE,Z,Z,[2,1],Z,Z,I),pol(Z,Z,[-1,0],ONE)], // pole order 2 at 0 tied with order 3 at infinity
  [pol(ONE,Z,I),pol(Z,Z,[-1,0],ONE)], // strict domination at zero
  [pol(ONE,Z,I,[3,1]),pol([2,1],[-2,0],ONE)],
  [pol(ONE,Z,[1,1]),pol([-1,0],Z,ONE)], // two unit-circle poles
  [pol([1,2],[5,0]),pol(ONE)], // affine control
];
let cases=0,edges=0,maxFibre=0;
for(const [C,D] of examples)for(const m of [2,3,6,12])for(const P of [[[0,0],[1,2]],source,grid]){
  const den=power(D),f=new Map();let varying=0;
  for(const a of source.slice(0,m))for(const p of P){
    edges++;
    const n=dist(C,D,a,p);
    if(constant(n,den))continue;
    const k=n.map(([i,v])=>[i,...v].join(",")).join(";");
    f.set(k,(f.get(k)??0)+1);varying++;
  }
  assert(varying>=m*P.length/4);
  for(const v of f.values()){assert(v<=4);maxFibre=Math.max(maxFibre,v);}
  assert(f.size>=m*P.length/16);
  cases++;
}
console.log({cases,edges,maxFibre});
