// Exact Laurent-polynomial check for the Erdős #132 co-moving run lemma.
import assert from "node:assert/strict";
const I=[0,1], Z=[0,0];
const add=([a,b],[c,d])=>[a+c,b+d];
const neg=([a,b])=>[-a,-b];
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const bar=([a,b])=>[a,-b];
function key(c,a,p) {
  const g=new Map(c);
  g.set(0,add(g.get(0)??Z,neg(p)));
  g.set(1,add(g.get(1)??Z,a));
  const f=new Map();
  for(const [s,x] of g) for(const [t,y] of g) f.set(s-t,add(f.get(s-t)??Z,mul(x,bar(y))));
  return [...f].filter(([,v])=>v[0]||v[1]).sort(([k],[l])=>k-l).map(([k,v])=>[k,...v].join(",")).join(";");
}
const A=[[5,0],[4,3],[3,4],[0,5],[-3,4],[-4,3],[-5,0],[-4,-3],[-3,-4],[0,-5],[3,-4],[4,-3]];
const largeP=[];
for(let x=-7;x<=7;x++)for(let y=-7;y<=7;y++)largeP.push([x,y]);
const placements=[
  [[0,[1,2]],[1,[5,0]]], // off-center rotation, including stationary a=-d and p=b
  [[0,[1,2]],[1,[1,0]]], // off-center rotation without stationary arc point
  [[0,I],[2,[2,1]]], // only positive top
  [[-2,[2,1]],[1,I]], // only negative top
  [[-2,[2,1]],[3,[1,-1]],[1,I]], // tied highest harmonics
  [[-1,[3,0]],[2,[3,0]]], // tied symmetric
  [[-4,[1,1]],[2,[2,3]],[0,I]], // unmatched negative outer
  [[-1,[2,4]],[4,[1,2]],[1,I],[0,[3,1]]], // unmatched positive outer
];
let grids=0, evaluations=0, maxMultiplicity=0;
for(const c of placements)for(const m of [2,3,5,8,12])for(const P of [[[1,2],[1,-1]],A,largeP]){
  const hist=new Map();
  let nonconstant=0;
  for(const a of A.slice(0,m)) for(const p of P){
    const k=key(c,a,p);
    evaluations++;
    if(!k.split(";").some(term=>term && !term.startsWith("0,")))continue;
    nonconstant++;
    hist.set(k,(hist.get(k)??0)+1);
  }
  assert(nonconstant>=m*P.length/4);
  for(const f of hist.values()){ assert(f<=4); maxMultiplicity=Math.max(f,maxMultiplicity); }
  assert(hist.size>=m*P.length/16);
  grids++;
}
console.log({grids,evaluations,maxMultiplicity});
