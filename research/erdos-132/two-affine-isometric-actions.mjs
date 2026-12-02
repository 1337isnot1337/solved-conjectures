// Erdős #132: exact affine two-action checks over Q(sqrt(2)).
import assert from "node:assert/strict";
const add=([a,b],[c,d])=>[a+c,b+d],neg=([a,b])=>[-a,-b];
const sub=(a,b)=>add(a,neg(b));
const mul=([a,b],[c,d])=>[a*c+2*b*d,a*d+b*c];
const sg=([x,y])=>!x||!y||Math.sign(x)===Math.sign(y)?Math.sign(x+y):Math.sign(x)*Math.sign(x*x-2*y*y);
const cmp=(a,b)=>sg(sub(a,b));
function sq(p,q){return add(mul(sub(p[0],q[0]),sub(p[0],q[0])),mul(sub(p[1],q[1]),sub(p[1],q[1])));}
function hull(P){
  const a=[...P].sort((p,q)=>cmp(p[0],q[0])||cmp(p[1],q[1]));
  function side(A){
    const h=[];
    for(const p of A){
      while(h.length>=2){
        const q=h.at(-2),r=h.at(-1);
        const z=sub(mul(sub(r[0],q[0]),sub(p[1],q[1])),mul(sub(r[1],q[1]),sub(p[0],q[0])));
        if(sg(z)>0)break;
        h.pop();
      }
      h.push(p);
    }
    return h;
  }
  return new Set([...side(a),...side(a.reverse())]);
}
let cases=0,edges=0,moved=0,collapse=0;
function check(P){
  assert(P.length>=12&&new Set(P.map(p=>p.toString())).size===P.length);
  let D=[0,0];const f=new Map(),used=[];
  for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++){
    const d=sq(P[i],P[j]);edges++;if(cmp(d,D)>0)D=d;
    if(!d[1])continue;
    moved++;used.push(d);const k=d.join(","),h=f.get(k)??new Map();
    for(const p of [i,j]){const e=(h.get(p)??0)+1;assert(e<=2);h.set(p,e);}
    f.set(k,h);
  }
  if(!used.some(d=>cmp(d,D)<0)){
    const h=hull(P),s=hull(P.filter(p=>!h.has(p)));
    assert(h.size+s.size<=8);collapse++;
  }
  cases++;
}
for(let t=0;t<96;t++){
  const P=[];
  for(let j=0;j<9;j++)P.push([[j-4,0],[j*j%11-3,0]]);
  for(let j=0;j<8;j++){
    const a=2+t%4,b=1+t%7;
    if(t%3===0)P.push([[a,j+1],[b,j*j%7-4]]); // half-turn about a nonzero center
    if(t%3===1)P.push([[j+1,3],[a,5]]); // nonzero translation under conjugation
    if(t%3===2)P.push([[j-2,0],[b,j+1]]); // reflection about an offset line
  }
  check(P);
}
check([[[4,6],[7,0]],[[2,0],[7,0]],...Array.from({length:10},(_,j)=>[[4,0],[j+3,0]])]);
assert(collapse>0);
console.log({cases,edges,moved,collapse});
