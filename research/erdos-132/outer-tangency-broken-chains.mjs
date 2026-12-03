import assert from "node:assert/strict";
/*
Erdős dot 2 — Erdős–Pach distance conjecture (#132), partial.
Source: Erdős–Fishburn, doi:10.1016/0166-218X(94)00046-G, Conj. 4;
https://www.erdosproblems.com/132. This closes outer tangency for the
universal-pin reduction, not the full planar conjecture.

Normalize runner-up to 1. Pin p sees everyone at 1 or diameter D>1;
write A,B for these rings. Both are nonempty. Let delta<1 be the
global minimum, alpha,beta its chord angles on A,B, and x=beta/2
the minimum cross angular gap (outer tangency). As in the earlier
checkpoint, all angles unwrap in an interval shorter than pi, with
B span at most pi/3. For example relative to a fixed B point all B
bearings are within pi/3, and all A within acos(1/(2D))<pi/2;
applying the diameter bound to B endpoints sharpens its span.
Let c=cos x, s=sin x, q=c-sqrt(3)s=1/D, and
f(t)^2=1+D^2-2D cos(t). The equation f(x)=delta=2Ds gives this q:
the other root c+sqrt(3)s exceeds 1. From delta<1 get
tan(x)<1/(2+sqrt(3))=tan(pi/12), so beta<pi/6.
In particular 2cq=1+2cos(beta+pi/3)>1. This implies
beta<alpha<2beta (the upper bound is Ds<sin(beta)).

Counting the shortest edges. Cross edges are consecutive in the
merged angular order. B-B shortest edges are consecutive except
when they skip an A midpoint, making a triangle. Call their number
of skipped edges T. A-A shortest edges can skip at most one B
(two would require length >=x+beta+x=2beta>alpha). If they do,
at least one adjacent gap in their interval is not a shortest
edge, since two cross contacts would give separation 2x=beta.
Charge the skipping A-A edge to such an unused gap; the interiors
of A-A shortest-edge intervals are disjoint. Hence m(delta)<=n-2+T.
Different triangles use disjoint B endpoints: adjacent B edges
with marked midpoints would put the A midpoints beta apart, less
than alpha. So 2T<=|B|. If beta>pi/15, there are at most five B
sites from the span bound, T<=2, and delta suffices. At equality,
T>=3 would give exactly six B sites with every spacing beta.
The one-chain result in outer-tangency-directional-slots.mjs
handles this, including arbitrary A outside B's span.

It remains 0<beta<pi/15. Two possible alternate labels are
d3=f(3x) and d4=f(alpha+x). If neither occurs, each of the T shortest
triangles is isolated. An additional B-B edge from an endpoint
would expose d3 between the new B and the A midpoint. An additional
cross edge from an endpoint would put the new A only beta in angle
from the midpoint, which contradicts alpha>beta. An A-A continuation
out of the midpoint would expose d4 with the farther endpoint.
The midpoint has only its two possible cross neighbors already.
After deleting the triangles, use the same ordered-gap charge on
the remaining sites, now with no B-B skipped edges (a B-B skip
would itself define a surviving triangle). Thus the remaining
edges number at most the remaining sites, and each deleted triangle
balances three edges with three sites. Hence m(delta)<=n-1.

If d3 occurs, use the previous outer-tangency-directional-slots
lemma: for beta<pi/15 both its within-ring gaps lie strictly between
beta and 2beta, d3<1, and its cross gap is 3beta/2. It therefore has
at most one neighbor per angular direction, and at most n-2 edges.

If d4 occurs, let y=alpha/2, u=sin y=Ds, v=cos y, and define
z=sin(y+x)/u=c+qv. Then d4^2=4u^2(1+Dz).
This label's within-ring angular gaps are strictly between alpha and
alpha+beta. For the upper bound on the inner ring (hence also
on the outer), it suffices to show d4<2sin(y+x), i.e. z^2-Dz-1>0.
For the lower bound on the outer ring (hence also on the inner)
we need d4>2Du, i.e. 1+Dz>D^2. Here are rational bounds proving
both: x<pi/30<0.105, c>0.99448, q>13/16 by
cos x>=1-x^2/2 and sqrt(3)<1.733. Therefore D<16/13,
u<(16/13)*0.105<0.13, v>0.9915, and
z>0.99448+(13/16)*0.9915>1.8. Then z^2-Dz-1>0 from
z*(z-D)>(9/5)*(9/5-16/13)>1; also z>D. And
d4<2sin(y+x)=2uz<4*0.13<1. The cross angle alpha+x
differs by strictly less than x from either within-ring gap.
If a point had two d4-neighbors in the same angular direction,
one would be on each ring and their angular separation would
be less than x, violating the minimum cross separation.
The d4 graph is therefore a union of paths, with at most n-2
edges; the pin has no edges at d4. This covers all outer tangency.

The replay checks these inequalities plus assorted broken chains.
They supplement the proof; they are not a finite proof of #132.
*/
const f=(D,t)=>Math.hypot(D-1,2*Math.sqrt(D)*Math.sin(t/2));
let inequalities=0,valid=0,overfull=0,d4Only=0;
for(let i=1;i<=10000;i++){
 const beta=i/10000*Math.PI/15,x=beta/2,D=1/(Math.cos(x)-Math.sqrt(3)*Math.sin(x));
 const delta=2*D*Math.sin(x),alpha=2*Math.asin(delta/2),d=f(D,alpha+x);
 assert(d>D*delta && d<2*Math.sin((alpha+beta)/2) && d<1);
 inequalities++;
}
let seed=20261203;
const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32;};
for(let i=0;i<80000;i++){
 const beta=(1+Math.floor(160*rnd()))*Math.PI/960,x=beta/2;
 const D=1/(Math.cos(x)-Math.sqrt(3)*Math.sin(x));
 const delta=2*D*Math.sin(x),alpha=2*Math.asin(delta/2);
 const B=[0], A=[], k=2+Math.floor(rnd()*10);
 for(let j=1;j<k;j++)B.push(B.at(-1)+beta*(rnd()<.74?1:1.02+1.5*rnd()));
 if(B.at(-1)>Math.PI/3+1e-10)continue;
 for(let j=0;j<k-1;j++) if(Math.abs(B[j+1]-B[j]-beta)<1e-9&&rnd()<.62)
   A.push((B[j+1]+B[j])/2);
 if(A.length===0)continue;
 if(rnd()<.45)A.push(A[0]-alpha);
 if(rnd()<.45)A.push(A.filter(t=>t>=0).at(-1)+alpha);
 const P=[[0,0],...A.map(t=>[Math.cos(t),Math.sin(t)]),...B.map(t=>[D*Math.cos(t),D*Math.sin(t)])];
 const d3=f(D,3*x),d4=f(D,alpha+x);
 let ok=true,m0=0,m3=0,m4=0;
 for(let j=0;j<P.length;j++)for(let l=0;l<j;l++){
  const r=Math.hypot(P[j][0]-P[l][0],P[j][1]-P[l][1]);
  if(r<delta-1e-8||r>D+1e-8||(r>1+1e-8&&r<D-1e-8))ok=false;
  m0+=+(Math.abs(r-delta)<1e-8);
  m3+=+(Math.abs(r-d3)<1e-8);m4+=+(Math.abs(r-d4)<1e-8);
 }
 if(!ok)continue;
 valid++;
 if(m0<=P.length)continue;
 overfull++;
 if(beta<Math.PI/15-1e-9){
  assert((m3>0&&m3<=P.length-2)||(m4>0&&m4<=P.length-2));
  if(!m3&&m4)d4Only++;
 }
}
// Explicit broken-chain configuration where only the new label is available.
const beta=Math.PI/60,x=beta/2,D=1/(Math.cos(x)-Math.sqrt(3)*Math.sin(x));
const delta=2*D*Math.sin(x),alpha=2*Math.asin(delta/2);
const rings=[[0,0],...Array.from({length:7},(_,j)=>[1,j*alpha]),
 ...[0,2,4,6].flatMap(j=>[[D,j*alpha-x],[D,j*alpha+x]])];
const points=rings.map(([R,t])=>[R*Math.cos(t),R*Math.sin(t)]);
let e0=0,e3=0,e4=0;
for(let i=0;i<points.length;i++)for(let j=0;j<i;j++){
 const r=Math.hypot(points[i][0]-points[j][0],points[i][1]-points[j][1]);
 assert(r>=delta-1e-9 && (r<=1+1e-9||Math.abs(r-D)<1e-9));
 e0+=+(Math.abs(r-delta)<1e-9);
 e3+=+(Math.abs(r-f(D,3*x))<1e-9);
 e4+=+(Math.abs(r-f(D,alpha+x))<1e-9);
}
assert(e0===18&&points.length===16&&e3===0&&e4>0&&e4<=14);
console.log({explicit:{n:points.length,e0,e3,e4}});
assert(inequalities===10000&&valid>100&&overfull>0);
console.log({inequalities,valid,overfull,d4Only});
