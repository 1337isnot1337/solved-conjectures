import assert from "node:assert/strict";
/*
Erdős dot 2 — Erdős–Pach distance conjecture (#132), PARTIAL.
Erdős–Fishburn, doi:10.1016/0166-218X(94)00046-G, Conjecture 4;
https://www.erdosproblems.com/132. The full planar conjecture is open.

Theorem: the conjecture holds in the universal-pin setting at inner
tangency, with no chain-connectivity assumption. Precisely, p sees every
other point at the second largest distance 1 or the diameter D. Put
the radius-1 points in A and the radius-D points in B, assume both rings
nonempty and global minimum delta<1, and assume the minimum admissible
cross angle gamma is half the inner delta chord angle alpha. Then some
distance strictly below D occurs on at most n pairs.

Proof. As in the previous outer-tangency checkpoint, all bearings unwrap
into an interval of length <pi: relative to a fixed B bearing, B lies
within pi/3, and A lies within acos(1/(2D))<pi/2. All angular comparisons
below are therefore comparisons of ordinary absolute differences.
Let beta=2 asin(delta/(2D)), alpha=2 asin(delta/2), and x=alpha/2=gamma.
Set c=cos(x), s=sin(x), and f(t)^2=1+D^2-2D cos(t). The equation
f(x)=delta=2s gives D=c+sqrt(3)s; the other root is <1. Since
0<x<pi/6, we have 1<D<sqrt(3)<2cos(x/2). Thus x<beta<alpha: the
first inequality is equivalent to s/D>sin(x/2), and the second is D>1.

Order all n-1 non-pin sites by bearing (there are no ties since x>0).
Every delta edge in this order is consecutive, except an A-A edge that
skips a B midpoint. Indeed a cross edge spans x, less than either
same-ring gap lower bound, so cannot skip a site. A B-B edge spans
beta<alpha=2x, too short to contain an A at distance >=x in angle from
both endpoints. An A-A edge spans alpha, so the only possible interior
B is its midpoint, and there is no interior A. Each skipped edge gives
one delta triangle; call its count T. The consecutive edges number at
most n-2, hence m(delta)<=n-2+T. In particular T<=2 suffices.

Let d=f(3x). If d is absent, every delta triangle is an isolated
component. Its A endpoints cannot continue their A-chain outside the
triangle: that continuation would be at angular distance 3x from the B
midpoint. Nor can an A endpoint have a cross delta edge to an exterior
B: that B is then at angular distance 3x from the other endpoint.
Its B midpoint has no B-B delta edge because a B at angular gap beta
would be at angular distance beta-x<x from one of the A endpoints.
All possibilities are exhausted (a third A cannot be at angle x from
the midpoint). The remaining components are subgraphs of the ordered
path after omitting these triangles, and each triangle has as many
edges as vertices. Hence if d is absent, m(delta)<=n-1.

Suppose 0<alpha<pi/6 and d occurs. We have d^2=4s^2(1+2Dc).
The within-ring gap t_A associated to d exceeds alpha (d>delta);
it is below 2alpha since 4c^2-1-2Dc=2cos(alpha+pi/3)>0. In
particular d<2sin(alpha)<1. The corresponding outer gap t_B<t_A
also exceeds alpha: d^2>4D^2s^2 because D^2=2Dc-1+4s^2 and
1+2Dc-D^2=2-4s^2>0. All three angular gaps are strictly between
alpha and 2alpha, and the cross gap is 3x. Therefore |t_A-3x|<x
and |t_B-3x|<x. At any vertex in each angular direction there is
at most one d-neighbor: if neighbors on both rings occupied that
direction they would have cross angular gap <x, violating delta
minimality. The d-graph is a union of paths, since the least-bearing
vertex of any cycle would have two forward edges. The pin has no
d-edges, so m(d)<=n-2.

If alpha>pi/6, the A span is at most 2asin(D/2)<3alpha:
sin(3x)>sin(x+pi/6)=D/2 follows from pi/12<x<pi/6 and monotonicity
of sin on [0,pi/2]. Thus there are at most three A sites, T<=2.
If alpha=pi/6, the span is at most 3alpha. The only exception to
T<=2 has exactly four A sites spaced by alpha and all three B
midpoints present. But the first A and last B then make angle 5x=5pi/12, so their
squared distance is 3-2sqrt(2)cos(5pi/12)=4-sqrt(3)>2=D^2.
This contradicts the diameter bound. Thus T<=2 also at equality.

Check below only exercises exact constructions numerically; it is
not the proof.
*/
const f=(D,t)=>Math.hypot(D-1,2*Math.sqrt(D)*Math.sin(t/2));
function profile(alpha,A,B) {
 const D=Math.cos(alpha/2)+Math.sqrt(3)*Math.sin(alpha/2);
 const delta=2*Math.sin(alpha/2),d=f(D,1.5*alpha);
 const P=[[0,0],...A.map(t=>[Math.cos(t),Math.sin(t)]),...B.map(t=>[D*Math.cos(t),D*Math.sin(t)])];
 let lo=Infinity,hi=0,next=0,m0=0,m1=0,edge=0;
 for(let i=0;i<P.length;i++)for(let j=0;j<i;j++){
  const q=Math.hypot(P[i][0]-P[j][0],P[i][1]-P[j][1]);
  lo=Math.min(lo,q);hi=Math.max(hi,q);if(q<D-1e-9)next=Math.max(next,q);
  m0+=+(Math.abs(q-delta)<1e-9);m1+=+(Math.abs(q-d)<1e-9);
  edge+=+(Math.abs(q-D*delta)<1e-9);
 }
 return {lo,hi,next,D,delta,d,m0,m1,edge,n:P.length};
}
let checked=0,overfull=0;
for(let k=1;k<=56;k++){
 const h=k*Math.PI/192;
 for(let a=2;a<=9;a++) {
  const A=Array.from({length:a},(_,i)=>i*h);
  for(let mask=1;mask<(1<<(a+1));mask++){
   const B=Array.from({length:a+1},(_,i)=>(i-.5)*h).filter((_,i)=>mask&(1<<i));
   const r=profile(h,A,B);
   if(Math.abs(r.lo-r.delta)>1e-9||r.hi>r.D+1e-9||Math.abs(r.next-1)>1e-9)continue;
   checked++;
   if(r.m0<=r.n)continue;
   overfull++;
   if(k<32)assert(r.d<1 && r.m1>0 && r.m1<=r.n-2);
   else assert(false);
  }
 }
}
// Broken inner chains: independent deterministic angular-gap samples.
let seed=71321,broken=0;
function rand(){seed=(1664525*seed+1013904223)>>>0;return seed/4294967296;}
for(let j=0;j<60000;j++){
 const h=(1+Math.floor(rand()*56))*Math.PI/192;
 const a=2+Math.floor(rand()*10);const A=[0];
 for(let i=1;i<a;i++)A.push(A[i-1]+h*(rand()<.65?1:1.25+2*rand()));
 const B=[...new Set(A.flatMap(t=>[t-h/2,t+h/2]).map(t=>Math.round(t*1e12)/1e12))].filter(()=>rand()<.55);
 if(!B.length || A.at(-1)-A[0]>=Math.PI)continue;
 const r=profile(h,A,B);
 if(Math.abs(r.lo-r.delta)>1e-9||r.hi>r.D+1e-9||Math.abs(r.next-1)>1e-9)continue;
 broken++;
 if(r.m0>r.n)assert(h<Math.PI/6 && r.d<1 && r.m1>0 && r.m1<=r.n-2);
}
const h=Math.PI/6, boundary=profile(h,[0,h,2*h,3*h],[.5*h,1.5*h,2.5*h]);
assert(Math.abs(boundary.hi**2-(4-Math.sqrt(3)))<1e-9 && boundary.hi>boundary.D);
assert(checked>0 && overfull>0);
console.log({checked,overfull,broken,rejectedBoundaryDiameter:boundary.hi});
