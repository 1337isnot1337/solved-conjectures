import assert from "node:assert/strict";
/*
Erdős dot 2 — Erdős–Pach distance conjecture (#132), PARTIAL.
Erdős–Fishburn, doi:10.1016/0166-218X(94)00046-G, Conj. 4;
https://www.erdosproblems.com/132.

One-exception results: with normalized runner-up 1, the conjecture
holds at EVERY angle if the two-ring core minimum delta>=19/50.
It also holds at inner tangency at EVERY scale. Combined with
75b8196, loose non-tangent angles are now covered at every scale.
Neither the full one-exception reduction nor general #132 is solved.

Setup: p is a pin, all other points are on its two rings A (radius
1) and B (radius diameter D>1), except for one site q of radius
r<1. Let N=|A|+|B|, n=N+2. If there is a new distance below delta
after adding q, its pairs all meet q, so it is rare. Otherwise
delta is the global minimum. If one ring is empty, use a distance
below the diameter avoiding the pin-to-ring radius and |pq|:
such a label has at most N ring edges (degree two) and at most
two incidences to q, so suffices. If no such label occurs, the
set has at most three distances, and its order <=7 follows from
Erdős–Fishburn 1996, doi:10.1016/0012-365X(95)00153-N.
For orders 5 through 10 we use the already proved small-order
result in Section 4.4 of
https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension
(the proof uses the Erdős–Fishburn classifications and an exact
regular-polygon extension obstruction). This is prior work,
not claimed here. In particular if delta=1 and both rings
are present, the core is two-distance, so n<=6 by the same
classifications. Assume delta<1 from now on.

LARGE MINIMUM (delta>=19/50).
If D>1+delta, there are no minimum edges between A and B,
or between q and B. Thus the shell graph has at most N-2
edges: its bearings unwrap in an interval of length <pi
(using any B site as in 69ea837), and the two fixed-gap
graphs are disjoint unions of paths. The site q contributes
at most three edges (two to A and one to p), so delta suffices.

If D<=1+delta, the outer span is <=pi/3 and its minimum angular
gap beta=2asin(delta/(2D)) is >=delta/(1+delta)>=19/69>pi/12.
It follows |B|<=4. The A span is at most 2asin(D/2) and its
minimum spacing alpha=2asin(delta/2), so |A|<=4 whenever
asin((1+delta)/2) < 4asin(delta/2). For delta in [19/50,2/3],
write z=delta, and check
  sin(4asin(z/2))/((1+z)/2) = 4z(1-z^2/2)sqrt(1-z^2/4)/(1+z)>1.
The log derivative of the right side is
  1/(z(1+z)) - z/(1-z^2/2) - z/(4(1-z^2/4)),
strictly decreasing. Thus the minimum is at an endpoint, and
both endpoint values exceed 1 (squaring gives rational inequalities).
Here 4asin(z/2)<pi/2, so the sine comparison proves the required
angle comparison. For delta>=2/3, use the stronger
asin((1+delta)/2)<=3asin(delta/2), since
sin(3asin(delta/2))=(3delta-delta^3)/2 >=(1+delta)/2
by (1-delta)(delta^2+delta-1)>=0, and 3asin(delta/2)<=pi/2.
Thus n<=4+4+2=10, so the prior small-order result applies.

INNER TANGENCY (remaining scale delta<19/50). Set u=delta/2,
v=sqrt(1-u^2), gamma=asin u, alpha=2gamma, D=v+sqrt(3)u.
The proofs from 1fe9b82 for <=3 minimum contacts at q continue
unchanged: alpha<pi/6 so the alternate d0=f(3gamma) is <1
and has directional slots and gaps >alpha, and r=delta<1/2
excludes all ring incidences at delta. For clarity, if a
shortest triangle exists and d0 occurs, its three vertices
force three distinct monotone d0 paths, giving at most N-3
shell pairs plus five at q. If d0 is absent, the shortest
triangles are isolated and any q-to-B shortest contact has
bearing too close to ray pq to be their midpoint. In detail
its B bearing t_D<gamma by D^2-delta^2>1, while the required
A contact threshold t_1>gamma by
  v-sqrt(3)u < D-delta <=r<1<v+sqrt(3)u.
Any such triangle would require an inner bearing of absolute
value <=gamma. Thus if q has three contacts, it has a B
contact outside the triangles, saving one shell edge as needed.
With no triangles the shell minimum graph is a subgraph of
the consecutive ordered path and already saves one edge.

For four minimum contacts, take d to be the chord of the two A
contacts at bearings +/-w, where w=t_1. Then d=2sin(w),
0<gamma<w<=asin(delta)<pi/6, and r>=D-delta. We have
1-r<delta/4, using 1-v<=u^2 and 2-sqrt(3)+u<1/2.
The identity 4r sin^2(w/2)=delta^2-(1-r)^2 gives
  (9/5)delta < d <=2delta <=19/25, and r>d,
using cos(w/2)>19/20. Thus there is no q-p pair at d.

Exact slot factorization. Put z=asin(sin(w)/D), so the ring
angular gaps for d are 2w and 2z. Let lambda be its cross gap
from f(lambda)=d, where f(t)^2=1+D^2-2D cos(t).
Since f(2w)>d, lambda<2w; it exists since d>D-1. We have
  d^2 - f(2w-gamma)^2
    =4 sin(w-gamma) u (cos(w)-sqrt(3)sin(w))>0,
and
  f(2z+gamma)^2-d^2
    =4[u^2 + D*u*sin(z)*(cos(z)-sqrt(3)sin(z))]>0,
using f(gamma)=delta and D=v+sqrt(3)u. Therefore
2w-gamma<lambda<2z+gamma. Since 2z<2w, both ring gaps
differ from lambda by less than gamma. The shell d graph is
a union of monotone paths by the directional-slot rule.

Moreover all of its gaps exceed alpha. For the outer gap
d>(9/5)delta>D*delta since D<=1+delta<3/2.
For the cross gap, 2sin(lambda/2) = sqrt((d^2-(D-1)^2)/D)
is >delta by D-1<sqrt(3)delta/2, D<3/2 and d>9delta/5.
The inner gap exceeds the outer. Thus two endpoints of any
shell minimum edge, having bearing separation <=alpha, must
belong to different monotone d paths. At least two such paths
give <=N-2 shell edges; adding <=4 at q gives <=n.
This replaces the coarse angle estimates that had restricted
the inner tangency proof to delta<=1/8.

Reproducible supplemental tests: exact rational endpoint
inequalities plus a grid for the trigonometric factors.
*/
const exact=(a,b)=>{
 // z=a/b: square the positive expression at the endpoint.
 return 16n*a*a*(2n*b*b-a*a)**2n*(4n*b*b-a*a)>
 16n*b**6n*(a+b)**2n;
};
assert(exact(19n,50n)&&exact(2n,3n));
const f=(D,t)=>Math.sqrt(1+D*D-2*D*Math.cos(t));
let samples=0;
for(let i=1;i<500;i++){
 const delta=(19/50)*i/500,u=delta/2,v=Math.sqrt(1-u*u),D=v+Math.sqrt(3)*u;
 const g=Math.asin(u);
 for(let j=0;j<50;j++){
  const r=D-delta+(1-D+delta)*j/50;
  const w=Math.acos((1+r*r-delta*delta)/(2*r)),z=Math.asin(Math.sin(w)/D),d=2*Math.sin(w);
  const L=Math.acos((1+D*D-d*d)/(2*D));
  assert(d>1.8*delta&&d<r&&L>2*g);
  assert(Math.abs(2*w-L)<g&&Math.abs(2*z-L)<g);
  assert(Math.abs(d*d-f(D,2*w-g)**2-4*Math.sin(w-g)*u*(Math.cos(w)-Math.sqrt(3)*Math.sin(w)))<1e-10);
  assert(Math.abs(f(D,2*z+g)**2-d*d-4*(u*u+D*u*Math.sin(z)*(Math.cos(z)-Math.sqrt(3)*Math.sin(z))))<1e-10);
  samples++;
 }
}
console.log({exactEndpoints:2,samples});
