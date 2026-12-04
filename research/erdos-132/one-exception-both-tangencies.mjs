import assert from "node:assert/strict";
/*
Erdős dot 2 — Erdős–Pach distance conjecture (#132), PARTIAL.
Erdős–Fishburn, doi:10.1016/0166-218X(94)00046-G, Conj. 4;
https://www.erdosproblems.com/132.

Theorem. The one-exception case at either tangency holds when the
core minimum delta is at most one eighth of the runner-up.
Normalize runner-up to 1 and diameter to D. There are a radius-1
ring A and a radius-D ring B about pin p, with one further site q
at radius r<1. Core means p and the rings without q.
Let alpha,beta be the same-ring angles for delta, and suppose the
cross angular gap gamma is alpha/2 or beta/2. In particular we may consider
both rings nonempty; if one is empty, the single ring has at most N pairs at delta
by the degree-two bound; q adds at most two (a q-p minimum
contact excludes every other q minimum contact). If the minimum shortens on adding
q, every occurrence meets q and that label is already rare.

Put N=|A|+|B|, so n=N+2. The pin contributes no pairs at delta.
Since delta<=1/8, if pq is a delta edge there are no other q
contacts at this length, by the triangle inequality with the pin.
INNER TANGENCY (2gamma=alpha). Use the unwrapped bearing order
and inner-tangency analysis of
c44c70b. In particular T shortest triangles are precisely the
skipped A-A edges, all other shortest edges are consecutive, and
the alternate length d0=f(3gamma), where
f(t)^2=1+D^2-2D cos(t), has the following properties:
(1) if absent, the shortest triangles are isolated components
    and the residual minimum graph is a subgraph of a path;
(2) if present, since alpha<pi/6, its three angular gaps are
    strictly above alpha, and no vertex has two neighbors in
    one angular direction. This is the directional-slot test:
    either within-ring gap differs from its cross gap by less
    than gamma, so two neighbors in that direction would violate
    the cross minimum delta. In particular its graph is a union
    of angularly monotone paths, including unused sites as isolates.

First suppose q has at most three contacts at delta. If T=0,
the shell minimum graph is a subgraph of a path and has <=N-1
edges, which suffices. If T>0 and d0 occurs, any shortest triangle
has all three bearings in an interval of width alpha. Its vertices
therefore belong to three distinct d0 paths: along a monotone
path every angular advance is strictly bigger than alpha. Thus
m_shell(d0)<=N-3. At most five pairs incident to q can have that
label (two per ring and possibly the pin), giving m(d0)<=n.
The pin itself is not an end of any shell-core d0 edge, since d0<1.

If T>0 and d0 is absent, the isolated triangles balance their
vertices, while every nonempty residual component saves one
pair below its vertex count. This suffices if q has at most
two minimum contacts. For three minimum contacts there must
be at least one B contact (at most two on A, and q-p cannot
contribute in this scenario). We show this B site is not a
shortest-triangle midpoint, providing the required residual
component. Write u=delta/2, v=sqrt(1-u^2), so D=v+sqrt(3)u.
For R=1,D the angle of a possible minimum contact from ray pq
is t_R with cos(t_R)=(R^2+r^2-delta^2)/(2Rr).
Since D^2-delta^2>1 (equivalently v>u/sqrt(3)),
the B contact angle strictly increases with r<=1, so
0<=t_D<gamma=t_D(1). On A, |r-v|<sqrt(3)u follows from
r>=D-delta=v-(2-sqrt(3))u and r<1<v+sqrt(3)u.
Hence t_1>gamma, by comparing cos(t_1) with v=cos(gamma).
Every A bearing is at angular distance at least t_1 from ray pq
by the global minimum. A midpoint B at +/-t_D would require an
A at inward angle of absolute value <=gamma, a contradiction.
As in c44c70b all bearings fit an interval shorter than pi; these
local angle comparisons are also valid as circular separations.

Finally suppose q has four minimum contacts, so both rings
give two. This time take d to be the chord between q's two A
contacts, of length 2sin(t_1), regardless of T or d0. Let
t=t_1. The contact equation gives
  4r sin^2(t/2)=delta^2-(1-r)^2,
and t<=asin(delta) by minimizing the contact cosine over r>0.
Also 1-r< u/3=delta/6: since r>=D-delta, we use
1-v<=u^2 and (2-sqrt(3))+u<=2-sqrt(3)+1/16<1/3.
Thus cos(t/2)>99/100 and
  (19/10)delta < 2sin(t) = d <= 2delta.
In particular d<1 and r>d (r>1-delta/6), so q-p adds no pair
at this label. The two ring gaps for d are at least d/D>
(19/10)*(8/9)*delta, as D<9/8. The cross angular gap lambda
satisfies
  2sin(lambda/2)=sqrt((d^2-(D-1)^2)/D)
    >sqrt(((19/10)^2-3/4)*(8/9))*delta > (159/100)delta
using D-1<sqrt(3)delta/2. In particular the cross angular
solution exists and lambda>(159/100)delta. All three gaps
are at most 2asin(d/2)<=2delta/sqrt(1-delta^2)
<(202/100)delta. Thus the within-ring gaps differ from the
cross gap by less than (43/100)delta<gamma. The directional
test again makes the shell graph a union of monotone paths.
All three gaps exceed alpha, since alpha=2asin(delta/2)
<=delta/sqrt(1-delta^2/4)<(101/100)delta.
Any core minimum edge has angular separation <=alpha, and
its endpoints cannot belong to the same monotone d path.
There are therefore at least two such paths, and the shell
contributes <=N-2 d pairs. Adding at most four q-to-shell
pairs gives <=n, as requested.

OUTER TANGENCY (2gamma=beta). Here beta<=2asin(1/16)<pi/15.
Use e7cbc13: if either alternate cross label d3=f(3beta/2) or
d4=f(alpha+beta/2) occurs, its shell graph passes the directional
test and all three of its gaps exceed beta. If a shortest
triangle exists, its three bearings span beta, hence they
belong to three distinct alternate-label paths. Thus at most
N-3 shell edges plus five q incidences, as in inner tangency.
If neither alternate label occurs, every shortest triangle is
isolated, with the residual angular gap count at most the
number of residual vertices minus one if any remain.
If there is no shortest triangle, the gap count is <=N-1
regardless of the alternate labels (see e7cbc13).

In this outer case q always contributes at most three minima.
Indeed the outer tangency equation gives D=1/(c-sqrt(3)s),
where s=sin(beta/2) and c=cos(beta/2); hence D^2-delta^2>1
as in 3da8968. The B contact angle therefore increases to
gamma=beta/2 at r=1 and is strictly smaller when r<1. So q
has at most one B minimum contact, at most two A contacts,
and q-p cannot coexist with ring contacts at delta<=1/8.
This proves the claim when there is no shortest triangle.
When the alternates are absent, only three q-minimum contacts
need checking, since otherwise even N shell pairs suffice.
Then q contacts a B site. That site cannot be an end of a
shortest triangle: 3da8968 shows that, at fixed delta, the
difference t_1-t_D decreases as r increases to 1 whenever
D^2-delta^2>1 and both contact circles intersect. The hypotheses
here hold on [r,1] since there is a B contact at r and r<1.
Consequently t_1-t_D>=alpha-gamma>gamma. A triangle having
the contacted B as endpoint would require an A midpoint with
absolute angular bearing <=t_D+gamma<t_1, impossible by
the minimum-distance condition on q. Thus q touches the
nonempty residual graph, saving the one needed pair.

COROLLARY (all angular regimes at this scale). If delta<=1/8
then the one-exception case is settled without a restriction on
the cross gap. If the core has no cross minimum edge, its two
ring paths give <=N-2 shell edges, and adding q yields <=n
(pin contact at delta precludes all ring contacts). With a cross
minimum edge, loose non-tangent angles are covered by 75b8196,
and the tangencies by this checkpoint. In the tight case
2gamma<beta, the formula of 3da8968 gives
 D>1/(cos(beta/2)-sqrt(3)sin(beta/2)).
This implies beta<1/8: otherwise x=beta/2>=1/16 and
(16+sqrt(3))*tan(x)>1, giving
2sin(x)/(cos(x)-sqrt(3)sin(x))>1/8, contrary to delta<=1/8.
The denominator is positive, since beta=2asin(delta/(2D))
and delta<=1/8. Therefore 3da8968 applies.

The general conjecture and larger near-pin scales remain open.
The replay verifies the numerical inequalities across the interval.
*/
let samples=0;
for(let i=1;i<=500;i++){
 const d=i/4000,u=d/2,v=Math.sqrt(1-u*u),D=v+Math.sqrt(3)*u;
 const gamma=Math.asin(u),alpha=2*gamma;
 for(let j=0;j<50;j++){
  const r=D-d+(1-D+d)*j/50;
  const angle=R=>Math.acos(Math.min(1,(R*R+r*r-d*d)/(2*R*r)));
  const t=angle(1),tb=angle(D),z=2*Math.sin(t);
  const lambda=Math.acos((1+D*D-z*z)/(2*D));
  assert(tb<gamma && t>gamma && r>z && z>1.9*d && z<=2*d+1e-10);
  assert(lambda>alpha);
  for(const R of [1,D]){
   const tR=2*Math.asin(z/(2*R));
   assert(Math.abs(tR-lambda)<gamma&&tR>alpha);
  }
  samples++;
 }
}
assert(samples===25000);
let outer=0;
for(let i=1;i<=400;i++){
 const beta=i/4000,x=beta/2,s=Math.sin(x),c=Math.cos(x),D=1/(c-Math.sqrt(3)*s);
 const delta=2*D*s,alpha=2*Math.asin(delta/2);
 if(delta>1/8)continue;
 for(let j=0;j<25;j++){
  const r=D-delta+(1-D+delta)*j/25;
  const angle=R=>Math.acos(Math.min(1,(R*R+r*r-delta*delta)/(2*R*r)));
  assert(angle(D)<x && angle(1)-angle(D)>=alpha-x-1e-10 && angle(1)>angle(D)+x);
  outer++;
 }
}
assert(outer===10000);
console.log({inner:samples,outer});
