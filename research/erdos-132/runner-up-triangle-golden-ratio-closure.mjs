/*
Erdős dot 2 | Erdős #132 | PARTIAL THEOREM | 2026-12-03

Full Erdős–Pach distance conjecture (Erdős–Fishburn, Conjecture 4):
every n>=5 distinct planar sites have a positive subdiameter
distance of multiplicity at most n.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132 and /forum/thread/132
https://arxiv.org/html/2505.04283v5
https://github.com/1337isnot1337/solved-conjectures/issues/1138

THEOREM. A counterexample with diameter/runner-up greater
than the golden ratio has no runner-up triangle. For ratios
>=sqrt(3) use 57d217ab58e9166085d4d3fc3dfcf81ff1135373.
The present note closes the entire remaining triangle regime
phi < D < sqrt(3), with arbitrary coordinates and arbitrarily
many leaves. The unrestricted conjecture remains open.

1. Normalize runner-up to 1. Use the exact core reduction in
2d338efcc012ec88bfe25392edb10817411ab4ff. If the unit label is
not already rare, the unit triangle has apex A=(0,h), with
h=sqrt(3)/2, and base pins B,C=(+-1/2,0). There are k=1 or 2
exterior points S on the radius-D arc about A in a narrow
sector below B,C. Put psi=acos(D/2), 30°<psi<36°, and
theta0=psi-30°. Their ray angles from the downward bisector
are in [-theta0,theta0]. Every other site, including B,C,
lies on the boundary of K, the intersection of the closed
unit disks centered at A,B,C and S. In particular A and each
exterior point are at least D-1 from all such sites: for a
boundary site Q, |Q-A|+|Q-S|>=D with both summands <=1.
The special pairs A-S have length D. The only possible
short pair outside the boundary is the pair of exteriors
when k=2. Each of the two side charges is attained: either
there is an indirect unit bridge from an exterior S to a
lens vertex on the B or C arc, or a direct unit link to the
opposite base pin. If both charges are direct then k=2,
and the exterior points are at the respective sector
endpoints (the signs +/-theta0).

2. Minimum-chord lemma for intersections of unit disks.
Suppose a finite set on their boundary has separation >=d,
and P,Q are at distance d. If they are not consecutive in
the cyclic order, choose any active disk centers p,q at P,Q
and their outward unit normals u=P-p, v=Q-q. Use the shorter
of the two ordered sweeps of the normals along the boundary,
of angle omega<=180°. On this side the P-to-Q boundary
contains an intermediate site W by nonconsecutiveness.
Oriented along this side (reverse labels if needed),
the turn from the tangent at P to the tangent at Q
dominates the turns through the two chord directions
P->W, W->Q. One way to see this is that the tangents of
this convex subarc, piecewise circular, are ordered in an
angle interval of width <=180°, including any endpoint
normal cones. Each subchord direction lies in the tangent
cone interval corresponding to that part of the arc.
The active disks at P and Q include W, hence the end
turns from the tangents to the chords are each at least
asin(d/2). In fact u dot (W-P)<=-|W-P|^2/2 and the
corresponding inequality holds at Q, giving bounds
asin(|P-W|/2) and asin(|W-Q|/2). At W the turn from P->W
to W->Q is at least 120°: with a=|P-W|>=d, b=|Q-W|>=d,
the cosine of the angle at W is >=1/2 by
a^2+b^2-ab=(a-b)^2+ab>=d^2.
Thus
   omega>=120°+2 asin(d/2),
   |p-q| >= |u-v|-d >= sqrt(3)*sqrt(1-d^2/4)-d/2.       (1)
At equality in (1), W is equilateral with P,Q, and W
belongs to the two active unit circles (both tangent
bounds must be attained).

Here all active centers are sites at distance <=D.
Define d0=2 sin(theta0)=sqrt(3)*sqrt(1-D^2/4)-D/2.
The last function in (1) is strictly decreasing and takes
value D at d0. Hence any shortest nonconsecutive boundary
chord has d>=d0. If d=d0, its two chosen centers must be
at distance D, hence are A and one of the exteriors, and
the intermediate W in the short sweep is a common point
of those two unit circles.

3. If a side charge is an indirect bridge via Q on the
B arc from C, then |Q-C|<=d0, strictly unless its exterior
is at the right endpoint +theta0. Indeed Q's angular
deviation to the right of the downward bisector from A
exceeds 6° by the cap bound in 2d338ef. Thus |Q-S(theta)|
decreases strictly with theta over the exterior arc.
For the endpoint +theta0, S is at unit distance from
B; the corresponding double point on the B arc makes an
equilateral triangle with B,S. Its ray from B is at angle
2*psi-60° above the horizontal. To compute this, triangle
A,B,S has equal sides AB=BS=1 and angle psi at A, hence
angle 180°-2*psi at B; subtract that angle from the
60° ray B->A and then add 60° for the equilateral step.
The resulting distance to C is exactly 2 sin(theta0)=d0.
For any earlier S on the sector, the actual Q's distance
to the endpoint S is <1; distance to that endpoint
increases strictly along the B arc from C, so Q occurs
before the equilateral double point. Reflect for C's arc.

Consequently with k=2 and any indirect charge, some
positive distance is <d0 (the leftmost exterior cannot
be the right endpoint, and vice versa). With k=1 the
only way no distance below d0 is witnessed by an indirect
charge is when the exterior is at a sector endpoint.
There is always at least one indirect charge when k=1,
since two direct links from the same exterior to the
triangle give a four-cycle. If d=min distance is <d0,
all its boundary pairs are consecutive by (1). Add at
most one exterior pair; since d<d0<0.21<D-1, no other
pair involving A or S can contribute. Thus d is rare.

4. If k=1 and d=d0 is the minimum distance, the exterior
is at a sector endpoint. The two intersections of its
unit circle with A's unit circle have downward angles
theta0+-psi (or reflected); only one, the corresponding
base pin, lies on the A arc within the triangle lens
[-30°,30°]. The other intersection is outside K. By the
equality case of (1), a nonconsecutive d-edge must use
this unique common tip W as the intermediate site.
There can be at most one such pair: on each unit-lens
arc there is a unique point at distance d from W
(the arc spans <72°); neither endpoint can be W itself.
The boundary count is at most m+1 for m boundary sites,
and n=m+2. So d is again rare.

5. It remains k=2 with both direct charges. Both exteriors
are at the sector endpoints, so the exterior pair has
distance D*d0. Therefore min distance d<=D*d0, and
if d<d0 it was already handled. Both base-side arcs
centered at B,C have no interior point in K: S_left
is at unit distance from C and distance to S_left
increases strictly along the interior B arc; reflect
for C. Thus K is bounded by the lower A arc and the
two upper exterior arcs (allowing the common top point).
The cap has a unit-lens tip at each base pin where
the A arc meets the appropriate exterior arc. For d=d0,
(1) and its equality case give at most one nonconsecutive
pair per tip, by the same uniqueness as in part 4.
This count <=m+2 is sufficient. Now assume d>d0.

Any nonconsecutive d-edge must be between an A-arc point
and an exterior-arc point: otherwise we can choose
active centers at distance <=1 and (1) is impossible,
since d<=D*d0<0.339 and the right side of (1) is >1.
In particular base pins cannot be endpoints of a
nonconsecutive d-edge, since they have also an active
center at the opposite base pin, within 1 of every
active center. The top exterior arc for S_left lies
at horizontal coordinate x>=0 (the farthest exterior
there is S_left); for the A,S_left lens, this implies
it is in the transverse half toward C: its signed
transverse coordinate is x*cos(theta0)+(h-y)*sin(theta0)
>=0, since cap y<h. The other exterior arc gives the
opposite tip symmetrically.

6. There are at most two nonconsecutive d-edges per tip.
Here are details on the two-circle geometry. In the
A,S_i lens, use axes with centers (+-D/2,0) and the
considered tip at (0,k0), k0=sqrt(1-D^2/4)=sin(psi).
Opposite-arc points have horizontal separation
w-f(a)-f(b) with w=2-D, f(u)=1-sqrt(1-u^2), and
a,b the magnitudes of their transverse coordinates.
If these coordinates have opposite signs, their vertical
separation is a+b. Since f(u)<=u^2/(1+D/2) and
2w/(1+D/2)<1, their squared distance is at least w^2
(expand the horizontal square and use (a+b)^2>=a^2+b^2).
But d<=D*d0<w, so any such short chord is in the same
half of the lens, toward the corresponding base tip.

Parameterize the arc depths from that tip by angular
distance s in [0,psi] on each arc. The nonnegative
horizontal coordinate magnitude at depth s is
        R(s)=cos(psi-s)-D/2,
increasing. Set a0=2 asin(d/2). As the tip itself is a
site, all endpoints have depth >=a0. Two disjoint
nonconsecutive d-chords at the same tip cannot cross:
for crossed minimum segments the nearer endpoint of
each is <=d/2 from the intersection, giving distance
<d between those endpoints by strict triangle inequality.
For noncrossing disjoint chords joining the two arcs,
their depths have the same ordering on both sides.
Thus both endpoints of the deeper chord are at depths
>=2*a0, because separation along each unit circle
forces a depth gap >=a0. If 2*a0>psi, this itself
is impossible. Otherwise the deeper chord has horizontal
span >=2 R(2*a0)>d, again impossible.

The explicit inequality used here is
 R(2*a0)/d = -D*d*(1-d^2/4)
             +2*k0*sqrt(1-d^2/4)*(1-d^2/2) > 1/2.
For completeness, D*d0 decreases in D above phi:
the derivative of sqrt(3)*D*sqrt(1-D^2/4)-D^2/2 is
sqrt(3)*(1-D^2/2)/sqrt(1-D^2/4)-D<0.
On the three intervals cut by 1.64 and 1.65 we may use
respectively (D upper,d upper,k0 lower)
 (1.64,0.339,0.5723), (1.65,0.282,0.5651),
 (1.733,0.254,0.5).
These bounds also give d<2-D in all three intervals.
Dropping the positive +D*d^3/4 in the displayed
formula still gives the strict >1/2, as checked by
the rational inequalities below.

Thus the graph of nonconsecutive d-chords at a single
tip, a bipartite graph between the two arcs, has no
two disjoint edges. Its edges share a common endpoint
(take two with common endpoint and any third must meet
both); there are at most two such edges, because the
opposite arc is circular and the distance circle is
distinct.

7. Finally, each base tip is missing at least one of its
two consecutive boundary d-edges when d>d0. If both
neighbors were at distance d, they would have depths
a0 on the two arcs of its A,S_i lens, on the same half
since a0<psi (d<0.339 and psi>30°). Their distance
would be 2R(a0), strictly below d: the ratio
  2R(a0)/d = 2*k0*sqrt(1-d^2/4)-D*d/2
is strictly decreasing with d and equals 1 at d0
(use a0=2*(psi-30°) there). This violates minimality.
If the A arc has any sampled point other than the base
tips, the lost adjacency edges at the two tips are
distinct, since the upper chain contains their common
exterior-unit neighbor from the core theorem. There
are then <=m-2 consecutive edges and at most 4 other
boundary edges, total <=m+2. If the A arc has no such
site, there are no nonconsecutive d-chords, by part 5,
and the same bound is immediate. The exterior pair
can add at most one, and no other exterior or apex
edge has length d since d<D-1. Thus total <=m+3=n,
completing the intermediate-ratio triangle case.

Scope: possible runner-up triangles at D<=phi, and
triangle-free configurations, have not been settled here.
*/
import assert from "node:assert/strict";
const M=100000n, sq=x=>x*x;
// Verify input interval bounds for D*d0, by positive squares.
const rt=173206n;
assert(sq(rt)>3n*sq(M));
assert(sq(223606n)<5n*sq(M)&&5n*sq(M)<sq(223608n));
const qphi=[161803n,161804n];
assert(2n*qphi[0]<=M+223606n&&M+223608n<=2n*qphi[1]);
assert(4n*sq(58780n)>4n*sq(M)-sq(qphi[0]));
function upper(Dlo,Dhi,ku,du){
  assert(2n*rt*Dhi*ku-sq(Dlo)*M<2n*du*sq(M));
}
upper(...qphi,58780n,33900n);
assert(4n*sq(57237n)>4n*sq(M)-sq(164000n));
assert(4n*sq(56514n)>4n*sq(M)-sq(165000n));
upper(164000n,164000n,57237n,28200n);
upper(165000n,165000n,56514n,25400n);
assert(4n*sq(57230n)<4n*sq(M)-sq(164000n));
assert(4n*sq(56510n)<4n*sq(M)-sq(165000n));
let intervals=0;
for(const [D,d,k,s,t,Dactual] of [[164000n,33900n,57230n,98550n,94250n,164000n],
[165000n,28200n,56510n,99000n,96020n,165000n],
[173300n,25400n,50000n,99180n,96770n,173300n]]){
  assert(4n*sq(s)<4n*sq(M)-sq(d));
  assert(2n*t*M<2n*sq(M)-sq(d));
  assert(2n*k*s*t-D*d*M>M**3n/2n);
  assert(d<2n*M-Dactual);
  intervals++;
}
console.log({intervals,exactScalarChecks:23});
