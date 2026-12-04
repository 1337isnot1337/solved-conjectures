/*
Erdős dot 2 | #132 | PARTIAL: four-cover trapezoid with exterior sites.
Original: https://doi.org/10.1016/0166-218X(94)00046-G, Conjecture 4
Status: https://www.erdosproblems.com/132
Discussion: https://www.erdosproblems.com/forum/thread/132
Issue: https://github.com/1337isnot1337/solved-conjectures/issues/1138

Use a four-vertex cover K of the graph of lengths 1,D. Its
noncover Q is strictly short (all pairs <1). Suppose K has
three unit sides, two disjoint D edges and one short side,
as in the last case of df999d1 (which assumed no exterior
Q sites). The following extends that result to all even
orders and to all odd orders except an explicit residual
pattern. No general four-cover or full #132 claim.

The same coordinates as df999d1 apply independently of any
exterior sites:
  A=(0,0), B=(1,0), C=(1-s,h), E=(s,h),
  h=sqrt(1-s^2), 0<s<1/2, t=1-2s, D=sqrt(2-2s).
Here AC=BE=D and CE=t. Let W be the common unit disk lens.
Let o=|Q outside W|, z the number of sites inside W without
unit links, Y the unit-active sites inside W, and j their
unit incidence surplus (sum of unit degree minus one).

1. Every exterior site has at most one unit link.
For a double unit site on AB, the upper tip U belongs to W,
whereas the lower tip is farther than D from C by its
vertical separation h+sqrt(3)/2. For a double on CE, the bottom
tip T belongs to W; the top tip has height h+sqrt(1-t^2/4)>D.
For AE the right intersection R is in W; the other has
x=s/2-(sqrt(3)/2)*h<-1/2 and hence distance >D from B.
The BC check reflects this. For AC, the two intersections
are B and (-s,h) by reflection in AC (or direct distance
checks); the latter has squared distance 2+2s>D^2 from B.
The BE case reflects this. Thus all doubles in Q have to be
among the four lens corners U,T,R,L, which each have exactly
two units by the lens description in df999d1.

2. At most one exterior site can have any unit link.
We classify the mixed unit–D intersections; only a pair of
reflected candidates remains and their mutual distance >1.
Interpret angles below in degrees; put
  eta=acos(D/2) in (45,60),
  psi=acos(1/(2D)) in (60,75),
  phi=acos(s) in (60,90), delta=180-2psi.
We use 2eta=180-phi. Bearings are absolute from the positive
horizontal, not modulo when compared in a single quadrant.
It suffices by reflection to examine radius D about A or E.

Radius D about A, unit about B: the bearings are +/-eta.
The plus ray gives C, a forbidden collision, and the minus
point exceeds D from C by angular separation 2eta>60
as both are on the radius-D circle about A.

Radius D about A, unit about E: the bearings are phi+/-eta.
The plus one exceeds psi and lies below 180, so exceeds D
from B. The minus one is the only remaining candidate; its
coordinates are (1+s*t,h*t) from the addition formulas.
Its reflection x -> 1-x has separation 1+2*s*t>1, so these
cannot both occur in Q.

Radius D about A, unit about C: the bearings are eta+/-delta
because the unit chord on the D circle has angle delta.
The plus one exceeds psi since eta+180>3psi, so exceeds D
from B (the bearing is <180). For the minus one, the gap
from AE is phi-eta+delta. It lies in (0,180) and exceeds psi.
For this last strict inequality, phi-eta+180-3psi is zero
at D=1 and strictly increases for D>1. In radians the
derivative is the sum of D/h=sqrt(2/(1+s)) and
1/sqrt(4-D^2), minus 3/(D*sqrt(4D^2-1)). The two positive
terms increase while the subtracted term decreases; their
difference starts at zero. Thus that candidate exceeds D
from E.

Radius D about E, unit about A: the known intersection B
and its reflection across AE are the choices. The reflected
one has A bearing 2phi, whose chord from B on the A unit
circle exceeds sqrt(3)>D. Radius D about E, unit about C:
B again, or its reflection in CE with height 2h>D, invalid.

Radius D about E, unit about B: use bearings on the unit
circle about B. They are 180-eta +/- psi because BE has bearing 180-eta.
The minus branch has angular gap eta+psi from BA, hence
distance >D from A because 3eta+psi>180. The plus branch
has gap phi-eta+psi from BC, in (0,180). This is greater
than the unit chord angle 180-2eta for length D since
phi+eta+psi>180. That last sum starts at 180 at D=1 and
its derivative in radians is D/h-1/sqrt(4-D^2)+
1/(D*sqrt(4D^2-1))>0. Thus it exceeds D from C.
These are all cases.

3. Dual lens obstruction to j=4.
If j=4, all four lens corners U,T,R,L belong to Q by part 1.
Let W* be the intersection of the closed unit disks centered
at those four corners. It contains all four anchors. Also
every other Q point lies strictly inside since Q pair
distances are <1. We show W* is contained in each closed
radius-D disk about an anchor, ruling out D links from any
of those interior points.

The boundary arcs of W* are AB on the U circle, BC on the
L circle, CE on the T circle, and EA on the R circle. To see
each exactly, intersect the unit circle with the other
three disks: the feasible portion lies in a single closed
minor arc (intersection of angular intervals of width <pi).
The indicated adjacent anchors are included, each a
transverse contact with another circle, hence the endpoints.
These arcs exhaust the boundary. For any fixed anchor,
maximum distance from it is attained on the boundary and,
on its incident arcs, at the other endpoint (arc length
in angle <pi). On an arc with center V not incident to
the anchor P, an interior maximum would require the arc
to contain the ray V+(V-P)*u for positive u: this follows
by maximizing (V-P) dot the outward unit radial vector.

By reflection only P=A or E needs checking. Write
  H=sqrt(3)/2, k=sqrt(1-t^2/4),
  R=(r_x,r_y)=(s/2+H*h,h/2-H*s), L=(1-r_x,r_y).
For A on the opposite T arc, the angles theta from T to
the arc satisfy sin(theta)>=H, |cos(theta)|<=1/2. The
derivative of (T-A) dot (cos(theta),sin(theta)) is
-(1/2)*sin(theta)+(h-k)*cos(theta)<0, so there is no
interior maximum. On the L arc the rays from L to B and C
have angular bearings -rho and 60-rho, where rho=arg R
in (0,30). The positive-x, positive-y vector L-A is
counterclockwise of the upper endpoint since
(C-L) cross (L-A)=H*(1-s)-h/2>0 (square the inequality).
It cannot point into that arc.

For E on the U arc, whose bearings are [-120,-60], the
ray U-E points more shallowly down/right (its bearing
is >=-30 since (h-H)/(1/2-s)<=1/sqrt(3) by the derivative
bound on sqrt(1-s^2)). On the L arc, the negative-y vector
L-E is clockwise of the B endpoint since
(L-E) cross (B-L)=h*r_x-(1-s)*r_y>0: here
h>=H, r_x>=H, r_y<=1/2 and 1-s<1. Both vectors are in
the lower half-plane, so the strict cross sign identifies
the correct order. Thus none of the four opposite arcs
has an interior maximum. All corners of W* are anchors
and their pair distances are <=D, proving the assertion.
An interior point cannot attain D, by moving slightly
farther from that anchor while still in W*. In particular
if an exterior site exists, j<=3.

4. Consequences and remaining pattern.
Let p be the number of unit-active exterior Q sites,
with p<=1. Runner-up multiplicity is exactly
  m(1)=3+(n-4-o-z)+j+p.
If m(1)>n and o>0, then o+z<=2. If o+z=2 then p=1,
j=3, and one fixed reflected mixed site from part 2 is
present. For n=11, Q has seven sites and at most three
short labels in a counterexample, since at least two D
pairs already occur in K. Erdős–Fishburn's classification
(https://doi.org/10.1016/0012-365X(95)00153-N, Theorem 1)
makes Q regular seven or regular six plus center. The
circumradius is <1; if the center of the regular six had
a unit link, its anchor unit disk tangent at that center
would exclude at least three vertices of the regular six.
That contradicts o<=2. Hence there are at most 8 unit
incidences to K in either case, and m(1)<=11. n=12 cannot
have |Q|=8 and at most three short labels by the same
classification; n<=10 use §4.4 of
https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension .

For n>=13 the strictly convex Y has n-4-o-z points and
only lengths <1. The global short-label budget is
floor((n-5)/2). If o+z<=1, this meets or falls below the
Altman bound floor(|Y|/2); the same holds when o+z=2
and n is even. Equality (Altman–Fishburn,
https://doi.org/10.1016/0925-7721(94)00020-V;
https://arxiv.org/html/2505.04283v5 §2.1) makes Y cyclic
with radius <1 since |Y|>=8 in the indicated ranges.
Then Y has at most eight total unit incidences, and
m(1)<=3+8+1=12, contradiction.

Thus beyond df999d1 the only residual trapezoid pattern is
odd n>=13, o+z=2, p=1, j=3. Arbitrary four-covers are
not reduced to the trapezoid when exterior sites exist.

Supplemental replay tests the classifications and dual
arc monotonicity on a parameter grid, not a substitute
for the continuous argument.
*/
import assert from "node:assert/strict";
const H=Math.sqrt(3)/2,dist=(p,q)=>Math.hypot(p[0]-q[0],p[1]-q[1]);
const rot=(x,y,l)=>[x*Math.cos(l)-y*Math.sin(l),x*Math.sin(l)+y*Math.cos(l)];
let checked=0;
for(let i=1;i<12000;i++){
  const s=i/24000,t=1-2*s,h=Math.sqrt(1-s*s),k=Math.sqrt(1-t*t/4),D=Math.sqrt(2-2*s);
  const A=[0,0],B=[1,0],C=[1-s,h],E=[s,h],K=[A,B,C,E];
  const R=[s/2+H*h,h/2-H*s],L=[1-R[0],R[1]],U=[.5,H],T=[.5,h-k];
  const P=[1+s*t,h*t];
  assert(Math.abs(dist(A,P)-D)<1e-12 && Math.abs(dist(E,P)-1)<1e-12 && P[0]>1);
  const eta=Math.acos(D/2),psi=Math.acos(1/(2*D)),phi=Math.acos(s);
  assert(phi-eta+Math.PI>3*psi && phi+eta+psi>Math.PI && 3*eta+psi>Math.PI);
  for(const [V,a,b] of [[U,A,B],[L,B,C],[T,C,E],[R,E,A]]){
    const x=a[0]-V[0],y=a[1]-V[1],X=b[0]-V[0],Y=b[1]-V[1];
    const d=Math.atan2(x*Y-y*X,x*X+y*Y);
    for(let j=1;j<10;j++){
      const z=rot(x,y,d*j/10),q=[V[0]+z[0],V[1]+z[1]];
      assert(Math.max(...K.map(p=>dist(p,q)))<=D+1e-11);
      checked++;
    }
  }
}
console.log({checked});
