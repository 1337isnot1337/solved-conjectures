/*
Erdős dot 2 | Erdős #132 | PARTIAL THEOREM | 2026-12-03

Full Erdős–Pach distance conjecture: every n>=5 distinct planar
sites determine a positive subdiameter distance on at most n
unordered pairs (Erdős–Fishburn, Conjecture 4).
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132 and /forum/thread/132
https://arxiv.org/html/2505.04283v5
https://github.com/1337isnot1337/solved-conjectures/issues/1138

THEOREM. Write D for diameter divided by runner-up distance.
If D>=sqrt(3), any runner-up triangle proves Erdős #132
for the configuration. More precisely, in the four-cycle-free
case, either the normalized runner-up 1 already occurs at
most n times, or a specific shorter length associated with
the triangle occurs at most n-3 times. Combined with the four-cycle
theorem ce5f0066ba521ef87a07ddfc3f4421c51f885ad8, any
counterexample in this scale range has runner-up girth >=5.
The proof is geometric, for arbitrary real coordinates.

1. Assume no unit four-cycle, since otherwise #132 is known
by that theorem. Let unit triangle pins be A=(-1/2,0),
B=(1/2,0), C=(0,h), h=sqrt(3)/2, and L their closed unit
lens (Reuleaux triangle). No outside site can have two unit
links to the pins: either two pins with their third triangle
neighbor and this site would form a four-cycle.

We use that L has diameter 1 and that a unit pair in L
contains a pin. Here is a short proof. On the unit boundary
arc centered at C, for each outward unit radial direction v
between A-C and B-C (a 60-degree arc), the support maximum of
Y dot v on L is at C+v. The support minimum is uniquely at C:
the other two unit disk constraints give
 (Y-C) dot (A-C) >= |Y-C|^2/2
and the same for B-C, so positive combinations give the
claim. Rotation gives three such blocks of 60 degrees and
their opposite directions complete the circle of normals.
Thus L has constant width 1 in every direction; if any
two sites attain distance 1, in their difference direction
one extremum is a pin. It follows that all nonpins of L
are pairwise at distance <1. If all sites lie in L the
unit count is at most 3+(n-3)=n.

2. Every outside site is at D from at least one pin. If
it is at D from A and at most 1 from each of B,C, the two
latter constraints require, in the polar angle theta of
P-A, cos(theta)>=D/2 and cos(theta-60°)>=D/2.
For D>=sqrt(3) this is possible only at equality and
theta=30°, making BOTH distances to B and C equal 1,
already excluded by the no-four-cycle assumption.
So every exterior site is at D from at least two pins.

Those at D from A and B have x=0, y=+-t with
t=sqrt(D^2-1/4). The negative choice has distance >D from C,
so the only candidate is E=(0,t). Write r=t-h; then
D^2=1+2hr+r^2, and r>=sqrt(11)/2-h>0.78. Since
r<D and E-C must be <=1 or D, feasibility implies r<=1.
The other two possible exterior sites are rotations of E
about the triangle center. Two such candidates cannot
coexist: their squared separation is (1+sqrt(3)*r)^2,
strictly above D^2 for r>0. Thus E is the only exterior
site, after rotating the triangle if necessary.

3. On the open boundary arc of L centered at C, every
point has distance >D from E: if Q=C+v, then v_y<-h and
|Q-E|^2=r^2+1-2r*v_y>D^2. So this arc has no new sites.
On the arc centered at A from B to C, the angle of E-A
exceeds 60°, hence the distance to E strictly decreases
from D at B to r at C as the arc angle increases from 0
to 60 degrees. Reflection gives the same statement on
B's arc. In particular a lens site other than the triangle
pins that is at D from E is not on any boundary arc and
has no unit link to any pin (nor to E). Also at most two
lens nonpins can be at unit distance from both E and a
pin: when r<1 each of A's and B's arcs supplies at most
one such site; at r=1 there are none.

Write m=n-4 for lens nonpins. If r=1, E joins C and the
at most one unit edge per nonpin gives total <=4+m=n.
If r<1, then E has no unit links to the pins; each nonpin
supplies at most one unit link unless it is one of the
two double sites just identified. If any nonpin supplies
no unit link the total is <=3+m+2-1=n. Thus to continue
in the regime with unit multiplicity >n all nonpin sites
must have a unit link, and in particular none can be at D
from E. They all lie in the cap L intersect the closed
unit disk about E.

4. This cap has diameter <r. In fact y>=t-1>0.65 from E's
disk and y<=h<0.87 from the A,B lens. Those disks also give
|x|<=sqrt(1-y^2)-1/2<0.27. Thus the squared cap diameter
is at most 0.54^2+0.22^2<0.78^2<r^2. In particular the
cap includes C but not A or B. The realized distance r=E-C
is strictly below 1. Count its realizations. There is no
pair within the cap, and the only r-pair among A,B,C,E
is E-C. Each lens nonpin attached at unit distance to A
or B is on the corresponding open arc, hence has distance
strictly above r from E by monotonicity, and is too close
to C; it can contribute at most one r-pair via the other
lower pin. Each remaining lens nonpin is unit-linked to
E, so any r-contact must be to A or B. Both would require
x=0, and then y=t-1 since E's upper intersection is beyond L.
At that point the square to A minus r^2 is
        1/4+(h+r-1)^2-r^2 = 2(1-h)(1-r)>0.
So at most one r-pair comes from each lens nonpin here as
well. The total is at most 1+m=n-3. This completes the proof.

EXTENSION TO DIAMETERS ABOVE THE GOLDEN RATIO.
For phi=(1+sqrt(5))/2<D<sqrt(3), a counterexample with a unit
triangle must have one or two single-D exterior sites on a single
radius-D circle arc. It cannot have a double-D exterior site. This is absolute
(no bound on the number of lens sites).

5. A site at D from exactly one pin A has polar angle in
[60°-psi,psi] measured from A->B in the original triangle
coordinates, with psi=acos(D/2)<36°, since its two other
pin distances are <=1. Thus its direction is within 6°
of the triangle angle bisector. Call this the A-sector.
A site in the A-sector has x>=-1/2+D^2/2, and by reflection
a site in the B-sector has x<=1/2-D^2/2. Their separation
is at least D^2-1>D because D>phi. Rotation treats every
pair of distinct sectors.

Double-D candidates are the same three as in part 2.
No two can coexist, by the same separation inequality.
A single-D site cannot coexist with a double-D one.
If they share A, rotate/reflect so the double candidate
is E=(0,t) from A,B. Its polar angle from A is
acos(1/(2D)) in (60°,75°), while the single-D angle is in
[24°,36°]. Thus their separation is <D (angle gap <60°)
and is minimized at the largest single-D angle psi.
Putting x=D^2, this minimum square is
     3x/2 - sqrt((x-1/4)*x*(4-x)).
It is >1: the difference of squares of 3x/2-1 and the
radical is (x+1)(x^2-3x+1)>0, and both compared expressions
are nonnegative. This gives a forbidden gap. If they do
not share A, put A=(0,h) above the two other pins at
height zero; the double candidate is (0,t) above A.
The single-D site's vertical coordinate is <=h-D*h
(its angle is within 6° of downward, with cosine >h).
Their vertical gap is >=r+D*h>D, since r>0.66 and
D*(1-h)<0.3. So coexistence is impossible.

6. The double-only exterior configuration is also ruled out
throughout this interval, using a sharper cap bound. Parts 2–3
and the unit-count reduction of part 4 apply unchanged,
but we need to prove the cap diameter is still <r.
We are in the case r<1. Here t>1.538, h<0.867, and r>0.671.
For y from t-1 to h, the cap's horizontal half-width
is bounded by min(f(y),g(y)), where
       f(y)=sqrt(1-y^2)-1/2,  g(y)=sqrt(1-(y-t)^2).
This follows using the A,B lens and E's disk (the omitted
constraint from C can only reduce the cap). The decreasing
f and increasing g agree exactly once, at a height y0.
That height is >0.58: if 0.58<t-1 this is immediate,
and otherwise at that height g<=sqrt(1-0.958^2)<0.29
while f>0.31. Put x0=f(y0)=g(y0)<0.315.
The cap lies in the closed radius-x0 disk about (0,y0).
For y<=y0, using g, the maximum squared distance to this
center is bounded by 1-(y-t)^2+(y-y0)^2, linear and increasing
in y, with value x0^2 at y0. For y>=y0, using f, the
bound f(y)^2+(y-y0)^2=1.25+y0^2-sqrt(1-y^2)-2*y0*y
is convex, so it suffices to check y0 and h. At h it is
(h-y0)^2<=x0^2: the function sqrt(1-y^2)-1/2+y-h is
concave on [0.58,h], is zero at h, and positive at 0.58.
This proves the disk bound, so the cap diameter
is <0.63<r. The r-distance count of part 4 now applies.

7. In the single-D case all exterior sites belong to one
A-sector S. Let its cardinality be k. They are mutually
below 1 since the arc width is <=12° and 2D sin(6°)<1.
Every lens site Q other than A is at distance strictly
less than D from every S-site. To see this, the direction
Q-A differs from the triangle bisector by less than 60°,
by the two unit disk inequalities with centers B,C (its
inner products with both triangle rays are positive).
The S ray differs from the bisector by <6°. The resulting
angle gap is <66°, with cosine >1/3>1/(2D). Since
0<|Q-A|<=1 this gives |Q-S|^2<D^2. Hence every such
pair is at most 1, by the gap rule. For fixed Q the squared
distance to a site on the S arc cannot have an interior
maximum (that would require an antipodal direction,
incompatible with angle gap <66°). Therefore only the
two extreme points of the occupied S arc can have unit
links to Q. Moreover from any fixed S-site the maximum
distance to A's inward unit arc is at B or C, since all
the inward arc's directions differ from the S direction
by <=36° and never by 180°. Interior points of A's arc
are thus strictly below 1 from S. No lens nonpin can
link by unit both to A and to S.

8. Improved count, including exact bicyclic core. Place A
at (0,h), B=(-1/2,0), C=(1/2,0) and write each exterior site
as S(theta)=(D sin(theta),h-D cos(theta)), -6°<theta<6°.
For any lens point other than A, y<=h+1-D cos(6°)<0.27,
since it is within 1 of the exterior sites. A lens point Q
on B's inward unit arc from C to A therefore has
x=sqrt(1-y^2)-1/2>0.46, y>=0, so the direction Q-A has
rightward angular deviation >6° from the downward bisector.
Consequently |Q-S(theta)| is strictly decreasing in theta
throughout the exterior arc. The same is true for C. Thus
a double site on B's arc (unit to B and an exterior site),
or a direct unit link to C, can only meet the leftmost
exterior point. Reflecting, double sites on C's arc and
direct unit links to B can only meet the rightmost exterior.

For a fixed exterior site, there is at most one double
site on B's arc: rays from B along its inward arc have
angles in [0°,60°] from the horizontal, while the ray from
B to S is strictly in the fourth quadrant (|S_x|<0.19).
The angle gap is in (0°,150°), so the distance increases
strictly along the B arc. Reflect for C's arc. Moreover
a direct unit link from the leftmost exterior to C
precludes a double on B's arc: the four vertices given
by the exterior, C, B, and the double site would form
a unit four-cycle. The analogous obstruction holds on
the other side. Thus there are at most two side charges
in total: on the right, either one B-arc double or one
direct exterior link to C; on the left, either one C-arc
double or one direct exterior link to B. This holds even
when there is only one exterior point and both extreme
roles refer to the same site.

If k>=2, only the two extremes can be unit-linked to any
lens site by part 7. They can have at most one common
unit neighbor by C4-freeness. In fact a common unit lens
neighbor is unpinned: write their angles as theta0+-delta,
with delta<6°, theta0 in (-6°,6°). The neighbor is on
their bisector line, at radial distance from A
    rho=D*cos(delta)-sqrt(1-D^2*sin(delta)^2).
The plus root is >1 and does not fit in L. The projected
bisector coordinate is positive (the minus root is
positive since D>1), so the displayed direction is
indeed down from A. We have D-1<=rho<0.76, using
D<sqrt(3) and sin(6°)<0.11. Hence |x|<0.084 and
0.10<y=h-rho*cos(theta0)<0.27. Its distances to B and C
are <sqrt(0.584^2+0.27^2)<1, and its distance to A is
rho<1. Thus it accounts for at most one extra unit edge
beyond the base budget of one edge per lens nonpin.

Let m be the number of lens nonpins. The unit count is
at most 3+m+2+(1 if k>=2, else 0), from the triangle,
the one-per-site charge, the two side charges, and the
possible common unit neighbor of the extremes. Since
n=3+m+k, every k>=3 gives a rare unit length. For k=1
or k=2, excess is at most one. To exceed n all bounds
must be attained: every lens nonpin has a unit link,
both side charges occur, and for k=2 the unpinned common
unit neighbor exists. All other lens sites are degree-one
leaves. There are no interior points off the boundary of
the common unit lens except for the excluded apex A:
any such linked nonpin lies on a circle of a triangle or
exterior point, and is in all their unit disks. The two
exterior points (if present) are mutually below unit.

In this regime the entire unit graph is connected and
has n+1 edges. Its 2-core is the triangle plus one unit
path with both endpoints in {B,C} and new internal sites.
If the endpoints are the same, this is a cycle joined
to the triangle at that endpoint. The path traverses
the one exterior point (k=1) or the two exterior points
and their common neighbor (k=2), and may traverse an
additional lens double site for either side charge.
This uses at most eight core sites. The characterization
leaves arbitrary single-link boundary leaves; it does not
yet supply the required rare subunit length for all of them.

Boundary. For phi<D<sqrt(3), the only surviving triangle
cases are these bicyclic graphs with one or two exterior
points and lens boundary leaves. For D<=phi multiple
exterior sectors are not excluded. Triangle-free and
unrestricted configurations remain open.
*/
import assert from "node:assert/strict";
const k=1000n, sq=x=>x*x;
assert(sq(1650n)<11n*sq(k)/4n);
assert(sq(870n)>3n*sq(k)/4n);
assert(1650n-870n===780n);
assert(sq(650n)+sq(770n)>sq(k));
assert(sq(540n)+sq(220n)<sq(780n));
let budgets=0;
for(let m=0;m<=200;m++)for(let linked=0;linked<=m;linked++)
for(let double=0;double<=Math.min(2,linked);double++){
  const n=m+4,unit=3+linked+double;
  if(linked<m)assert(unit<=n);
  if(unit>n)assert(linked===m&&double===2&&1+m===n-3);
  budgets++;
}
let mixedBudgets=0;
for(let m=0;m<=100;m++)for(let k=5;k<=30;k++)for(let b=0;b<=2;b++){
  // b counts direct S-to-pin links; each such extreme
  // loses one available double-site charge.
  assert(3+m+1+b+(4-b)<=3+m+k);
  mixedBudgets++;
}
// Rational bounds used in the sharpened box-to-disk argument.
assert(sq(1538n)+sq(500n)<(3n*sq(k)+2236n*k)/2n);
assert(sq(958n)+sq(290n)>sq(k));
assert(sq(580n)+sq(810n)<sq(k));
assert(sq(580n)+sq(815n)>sq(k));
assert(310n+580n>867n);
assert(sq(460n+500n)+sq(270n)<sq(1000n));
assert(1618n*990n>1597n*1000n); // height cap with h<0.867
assert(sq(584n)+sq(270n)<sq(1000n));
assert(sq(981n)+3n*sq(110n)<sq(1000n));
assert(sq(1733n)>3n*sq(1000n));
assert(1733n-981n<760n);
let coreBudgets=0;
for(let k=1;k<=5;k++)for(let m=0;m<=100;m++)for(let linked=0;linked<=m;linked++)
for(let side=0;side<=2;side++)for(let common=0;common<=Number(k>=2);common++){
  const n=3+m+k, bound=3+linked+side+common;
  if(k>=3)assert(bound<=n);
  if(bound>n)assert(k<=2&&linked===m&&side===2&&common===k-1&&bound===n+1);
  coreBudgets++;
}
console.log({budgets,exactScalarBounds:16,mixedBudgets,coreBudgets});
