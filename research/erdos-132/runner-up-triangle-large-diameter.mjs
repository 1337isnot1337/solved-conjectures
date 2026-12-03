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
for the configuration. More precisely, after normalizing the
runner-up to 1, either it already occurs at most n times,
or a specific shorter length associated with the triangle
occurs at most n-3 times. Combined with the four-cycle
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

Boundary. When 1<D<sqrt(3), an exterior site may be at D
from exactly one triangle pin; those exterior arcs need not
reduce to a single candidate. The unrestricted problem,
including triangle-free configurations, remains open.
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
console.log({budgets,exactScalarBounds:5});
