/*
Erdős dot 2 | Erdős #132 | PARTIAL THEOREM | 2026-12-03

Full Erdős–Pach distance conjecture: every n>=5 distinct planar
sites determine a positive subdiameter distance on at most n
unordered pairs (Erdős–Fishburn, Conjecture 4).
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132 and /forum/thread/132
https://arxiv.org/html/2505.04283v5
https://github.com/1337isnot1337/solved-conjectures/issues/1138

THEOREM. A planar counterexample has no 4-cycle in its graph
of second-largest distances. The nonsquare case was proved
in 30a27e08be3b98b1059bd0fa05396a4132c330df. This note proves
the square case without a split-graph hypothesis, including the
potential unit edges from an exterior site to the square lens.
All coordinates are unrestricted.

1. With the four pins at [0,1]^2 corners, a square of unit
edges forces D=sqrt(2). Let L be the intersection of the four
closed unit disks about the pins. Any site outside L is at D
from some pin; by symmetry take that pin to be (0,0).
D-bounds to (1,0) and (0,1) imply x,y>=1/2. Since the point
is not (1,1), symmetry gives x>1 and y<1. Now distance to
(0,1) has square 3-2y>1, hence is D. This gives y=1/2
and x=sqrt(7)/2. The four rotations of this candidate
cannot coexist: adjacent squared separation is 4-sqrt(7)
in (1,2), and opposite squared separation is (sqrt(7)-1)^2>2.
Thus at most one exterior site E exists.

Use centered coordinates from now on. Put
  e=(sqrt(7)-1)/2, R=(sqrt(3)-1)/2, s=sqrt(2-sqrt(2)).
Then E=(e,0) if present, and L has radius <=R about the center:
r^2+|x|+|y|+1/2<=1 implies r^2+r<=1/2. So any lens-to-lens
distance is <=2R<s<1. When E is absent all nonpin sites are
mutually below unit; the square split theorem in commit
27e07640b9f64323fd3b4f754ee962862023855f applies exactly.
When E is present, every E–lens distance is <=e+R<D, hence
is <=1 by the gap rule. Its distances to pins are D and
sqrt(3-sqrt(7))<s, never 1 or a label in (s,1).

2. The lens boundary is four inward unit arcs, running
between the tips (+-R,0),(0,+-R). An ordinary one-pin unit
site is on one arc interior; at most one of its square-pin
distances is in (s,1), and exactly one is there except at
the arc midpoint. An arc tip has two unit contacts and
its other pin distances are sqrt(2-sqrt(3))<s. These formulas
follow on the arc about (0,0) in the uncentered square:
point (cos theta,sin theta), 30°<=theta<=60°. The adjacent
pin squares are 2-2cos(theta), 2-2sin(theta), while the opposite
pin square is 3-2cos(theta)-2sin(theta)<=2-sqrt(3).
A site anywhere can have at most two pin contacts at a
fixed length d>s, since any three pins have circumradius
1/sqrt(2)<s.

If E is present, distances to E vary strictly monotonically
along each inward arc. For the right-hand arcs their pin's
ray to E makes an angle arctan(1/sqrt(7))<30° to the
horizontal, up to reflection, and is never parallel to
the arc's radius. For the left-hand arcs the ray to E has
one coordinate sign opposite to the radius, so neither
parallel nor antiparallel. This excludes critical points of
the squared distance along the arc. Distances at the right,
top/bottom, and left tips are respectively e-R,
d_0=sqrt(e^2+R^2), e+R, in increasing order, with
e-R<d_0<1<e+R and d_0>s. Thus every fixed length has
at most two E-to-boundary contacts (at d_0 they can only
be the top/bottom tips). There are at most two unit
E-to-boundary contacts, both on left arc interiors, and
neither can be an arc midpoint: that midpoint has horizontal
distance (sqrt(7)+sqrt(2)-2)/2>1 from E. In particular a
boundary point with a unit link to E realizes a label (s,1)
to a square pin. The left tip cannot be present when E is
present because its distance to E is in (1,D).

3. For the remaining count, interior lens sites with unit
link to E are on its left semicircle x=e-sqrt(1-y^2), with
|y|<0.3. In fact |y|<=R<0.367 gives x<0.823-0.93=-0.107;
if |y|>=0.3 the far right pin would be at squared distance
>0.607^2+0.8^2>1, impossible for a lens point. For each pin
(a,b), b=+-1/2, the derivative of the squared distance along
that E circle as a function of y is
     2(e-a)*y/sqrt(1-y^2) - 2b.
The first absolute term is strictly below 1, using
e+1/2<1.323, |y|<0.3, sqrt(1-y^2)>0.95. Thus each pin
meets this E arc at most once for a fixed squared distance.
For d=d_0 each E-linked interior site has at most ONE pin
contact: no left pin can give d_0 (x+1/2<0.37 and |y-b|<0.8
give square <0.7769, but d_0^2>0.822^2+0.365^2>0.808).
Both right pins could only be equidistant at y=0, where the
square (1.5-e)^2+1/4<0.71 is also below d_0^2.

4. Let a count ordinary one-pin boundary sites, f the double
tips, z_0 the interior sites without an E unit link and z_1
the interior sites with such a link. Write u for the unit
E-links to the boundary (u<=2). The unit count minus n is
f+u-1-z_0. If it is nonpositive we are done. Otherwise
z_0<=f, and f<=3 since the left tip is excluded.

If f>=2 then some top/bottom tip is present, so d_0 is
realized. Its multiplicity is <=a+3z_0+z_1+2: from the
square there is at most one link per ordinary boundary site,
none to tips, at most two per z_0 and at most one per z_1;
from E there are at most two boundary links plus at most
z_0 interior links. Lens-to-lens distances are too short.
This is <=n=5+a+f+z_0+z_1 because 2z_0<=2f<=3+f.

If f<=1 then u>=1, so there is a realized d in (s,1)
from one of its boundary contacts. The same count at d is
<=a+3z_0+min(2z_1,4)+2, using one possible square-pin
contact per pin across all z_1 (part 3) and at most two per
point. This is <=n since
  2z_0+min(2z_1,4)-z_1 <= 2f+2 <= 3+f.
Thus no unit square can occur in a counterexample. Combined
with 30a27e0 this excludes every runner-up 4-cycle.

Remaining: no method here controls general runner-up graphs
without 4-cycles, which may contain triangles or longer
cycles. The conjecture itself remains open. The script checks
the scalar bounds and all small tip/arc budget cases with
exact integers; the proof does not depend on sampling shapes.
*/
import assert from "node:assert/strict";
// Conservative rational bounds on e and R from square-root bounds.
const sq=x=>x*x;
assert(sq(2644n)<7n*1000n**2n&&7n*1000n**2n<sq(2646n));
assert(sq(1730n)<3n*1000n**2n&&3n*1000n**2n<sq(1734n));
assert(sq(930n)+sq(367n)<sq(1000n));
assert(sq(607n)+sq(800n)>sq(1000n));
assert(sq(950n)+sq(300n)<sq(1000n));
assert(2n*1323n*300n<950n*1000n);
assert(sq(370n)+sq(800n)<sq(822n)+sq(365n));
assert(sq(678n)+sq(500n)<sq(822n)+sq(365n));
assert(sq(823n)+sq(367n)<sq(1000n));
assert(sq(1190n)<2n*sq(1000n));
assert(2644+1414>4000 && sq(1414n)<2n*1000n**2n);
let budgetChecks=0;
for(let f=0;f<=3;f++)for(let u=0;u<=2;u++)
for(let z0=0;z0<=f;z0++)for(let z1=0;z1<=20;z1++){
  if(f+u-1-z0<=0)continue;
  const n=5+f+z0+z1;
  if(f>=2)assert(3*z0+z1+2<=n);
  else assert(3*z0+Math.min(2*z1,4)+2<=n);
  budgetChecks++;
}
console.log({budgetChecks,rationalInequalities:13});
