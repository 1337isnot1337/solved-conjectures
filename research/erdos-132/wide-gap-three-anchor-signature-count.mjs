import assert from "node:assert/strict";
/*
Erdos #132 (Erdos–Pach, Erdos–Fishburn Conjecture 4), partial.
Primary statement: https://doi.org/10.1016/0166-218X(94)00046-G
Catalogue: https://www.erdosproblems.com/132
Previous bound: c56427a803a52ae9db28cca7781896cecba3b9b9.

Theorem. Let D>L>r be the largest three distances. Suppose
D<=2r and L>sqrt(3)r, and the largest set of mutually >r points
has size three. Then m(r)<=60, improving the previous bound of
285 in this range. The proof does not settle smaller gaps or
the remaining orders below the sufficient cutoff.

Scale r=1. Fix three mutually long anchors. A point's short
signature is the set of anchors within distance 1, including
itself when it is an anchor. The signature is nonempty by
maximality and has size <=2: among three rays about a point,
two make angle <=120 degrees, and with both lengths <=1 their
ends are at most sqrt(3) apart.

Short edges can only connect equal or nested signatures.
In fact, if x,y are at distance h in (0,1], put x=(0,0),
y=(h,0). An anchor p short to x but long to y has first
coordinate p_1 <= (1+h^2-L^2)/(2h) < -1/2. An anchor q
short to y but long to x has q_1 > h+1/2, and the exact
difference bound q_1-p_1 >= (L^2-1)/h > 2 excludes the
simultaneous occurrence of p and q. (The exact bound, not
just the two individual coarse bounds, is needed if h<1.)
Thus incomparable signatures have no short edges.

Also, if x is short to both p,q and y is long to both,
the same projection calculation puts both p,q in the
unit cap centered at x with first coordinate < -1/2.
Every point there lies strictly within distance sqrt(3)/2
of (-1/2,0), since |z-(-1/2,0)|^2=|z|^2+z_1+1/4.
Such a cap cannot contain two anchors. This independently
rules out losing two anchors in a short step.

Each signature of size two is contained in its corresponding
closed unit pair lens, whose diameter is <=2 sqrt(1-h^2/4)<1
for the anchor separation h>sqrt(3), by the midpoint identity.
Hence r-edges never join two points of size-two signature,
whether their signatures are equal or distinct. Each size-one
class has diameter <=1, since two long-separated points of that
class together with the two missing anchors would give four
mutually long points. There are at most four points in each such
class. Indeed, each is an intersection of two circles centered
at its missing anchors, with radii R,S in {L,D}. For center
separation h in (sqrt(3),2], the projected coordinate of either
intersection is (R^2-S^2+h^2)/(2h); its magnitude is <=5/(2sqrt(3)).
Its height squared is therefore >3-25/12=11/12. The two intersections
for one ordered radii assignment are more than 1 apart and cannot
both be in the class. There are four assignments.

Now take a size-one point x and an incident size-two class
(i.e. its signature contains x's signature). The missing anchor c
is long from x, with S=|x-c| in {L,D}. Points of the class are
on circles about c of radius R in {L,D}, in a lens of diameter <1.
The two intersections of a radius-R circle about c with the
unit circle about x are more than 1 apart: their squared
separation is
   ((R+S)^2-1)(1-(R-S)^2)/S^2 > 11*(8/9)/4 > 1,
since sqrt(3)<R,S<=2 and |R-S|<1/3. The inequalities also guarantee
both circles intersect transversely; only the bound when intersection
occurs is needed. Thus each incident class gives at most two
r-neighbors of x, one per radius, and there are at most two
incident classes. There are at most 12 size-one vertices, giving
at most 48 r-edges to size-two classes. Within each size-one
class the diameter bound gives at most one edge per point in
total (or no edge if the diameter is <1). No edges join distinct
size-one classes. Therefore m(r)<=48+12=60. This and Hopf–
Pannwitz imply the conjecture here for n>=60, but do not resolve it.
*/

// Exact integer regression of both intersection-separation inequalities.
// Use squared lengths divided by unit2, so all comparisons are rational.
const unit2=80;
let wide=0, mixed=0;
for(let a=3*unit2+1;a<=4*unit2;a++)
  for(let b=3*unit2+1;b<=4*unit2;b++){
    // Circle about c, squared radius a; |x-c|^2=b.
    assert(4*a*b-(a-b+unit2)**2>b*unit2);
    mixed++;
    for(let h=3*unit2+1;h<=4*unit2;h++){
      assert(4*a*h-(a-b+h)**2>h*unit2);
      wide++;
    }
  }
console.log({twoLongRadii:wide,oneUnitRadius:mixed});
