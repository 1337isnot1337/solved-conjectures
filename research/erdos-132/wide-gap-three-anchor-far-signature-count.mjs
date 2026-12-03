import assert from "node:assert/strict";
/*
Erdos #132 / Erdos–Pach / Erdos–Fishburn Conjecture 4, partial.
Source: https://doi.org/10.1016/0166-218X(94)00046-G
Catalogue: https://www.erdosproblems.com/132
Prior: c56427a803a52ae9db28cca7781896cecba3b9b9 (185 for D>2r);
ec18903b05a0951ded0f7aa957457b84d0984db8 (60 for D<=2r).

Theorem. For L>sqrt(3)r, D>2r, and at most three mutually long
points, the three-anchor case has m(r)<=124. More precisely,
for a fixed long triangle with 0,1,2,3 sides of length D, the
respective bounds are 60,124,76,60. These are sufficient
cutoffs, not claims of sharpness or of a full resolution.

Scale r=1. As in the prior notes, each point has a nonempty
short signature among the anchors, of size at most two. Each
singleton class is a clique of distances <=1, or else the
two missing anchors and a long pair give four long points.
A pair class lies in a lens of diameter <1 and is empty when
its anchor side has length D. Its points are on at most two
concentric arcs centered at the missing anchor. When there
is an r-contact on an arc, only its first or last two points
can be incident, by the monotone-tail lemma in c56427a: the
tail is strictly ordered and all its points are at distance
<2 from the contacting vertex, so only L is a possible longer
label. Each arc thus gives at most four active points.

Lemma: every singleton class has at most four points, even
when D>2. Place the two missing anchors at (0,0),(h,0),
h in {L,D}. For an assignment of radii R,S in {L,D}, the
two circle intersections (when distinct) have first coordinate
(R^2-S^2+h^2)/(2h) and opposite heights. If each assignment
occurs at most once there is nothing to prove. Otherwise its
intersection heights are <=1/2 in absolute value by the
clique property. The DD assignment cannot double, since
its height is at least sqrt(3)D/2.

If h=L, the LL assignment cannot double either. A doubled
mixed assignment can be taken as (L,D) by interchanging the
centers. Its projected coordinate u is <=L/2 and satisfies
u^2>=L^2-1/4, so u<=-sqrt(L^2-1/4). The other assignments
have coordinate h/2 or h-u, each more than 1 away. No other
assignment then occurs in that class.

If h=D, mixed assignments cannot double: for (L,D) the axial
coordinate is L^2/(2D)<=L/2, giving height >=sqrt(3)L/2;
the other mixed case is its reflection. If LL doubles,
D^2>=4L^2-1>11. The mixed projections differ from the LL
projection by (D^2-L^2)/(2D)>1: this is at least
(3D^2-1)/(8D), increasing for D>0 and >1 at sqrt(11).
The DD projection is the same as LL but its height has
magnitude >=sqrt(3)D/2, exceeding the LL height magnitude
by more than 1. Thus no other assignment can coexist with a
doubled LL. In all cases the singleton class has at most four.
The three singleton classes together have at most 12 internal
r-edges by the planar diameter bound.

Counting other r-edges:
* If the singleton labels at the two ends are distinct,
  the two corresponding anchors are exchanged. Projection
  along the r-edge gives anchor separation >=L^2-1>L
  (see ec18903), so their side is D. At most 4*4=16 such
  edges per D side.
* From a singleton to a lens, the singleton label must be
  included in the lens signature. Otherwise two anchors
  short to the lens point and long to the singleton lie in
  a unit cap of diameter <sqrt(3) (see ec18903, valid without
  D<=2). Each lens can therefore meet at most eight singleton
  points at r. Each such point meets a lens arc in at most
  two r-neighbors by two-circle intersection; the lens's
  arc center cannot coincide with the contacting singleton,
  since the missing anchor is long to it. Thus at most 32
  such edges per lens, or 16 when the lens has only one arc.
* No r-edges within a lens. Between two distinct lenses
  there are at most 32: each lens has at most eight active
  points on its arcs and each meets at most four points of
  the opposite lens. The circle centers are distinct here
  too because no anchor has a size-two signature.

If there is no D side the anchor triangle is equilateral.
Each lens has only the L-radius arc: distance to its missing
anchor is at most sqrt(3)L/2+sqrt(1-L^2/4)<=2, if the lens is
nonempty. No r-edge can join different lenses since their
exchanged anchors are at L (the same projection obstruction
as for distinct singleton labels). Total at most 12+3*16=60.
For one D side there are at most two lenses; total at most
12+16+2*32+32=124. For two D sides there is at most one lens;
total at most 12+2*16+32=76. For three D sides there are no
lenses, giving 12+3*16=60. The unrestricted conjecture is open.
*/

// Check the algebraic alternatives in the doubled-assignment lemma
// on rational squared-length grids; the proof is not a gridded proof.
const T=36;
let checked=0, mixedTwice=0, llTwice=0;
for(let l=3*T+1;l<=8*T;l++) for(let d=l+1;d<=40*T;d++){
  // h=L, (L,D) assignment, height^2 <=1/4.
  const x=2*l-d, heightNum=4*l*l-x*x;
  if(heightNum>0 && heightNum<=T*l){
    assert(x<0 && (x-l)**2>4*l*T && (2*x-2*l)**2>4*l*T);
    mixedTwice++;
  }
  // h=D, LL assignment, height^2 <=1/4.
  if(4*l>d && 4*l-d<=T){
    assert((d-l)**2>4*d*T);
    assert(3*d>9*T);
    llTwice++;
  }
  checked++;
}
assert(mixedTwice>0 && llTwice>0);
console.log({checked,mixedTwice,llTwice});
