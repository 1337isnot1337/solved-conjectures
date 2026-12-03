/*
Erdős dot 2 | Erdős #132 | PARTIAL THEOREM | 2026-12-03

Full Erdős–Pach distance conjecture: every n>=5 distinct planar
points determine a positive subdiameter distance of
multiplicity at most n (Erdős–Fishburn, Conjecture 4).
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132 and /forum/thread/132
https://arxiv.org/html/2505.04283v5
https://github.com/1337isnot1337/solved-conjectures/issues/1138

THEOREM. A counterexample with diameter/runner-up at least
phi=(1+sqrt(5))/2 has no runner-up triangle. The strict
inequality is the result of d8cfc4fc3bdb37283a08c9cd69d2a4b896b3df1b.
This note closes equality, which allows simultaneous
exterior sectors not possible at larger ratios. No
arithmetic or cardinality assumptions on the points.

1. Normalize runner-up to 1 and put D=phi. Take a unit
triangle A=(-1/2,0), B=(1/2,0), C=(0,h), h=sqrt(3)/2.
Let L be its closed unit-disk intersection. Use from
57d217ab58e9166085d4d3fc3dfcf81ff1135373 that L has diameter
1 and no nonpin-nonpin unit links. Assume no unit four-cycle
by ce5f0066ba521ef87a07ddfc3f4421c51f885ad8. In particular
a nonpin has at most one unit link to the triangle.

The exterior geometry in 57d217a still applies, with the
following equality checks. A single-D exterior from A
has angle in [24°,36°] from A->B. If one from B coexists,
their horizontal separation is at least D^2-1=D. Equality
forces both angles to the endpoints of their sectors
and equal heights. In these coordinates the two sites are
S_+=(D/2,Y) and S_-=(-D/2,Y), Y=D*sin(36°).
Only those two single-D sites can coexist in distinct
sectors: another from either sector violates the forced
endpoint, and the third sector would have to use both of
its distinct endpoints to coexist with the first two.
A double-D exterior is E=(0,T), T=sqrt(D^2-1/4), or a
rotation. At most one can occur. A single-D exterior
cannot coexist with a double-D exterior sharing no D pin,
by the strict vertical-gap comparison in 57d217a.
If they share a pin, the angular separation computation
in that note remains strict except for its lower bound:
the minimum squared distance at D=phi is exactly 1,
since (D^2+1)*(D^4-3D^2+1)=0. The curve distance is
strictly increasing away from the minimizing endpoint
and is always <D. Consequently coexistence requires
the unique endpoint where distance is 1. Up to symmetry
the mixed possibilities are {S_+,E}, {S_+,S_-}, and
{S_+,S_-,E}. All other cases reduce to exterior empty,
one double-D exterior only, or a single sector without
double-D. The empty and double-only proofs of 57d217a
apply at equality (their cap computation uses only
T>1.538 and the one exterior). The single-sector core
and minimum-chord proof of 2d338ef / d8cfc4f also work at
D=phi: the sector deviation is now <=6° rather than
<6°, the cap inequalities stay strict, and the endpoints
in that proof use both sides of the SAME sector. The
required scalar bounds include phi as an endpoint.

2. Let k0=sin(36°)=sqrt(1-D^2/4), so Y=D*k0 and
T=(D+1)*k0 (square and use D^2=D+1). Put r=T-h and
y0=Y-k0=(D-1)*k0. The fixed quantities obey
   .95<Y<.952, .36<y0<.365,
   1.538<T<1.54, .671<r<.674, D/2>.809.
The checker below verifies stronger rational enclosures.

In any of the mixed configurations, call the sites in L
the cap sites (including triangle pins only if they meet
the other cap conditions below). A lens site Q not one
of A,B cannot be at D from S_+ or S_-: its ray at the
corresponding D pin differs from the triangle angle
bisector by <60°, and the S ray by <=6°, so the difference
angle is <66°, with cosine >1/3>1/(2D). Since the ray to Q
has length <=1, the cosine rule puts this pair strictly
below D. Therefore all such Q are in the unit disk(s)
about the single-D exterior(s). In the E cases they are
also in the unit disk about E. Indeed if |Q-E|=D, then as
|x|<=1/2 inside L, the only admissible height (the larger
intersection lies above L) is
   y=T-sqrt(D^2-x^2)<=0,
with equality only at the two lower pins A,B. But for a
nonpin with y<0 and x<=1/2 its distance from S_+ is
strictly above |B-S_+|=1 by both coordinate differences.
This would contradict the conclusion for S_+.

If both S_+,S_- are present, the cap containing C and all
other sites except A,B,S_+,S_-,E (if present) has diameter
<.614. In fact their unit lenses give |x|<=1-D/2<.191
and .36<y0<=y<=h<.867. Use the disk centered at (0,.615):
if |y-.615|<=.24 its squared radius requirement is at
most .191^2+.24^2<.307^2. For y<.375 the two S disks give
|x|<.01, since Y>.95 and sqrt(1-.575^2)<.819. For y>.855,
the A,B lens gives |x|<=sqrt(1-.855^2)-.5<.02.
Both horizontal bounds plus the vertical bound .255
again give radius <.307. Thus all cap-only distances
are <.614.

3. If E is absent and both S sites are present, let m=n-4
be the cap count including C. The five fixed sites
A,B,C,S_+,S_- have five unit edges (three triangle sides
and each S to its opposite-adjacent base pin). They
also supply at least three diameter pairs, as well as
the large distinct label s=|C-S_+|=|C-S_-| in (.809,1),
strictly above the cap diameter. Every lens nonpin can
have at most one triangle link. The only possible
nonpin with two S links is Q0=(0,y0): the two unit-circle
intersections of S_+,S_- are Q0 and E, and E lies outside
L. Q0 does not have any triangle unit link (bounds on y0
give this directly). For a nonpin with a unit S link
and a unit triangle link, its triangle pin must be the
one that S already links to, otherwise a four-cycle
through the triangle occurs. For each S at most one such
site is possible by the same four-cycle exclusion.
So at most three extra unit edges beyond one per
linked lens nonpin are possible. If there is unit excess
then at most two cap sites can lack such links; all the
others, including C, are on the boundary of the
intersection of the five unit disks. It is strictly
convex, so by Altman's convex-polygon theorem
(https://doi.org/10.2307/2312883, p.149) these yield
at least floor((m-z)/2) distinct cap labels for z<=2
unlinked sites. This holds trivially for <=2 points too.

The three labels s,1,D are above all cap labels.
When z<=1 this yields at least floor((n-5)/2)+3
distinct labels. When z=2, unit excess uses all three
extra edges, so Q0 is present and also supplies
|A-Q0|=sqrt(1/4+y0^2)>.616>.614, distinct from the
three large labels (it is <.62). This yields at least
floor((n-6)/2)+4 labels. To be a counterexample, with
three diameter pairs and at least n+1 pairs per other
label, the number of all labels is at most
1+floor((n*(n-1)/2-3)/(n+1)), namely n/2-1 for even
n, (n-1)/2 for odd n. Both lower bounds strictly
exceed these values. Thus #132 holds.

4. Now suppose E is present with S_+ and optionally S_-.
Count the realized label r=|E-C|. It exceeds cap diameter
in the two-S case by part 2. In the one-S case every cap
point has x>-.192 from S_+'s disk and x<.344 from the A,B
lens and y>=T-1>.538. Its height is <=h<.867, so the
cap diameter is <=sqrt(.536^2+.329^2)<.671<r.
E has exactly one r-contact into either cap, namely C:
all cap points have y<=h with equality only at C.
There are no r-pairs solely among the outside anchors
(their mutual labels are 1 or D). Among A,B a cap site
has at most one r-pair: equal r would imply x=0 and
r^2>=1/4+.538^2>.674^2, impossible. Among the S sites
it has at most one r-pair since D>2r. It cannot meet
at r both a pair of anchors A,S_+ or B,S_- because
those center separations are D>2r. Thus the only
potential double r-contacts come from the radius-r
circle intersections for the unit pin pairs B,S_+
or A,S_-.

In those intersections the magnitudes of the horizontal
coordinates are
   (1+D)/4 +- Y*sqrt(r^2-1/4)
(up to reflection), since the centers are distance 1.
The smaller is >.654-.952*.452>.22; the larger is
>.654. With both S sites the cap has |x|<.191, so
neither intersection is possible. With S_+ alone only
one pair B,S_+ applies and its larger root lies outside
the cap; so at most one site can have that double contact.
It follows that r multiplicity is <=m+2 (indeed <=m+1
with both S) for m cap sites, allowing the E-C edge.
This is <=n, as required.

Only possible triangles at D<phi and the triangle-free
cases remain open. No general conjecture solution is
claimed in this note.
*/
import assert from "node:assert/strict";
const M=100000n,sq=x=>x*x;
assert(sq(223606n)<5n*sq(M)&&sq(223608n)>5n*sq(M));
const dl=161803n,du=161804n,ql=58778n,qu=58780n;
assert(2n*dl<=M+223606n&&2n*du>=M+223608n);
assert(4n*sq(ql)<4n*sq(M)-sq(du)&&4n*sq(qu)>4n*sq(M)-sq(dl));
assert(dl*ql>95000n*M&&du*qu<95200n*M);
assert((dl-M)*ql>36000n*M&&(du-M)*qu<36500n*M);
assert(sq(153800n)+sq(M)/4n<sq(dl)&&sq(154000n)+sq(M)/4n>sq(du));
assert(sq(86600n)<3n*sq(M)/4n&&sq(86700n)>3n*sq(M)/4n);
assert(153800n-86700n===67100n&&154000n-86600n===67400n);
assert(dl>161800n);
assert(sq(19100n)+sq(24000n)<sq(30700n));
assert(sq(81900n)+sq(57500n)>sq(M));
assert(sq(52000n)+sq(85500n)>sq(M));
assert(sq(2000n)+sq(25500n)<sq(30700n));
assert(sq(61600n)<sq(M)/4n+sq(36000n)&&sq(62000n)>sq(M)/4n+sq(36500n));
assert(sq(84400n)+sq(53800n)>sq(M));
assert(sq(53600n)+sq(32900n)<sq(67100n));
assert(sq(67400n)<sq(M)/4n+sq(53800n));
assert(sq(45200n)>sq(67400n)-sq(M)/4n);
assert(65400n*M-95200n*45200n>22000n*M);
let budgets=0;
for(let n=5;n<=1000;n++)for(let z=0;z<=2;z++){
 const lower=Math.floor((n-4-z)/2)+(z===2?4:3);
 const upper=1+Math.floor((n*(n-1)/2-3)/(n+1));
 assert(lower>upper);budgets++;
}
console.log({budgets,exactScalarChecks:19});
