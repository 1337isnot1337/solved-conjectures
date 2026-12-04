/*
Erdős dot 2 | #132 | PARTIAL THEOREM | 2026-12-03

Erdős–Pach distance conjecture (Erdős–Fishburn, Conjecture 4):
every n>=5 distinct planar points determine a positive
subdiameter distance realized by at most n pairs.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132
https://www.erdosproblems.com/forum/thread/132

Normalize the runner-up to 1. For some absolute epsilon>0,
if phi-epsilon<D<phi and a unit triangle has both single-D
and double-D exterior sites, the conjecture holds. Here D
is diameter, phi is the golden ratio, and an exterior
site has one or two triangle pins at distance D. This
closes the previously untreated one-sector mixed case,
including arbitrarily many single-D sites in that sector.
The two-sector mixed case is handled in 87ed1f8. No full
resolution, no reservation, and no effective epsilon.

1. Geometry. Fix A=(-1/2,0), B=(1/2,0), C=(0,h), h=sqrt(3)/2,
and write L for their unit-disk intersection. Invoke the
unit four-cycle exclusion ce5f006 and the Reuleaux lens
property (no unit edge between two nonpins of L, 57d217a).
One double-D site must be E=(0,T), T=sqrt(D^2-1/4), up to
symmetry. At phi the three possible E's, obtained by
120° rotations, are mutually farther apart than the
diameter. A single at distance D from one pin and within unit
distance of the other two lies in an angular sector; at
phi this spans 24°..36° from the relevant side ray.
At phi a single coexisting with E must share one of its
D pins and, if it shares A, must be S*=(phi/2,Y) with
Y=phi*sqrt(1-phi^2/4). These are the strict exclusions and
endpoint equality of 57d217a / 99a2caa. The sector arcs
are compact and their limiting sites retain the same
pin incidence (the other distances stay <=1). Therefore
near phi there is only one E, and every single of the A
sector tends uniformly to S*. By 87ed1f8 we can take all
singles to be in one sector, w.l.o.g. at A. Denote that
nonempty set of singles by S, with k=|S|.

For every Q in L other than A, the angle of A->Q differs
from that of A->S_j by <=67° near phi (the cone bound in
87ed1f8), and cos 67°>1/(2D). Since |A-Q|<=1, the cosine
rule puts |Q-S_j| strictly below D and hence <=1.
Moreover the squared distance from Q to A+D(cos t,sin t)
is strictly convex in t on the sector, since cos of the
angle difference is positive. Thus only the two angular
extrema of S (one for k=1) can have any unit link into L.
None of the pairs within S are unit near phi. At most
one unit link goes from S to B, and at most one to E:
as t varies near 36°, the cosine rule gives strict
monotonicity of the two distances, since their fixed
rays at A make nonzero, nonstraight differences with
t. There are no S-to-C unit links (the limit length is
in (.80,.83)) and S-to-A lengths are D.

Partition the lens sites other than A into R, those at
D from E, and H, those within 1 of E. B belongs to R
and C to H. Write b=|R| and m=|H|, so n=m+b+k+2.
Every member of R tends uniformly to B: for Q in L,
the D circle of E requires y<=0; at phi the conditions
x<=1/2 and y<=0 imply |Q-S*|>=|B-S*|=1 with equality
only at B. Thus no R point is accidentally dropped
when E and S move just below phi. H lies in a box with
-.192<x<.344 and .538<y<.867, since the S disks constrain
x below, the A,B lens constrains x above, and T-1>.538.
Its diameter is <.63. All bounds persist uniformly;
a configuration with any number of points that violates
a bound supplies just one offending witness.

2. Count units, assuming more than n or already done.
A lens nonpin has at most one unit edge to the triangle
(by C4) and at most one to S. To see the latter uniform
bound even when S's coalesce, for two S points their
equal-distance locus is the line through A along the
angular midpoint (a perpendicular bisector). A sequence
of common unit neighbors would limit to A+(phi±1)u
where u=(phi/2,sqrt(1-phi^2/4)). The plus point has
distance >1 from A. The minus point is (0,Y-sqrt(1-
phi^2/4)); it has y<.365, whereas H has y>.538 and R
tends uniformly to B. This excludes both roots.

The only two-link combinations for a member of
H minus {C} are the pin pairs (A,E), (B,S_j), (E,S_j).
In fact for E-B the limiting unit-circle intersections
are S* and (-.309...,.587...), outside the H box;
for E-C both intersections have y=(T+h)/2>h.
For S*-A and S*-C the limiting intersections are B and
A+S*-B, and B and C+S*-B, respectively, also outside
the box. All these strict exclusions persist. The number
of extra edges above one per linked nonpin in H is thus
at most 1+2*min(k,2) by C4 (each fixed center pair has
at most one common neighbor). This upper bound also
covers any three-link site, by charging two extras to
two of the distinct pairs. Each R nonpin has at most
one extra beyond the one-edge budget: E is at D, and
there is at most one triangle and one S link. The
triangle supplies three edges and S supplies at most
two direct links (B and E). There are no other edges
among these anchors, or between lens nonpins. If z is
the number of unlinked nonpins in H, the total count is
at most 5+(m+b-2-z)+(b-1)+(1+2*min(k,2)).
Since it exceeds n, z<=b+2*min(k,2)-k.

3. Count r=T-h, which is in (.671,.674) near phi.
Pairs within H have length <r. Among the outside sites
A,E,R,S, every length is either near 0, near 1, or
near D, by their limiting positions, so none is r.
The only E-to-H r-edge is EC (h is the unique top
height in L). Any Q in H has at most one r-neighbor
in S and at most one in R. Again use the angular
midpoint: at the limit, a double S contact would force
Q=S*±r*u, with r at the limiting D. The plus root is
outside A's disk; the minus root is outside E's disk:
|S*-E|=1, (S*-E) dot u=(phi-1)/2, so its squared
distance to E is 1+r*(r-(phi-1))>1. For a double R
contact (including B), the analogous two roots are
B±r*v, v=(E-B)/phi. The minus one has negative height.
For the plus root, the squared distance to A is
1+r^2-r/phi>1, since (B-A) dot v=-1/(2phi).
These strict limiting exclusions prove the bounds.

A-to-S distances D exclude a double contact from
centers A and any S. For A and R a putative double
would converge to the equal-radius intersections for
A and B, requiring x=0 and r^2>=1/4+.538^2,
contradicting r<.674. Thus the only possible extra
r-edge beyond one per H site (not counting E) occurs
when Q meets one R and one S. Such a Q must be
isolated in the unit graph. Indeed the limiting
intersections are B+ (S*-B)/2 ± sqrt(r^2-1/4)
times the unit vector obtained by rotating S*-B by
90°. One is outside L (x>1.08), and the other obeys
.225<x<.228 and .613<y<.617. It is strictly below unit
distance from A,B,C,E,S* (use the indicated box).
Thus sufficiently near phi it has strict distances <1
from all these anchors and all variable R,S centers.
It cannot have a unit link to another lens nonpin by
the Reuleaux property. It is not C, which lies outside
that limiting box. So the extra charges are <=z.

Finally r multiplicity is at most 1+m+z. From the
unit budget, z<=b+2*min(k,2)-k<=b+k, so
1+m+z<=m+b+k+1<n. This settles the mixed one-sector
case. Uniformity in n follows each time by taking
limits of at most the fixed pins and a bounded number
of additional sites or circle intersections; at
coalescing centers the exact bisector line was used
rather than a direct continuity claim. Single sectors
without a double-D site and the full conjecture remain
open below phi.

Sources/status checked: Erdős–Fishburn DOI above,
Clemen–Dumitrescu–Liu arXiv:2505.04283v5, indexed Erdős
catalogue and discussion, live branch policies, shared
issue #1138 and related PR search. Direct forum access
was blocked; no new target or review was claimed.
*/
import assert from "node:assert/strict";
const M=100000n,sq=x=>x*x;
const dl=161803n,du=161804n,kl=58778n,ku=58780n,Tl=153884n,Tu=153886n,
 hl=86602n,hu=86603n,rl=67281n,ru=67284n,Yl=95105n,Yu=95108n;
assert(sq(223606n)<5n*sq(M)&&sq(223608n)>5n*sq(M));
assert(2n*dl<=M+223606n&&2n*du>=M+223608n);
assert(4n*sq(kl)<4n*sq(M)-sq(du)&&4n*sq(ku)>4n*sq(M)-sq(dl));
assert(sq(10n*Tl)+25n*sq(M)<sq(1618033n)&&sq(10n*Tu)+25n*sq(M)>sq(1618034n));
assert(sq(hl)<3n*sq(M)/4n&&sq(hu)>3n*sq(M)/4n);
assert(Tl-hu>=rl&&Tu-hl<=ru);
const kL=587785n,kU=587787n,U=1000000n;
assert(4n*sq(kL)<4n*sq(U)-sq(1618034n)&&4n*sq(kU)>4n*sq(U)-sq(1618033n));
assert(sq(2236066n)<5n*sq(U)&&sq(2236068n)>5n*sq(U));
assert(1618033n*kL>Yl*U*(U/M)&&1618034n*kU<Yu*U*(U/M));
assert(sq(53600n)+sq(32900n)<sq(63000n));
assert(sq(84400n)+sq(53800n)>sq(M));
assert(rl>du-M&&rl*dl>sq(M));
const sL=45019n,sU=45028n;
assert(sq(sL)<sq(rl)-sq(M)/4n&&sq(sU)>sq(ru)-sq(M)/4n);
assert((M+dl)*M/4n-Yu*sU>22500n*M);
assert((M+du)*M/4n-Yl*sL<22800n*M);
assert(Yl*M/2n+(dl-M)*sL/2n>61300n*M);
assert(Yu*M/2n+(du-M)*sU/2n<61700n*M);
assert((M+dl)*M/4n+Yl*sL>108000n*M);
assert(sq(72800n)+sq(61700n)<sq(M));
assert(sq(22800n)+sq(Tu-61300n)<sq(M));
assert(sq(22800n)+sq(hu-61300n)<sq(M));
let budgets=0;
for(let b=1;b<=100;b++)for(let m=1;m<=100;m++)for(let k=1;k<=100;k++){
  const z=Math.min(m-1,b+2*Math.min(k,2)-k);
  if(z>=0)assert(1+m+z<m+b+k+2);
  budgets++;
}
console.log({budgets,exactScalarBounds:21});
