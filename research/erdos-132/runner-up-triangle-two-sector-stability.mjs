/*
Erdős dot 2 | #132 | PARTIAL THEOREM | 2026-12-03

The full Erdős–Pach distance conjecture (Erdős–Fishburn,
Conjecture 4): every n>=5 distinct planar points determine a
positive subdiameter distance realized by at most n pairs.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132
https://www.erdosproblems.com/forum/thread/132
https://github.com/1337isnot1337/solved-conjectures/issues/1138

Normalize the second-largest distance to 1 and write D for
the diameter, phi=(1+sqrt(5))/2. We prove:

(i) If D>sqrt(2), and a runner-up triangle has sites at
distance D from exactly one of its vertices in at least
two distinct sectors, each occupied sector is a singleton
and the cross-sector pairs have length D. If 3/2<=D<=phi,
at most two sectors can be occupied.
(ii) For some absolute epsilon>0, if phi-epsilon<D<phi
and a runner-up triangle has at least two such sectors
occupied, the conjecture holds, with or without a site at
distance D from two triangle vertices. Epsilon in (ii) is
qualitative; the proof uses uniform compactness of at most
six anchors plus one test point, never compactness at fixed n.

Proof. Let A=(-1/2,0), B=(1/2,0), C=(0,h), h=sqrt(3)/2.
Use the Reuleaux lens L of the three unit disks, which has
diameter 1 and no unit pairs between nonpins (57d217a). We
can assume no unit C4 by ce5f006. An exterior site is at D
from at least one pin. It cannot be at D from all three:
the only equidistant site is the centroid with radius <1.

1. Single-sector geometry. A site S from A alone lies on
A+D(cos t,sin t) with 60°-psi<=t<=psi, psi=acos(D/2), by
the two unit constraints from B and C; if the indicated
interval is empty the sector is impossible. The reflected
B sector is analogous. In these two sectors x(S)>=
D^2/2-1/2 and x(S')<=1/2-D^2/2. Hence |S-S'|>=D^2-1>1
and their length is exactly D; in particular D<=phi.
For fixed S', the direction of S'-A is strictly in
quadrant II, since x(S')<-1/2 and y(S')>0. The angular
difference from S-A lies strictly in (0°,180°) and
decreases with t. The squared distance thus strictly
decreases with t, by the cosine rule. There is at most
one S at D from S'; reflect for uniqueness of S'.

For D>=3/2 a third sector is impossible. Write O for the
triangle centroid, w_i for the outward radial unit vector
from pin i toward O, and S_i for the three putative sites.
Each (S_i-O) dot w_i >= D cos(psi-30°)-1/sqrt(3). Sum the
three oriented projections of S_i-S_j on (w_i-w_j)/sqrt(3)
over unordered pairs. This sum is sqrt(3)*sum_i (S_i-O)
dot w_i, hence their perimeter is at least
3*(sqrt(3)*D*cos(psi-30°)-1). Since 30°<=psi<=acos(3/4),
sqrt(3)*cos(psi-30°)>5/3 (at acos(3/4) it equals
(9+sqrt(21))/8). The lower bound therefore exceeds 3D.

2. With two sectors occupied let their sites be S+, S-.
As D tends to phi from below, the inequality D^2-1<=D
and its sharp horizontal projection force, uniformly,
S+ -> (phi/2,Y) and S- -> (-phi/2,Y), where
Y=phi*sqrt(1-phi^2/4). At equality both angular positions
must be their B-disk and A-disk endpoints, respectively.
The only possible double-D exterior near phi with these
two sectors is E=(0,T), T=sqrt(D^2-1/4); use the strict
inequalities excluding a second double or a double sharing
no pin with a single in 57d217a / 99a2caa. Alternatively,
the three possible doubles are rotations by 120°: at phi
any two are separated by sqrt(3)*(T-h/3)>phi. Either
misoriented double, e.g. rotation by +120° of E around O,
has y=h/2-T/2<0, x=-sqrt(3)*(T-h/3)/2<-.9, and its
distance to S+ is >phi by the horizontal difference alone
(x(S+)>.809). Reflect for the other double.
These strict exclusions persist below phi.

Every lens site Q other than A,B belongs to both S unit
disks. Indeed the ray A->Q is in the 120° inward cone
about the bisector of the triangle (tangents at A to the
other two unit disks). The S+ ray deviates by at most
psi-30° (near 6°), so the difference angle is at most 67°
for D close enough to phi. With |Q-A|<=1, the cosine
rule gives |Q-S+|<D, since cos 67°>1/3>1/(2D).
Likewise for S-. Thus all cap sites (C and the nonpins
in L) are in those two unit disks. They lie in the
uniform cap box |x|<.192, .36<y<.867: at phi the x bounds
follow from x(S+)-1 and x(S-)+1, and the lower y bound
is the lower tip of their two disks, Y-sqrt(1-phi^2/4)
>.36. At phi this tip minimizes y by symmetry and
convexity; continuity of the bound follows by compactness.
In particular their mutual distances are <.64 (check
.384^2+.507^2<.64^2). If E is present, a cap point cannot
have length D to E: inside L we have |x|<=1/2 and y<=h,
where the radius-D circle of E has y<=0. So it lies
within 1 of E, and then y>=T-1>.538.

3. No E. Among the four outside sites and C, there are
three triangle unit pairs and at most one unit pair
involving S+ or S-: the only eligible pairs are S+B
and S-A. If both were unit S sites would be their
respective angular endpoints, of equal height, at
horizontal separation D^2-1 strictly between 1 and D.
Write d=0 or 1 for the number of these links.

A lens nonpin has at most one triangle link (C4). A
nonpin can link to S+ and a triangle vertex only if
that pin is B. To check the exclusions at phi, the
unit-circle intersections of S+ with A and with C,
respectively, are B and A+S+-B, and B and C+S+-B.
All are strictly outside the cap box, including B,
so the exclusions persist. Reflect for S-. There is
at most one nonpin linked to B and S+ by C4, and
analogously with A and S-. At most one nonpin links
to both S sites (by C4); it cannot also have a
triangle link because at phi their two intersections
are E (outside L) and (0,Y-sqrt(1-phi^2/4)), whose
distances to all three triangle pins are strictly <1.
Hence nonpins contribute at most one edge per linked
site plus three extra edges. There are no unit cap
pairs except those counted via C (indeed cap diameter
<.64). If z nonpins are unlinked, the total unit
multiplicity is <=3+d+(n-5-z)+3=n+1+d-z. Thus unit
excess implies z<=d<=1. The other n-4-z cap sites,
including C, lie on the boundary of the strictly convex
intersection of the five anchor unit disks: each has
at least one unit link and lies in every disk.
Altman's convex-polygon theorem provides at least
floor((n-4-z)/2) cap lengths (also true for 0,1,2
points; https://doi.org/10.2307/2312883 p.149).
In addition |C-S+|, 1, D are three distinct larger
labels: at phi |C-S+| is strictly in (.80,.83).
There are at least three diameter pairs. Counting at
least n+1 pairs for each non-diameter label in a
counterexample gives at most
1+floor((n*(n-1)/2-3)/(n+1)) labels in total. For even
n=2k this is k-1 and for odd n=2k+1 it is k, whereas
floor((n-5)/2)+3 exceeds each, finishing the case.

4. With E. Count r=|E-C|=T-h in (.671,.674).
There are no r-pairs among the five outside sites:
at phi their pair lengths are 1 or D, which are
strictly separated from r, and this persists. The cap
diameter is <r. E contributes exactly the one r-pair
to C because all cap heights satisfy y<=h, and
equality only occurs at C. A cap point cannot be
r from both A and B (then x=0 and r^2>=1/4+.538^2).
It cannot be r from both S sites or from A,S+ or B,S-
because these center separations equal D>2r. The only
remaining possible doubles are with B,S+ or A,S-.
At phi, B,S+ are unit apart and their radius-r
circle intersections have horizontal coordinates
(1+phi)/4 +- Y*sqrt(r^2-1/4), both >.22. Thus neither
is in the cap box, and by compactness the exclusion
persists below phi. So the r count is at most one per
cap site plus the E-C pair, in particular at most n.

Every persistence argument above uses strict separation
of compact sets: if it failed at D_j -> phi, pass to a
convergent subsequence of the specified anchors and,
where needed, one witness Q_j in the fixed bounded L.
This yields the prohibited equality configuration at
phi. There are finitely many such conditions, yielding
one epsilon independent of n. The entire conjecture,
including one-sector triangles below phi, remains open.

Status check: catalogue and forum search index, primary
source and later Clemen–Dumitrescu–Liu arXiv:2505.04283v5,
branch policies and existing tracking issue checked.
Direct catalogue/forum opens did not load in this pass;
the indexed forum reports only restricted results.
*/
import assert from "node:assert/strict";
const M=100000n,sq=x=>x*x;
assert(9n*21n>169n); // sqrt(21)>13/3
assert(sq(38400n)+sq(50700n)<sq(64000n));
const dl=161803n,du=161804n,Yl=95000n,Yu=95200n,
  hl=86600n,hu=86700n,Tl=153800n,Tu=154000n;
assert(sq(223606n)<5n*sq(M)&&sq(223608n)>5n*sq(M));
assert(2n*dl<=M+223606n&&2n*du>=M+223608n);
assert(dl/2n>80800n&&M-dl/2n<19200n);
const kl=58778n,ku=58780n;
assert(4n*sq(kl)<4n*sq(M)-sq(du)&&4n*sq(ku)>4n*sq(M)-sq(dl));
assert(dl*kl>Yl*M&&du*ku<Yu*M);
assert((dl-M)*kl>36000n*M);
assert(sq(Tl)+sq(M)/4n<sq(dl)&&sq(Tu)+sq(M)/4n>sq(du));
assert(sq(hl)<3n*sq(M)/4n&&sq(hu)>3n*sq(M)/4n);
assert(3n*sq(Tl-hu/3n)>sq(du));
assert(3n*sq(Tl-hu/3n)>sq(180000n));
assert(90000n+dl/2n>du);
assert(sq(dl/2n)+sq(Yl-hu)>sq(80000n));
assert(sq(du/2n)+sq(Yu-hl)<sq(83000n));
assert(sq(67400n)<sq(M)/4n+sq(53800n));
assert(sq(45200n)>sq(67400n)-sq(M)/4n);
assert(65400n*M-Yu*45200n>22000n*M);
assert(sq(M)/4n+sq(36500n)<sq(M)&&(du-M)*ku<36500n*M);
assert(2n*81n<14n**2n); // sqrt(2)<14/9, hence (2-sqrt(2))/4>1/9
let budgets=0;
for(let n=5;n<=10000;n++)for(let z=0;z<=1;z++){
 const lower=Math.floor((n-4-z)/2)+3;
 const upper=1+Math.floor((n*(n-1)/2-3)/(n+1));
 assert(lower>upper);budgets++;
}
console.log({budgets,exactScalarBounds:21});
