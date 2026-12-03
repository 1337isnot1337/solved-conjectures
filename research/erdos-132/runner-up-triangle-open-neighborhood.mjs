/*
Erdős dot 2 | #132 | PARTIAL THEOREM | 2026-12-03

Erdős–Pach distance conjecture, Erdős–Fishburn Conjecture 4:
every n>=5 distinct planar points determine a positive
subdiameter distance of multiplicity at most n.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132
https://www.erdosproblems.com/forum/thread/132

Normalize runner-up distance to 1; let D be the diameter
and phi the golden ratio. We extend the one-sector and
double-only triangle arguments to the explicit range
161/100 <= D <= phi. Combining with 87ed1f8, 935b996,
99a2caa, d8cfc4f and 57d217a yields an absolute eta>0:
any counterexample with D>phi-eta has runner-up girth >=5.
Eta is not claimed effective here, since the two mixed
exterior arguments use compactness. The threshold 161/100
applies ONLY to the two exterior types proved below.

Fix a unit triangle and let L be its Reuleaux lens.
We may assume no unit four-cycle (ce5f006); L has
diameter 1 and no unit pair between two nonpins, as in
57d217a. Every site outside L has a D-pair to a pin.
Without an exterior site the unit multiplicity is <=n.

1. Double-only exterior type. Put the triangle pins
at (+-1/2,0) and (0,h), h=sqrt(3)/2. The only feasible
double-D site for the two lower pins is E=(0,T),
T=sqrt(D^2-1/4) (the negative root is too far from
the apex). The other two choices are rotations; two
choices are separated by 1+sqrt(3)*r>D, where r=T-h>0
and D^2=1+2hr+r^2. So E is the sole exterior point.

The open L arc of the apex is farther than D from E
because a point (0,h)+v on it has v_y< -h. On each
other open arc the distance to E decreases strictly
from D to r toward the apex: the ray from the arc
center toward E is at angle >60° above the inward
horizontal, and the arc's rays run from 0° to 60°.
Thus a nonpin can have at most one unit neighbor in the
triangle and can also be at unit distance from E at
only two possible sites. A nonpin that is D from E
lies on no admissible boundary arc, so is isolated in
the unit graph. Since there are three triangle units
and E has no direct unit to a pin, the unit budget is
<=n if any nonpin is isolated. Otherwise all sites
except E and the lower pins are in the cap L intersect
the unit disk of E.

Here T>1.530, r>.663. As in 2d338ef, the cap's half-width
at height y is bounded by the minimum of
f(y)=sqrt(1-y^2)-1/2 and g(y)=sqrt(1-(y-T)^2), for
T-1<=y<=h. These decreasing and increasing functions
meet once, at y0>.580: at .580, if in range, g<.313<f.
The cap is contained in the disk with center (0,y0)
and radius f(y0)<.315. For y<=y0 the bound on squared
distance to this center using g is increasing linear;
for y>=y0 the corresponding bound using f is convex,
so check at y0 and h. At h use h-y0<=f(y0), from the
concavity of f(y)+y-h on [.580,h] and its endpoint
values. Thus cap diameter <.630<r. Count r: only the
apex is r from E; no pair in the cap is r; and no cap
point can be r from both base pins since then x=0 and
r^2>=1/4+.530^2>.674^2. The other outside pairs are 1
or D. Hence r has multiplicity at most the cap count
plus one, which is <n.

2. Single sector, no double exterior. We re-establish
the constants of 2d338ef in this wider interval and
check every small-chord inequality of d8cfc4f. Put the
apex A=(0,h), base pins B,C=(+-1/2,0). All k exterior
sites S(theta)=(D sin(theta),h-D cos(theta)) have
|theta|<=alpha=psi-30°, where psi=acos(D/2). Set
d0=2 sin(alpha)=sqrt(3)*sqrt(1-D^2/4)-D/2. Uniform
bounds on this interval are
  sin(alpha)<.112, cos(alpha)>.993,
  d0<.224, D*d0<.359, .587<sqrt(1-D^2/4).
Indeed d0 decreases, and D*d0 decreases for D>=1.61
by its derivative. Their upper bounds come from
D=1.61, the lower square-root bound from D<1.619.

Any lens Q other than A is within 1 of each S: the
angle of A->Q is at most 60° off the downward
bisector, so its angle to any S ray has cosine at
least cos(60°+alpha)>1/3>1/(2D), giving distance <D
by the cosine rule. In particular all such Q have
y<=h+1-D cos(alpha)<.27. Their squared distances to
S assuming a changing theta are strictly convex
in theta (the angle difference has positive cosine);
only the two sector extremes can have unit links.
The S sites are mutually closer than 1 since width
is <=2D sin(alpha). No S can link to an interior
point of the unit L arc centered at A: with Q on
that arc the squared distance is strictly convex as
a function of Q's angle at A, and both endpoints
B,C are within 1 of S.

Take B on the left. A point Q of the inward arc of B
has x>.46 and y<=.27. Its angular deviation to the
right of down at A exceeds alpha, because the ratio
x/(h-y) exceeds .46/.867 while tan(alpha)<.112/.993.
Hence its distance to S decreases with theta, so a
unit double link to B and an S must use S_left.
The same holds for a direct S link to C. Along B's
arc from C to A the distance to S_left is strictly
increasing (ray B->S_left strictly in quadrant IV,
ray B->Q at angle 0°..60°, gap <150°). Thus per side
there is at most one double contact or one direct
link, mutually exclusive by C4. Reflect on the left.
For k>=2 the extreme S sites can share at most one
unit neighbor. Its radial coordinate from A is
D*cos(delta)-sqrt(1-D^2*sin(delta)^2), with delta their
half angular separation, and its angle is their mean.
(The plus root is >1.) This radial coordinate is in
[D-1,.64), so the neighbor has |x|<.072 and .22<y<.27
and is not unit to any of the pins.
Consequently the count is at most 3+j+2+[k>=2], where
j is the number of lens nonpins with links. If it
exceeds n, then k=1 or 2, both side charges occur, all
lens nonpins link, and for k=2 the shared unit neighbor
exists. All lens sites other than A lie on the boundary
of K, the intersection of the triangle and exterior
unit disks. Write m=n-k-1 for their number. The cap
points are at distance at least D-1 from A and each
S (triangle inequality via A,S).

3. Minimum chord. Use the boundary lemma of d8cfc4f,
which has no ratio restriction: a shortest chord of
length d between nonconsecutive sampled points of K
requires any two active disk centers to be at distance
>=sqrt(3)*sqrt(1-d^2/4)-d/2. At equality the short
normal sweep between the chord endpoints contains a
sampled tip at the intersection of the two active
circles. For clarity, that sweep includes an
intermediate point W by nonconsecutiveness; the
boundary turns >=120° through the two subchords by
minimality, and each active disk forces an additional
end turn >=asin(d/2). Subtract d from the difference
of the two unit normals. Equality requires both end
turns sharp and W on both active disks. Consequently
d>=d0 for any nonconsecutive minimum chord.

An indirect side charge Q on the B arc has |Q-C|<=d0,
with equality only if its S is at the far right end
+alpha. Indeed shift S to +alpha; |Q-S| decreases as
above. Along the B arc the distance to that endpoint
S is strictly increasing, hitting 1 at the unit
equilateral completion of B and S. Its B-centered
angle from B->C is 2*alpha (calculate in the isosceles
triangle ABS with AB=BS=1), giving distance d0 to C.
This applies on either side by reflection. For k=2
an indirect charge makes d<d0 (the leftmost S is not
the rightmost sector endpoint); for k=1 at least one
charge is indirect (no two links from S to the triangle)
and it makes d<d0 unless S is a sector endpoint. When
d<d0, the minimum distance occurs on at most m
consecutive cap pairs plus at most one S-S pair (no
other outside pairs since d<D-1). For k=1 at equality
d=d0, the only active-center pair at D is A and S,
whose disks meet once in K at the base tip. The other
intersection lies outside the A arc because its
angular deviation from the downward bisector exceeds
30°, since psi+alpha>30°. Hence at most one additional
nonconsecutive chord: equality requires W that tip,
and on each of its incident unit arcs at most one
point is at d from the tip. So m+1<=n.

4. Two direct charges with k=2 put the exteriors at
opposite ends of their sector. Then d<=D*d0<.359
by their mutual distance. K's only arcs are the lower
A arc and two upper arcs of S: each base side open
arc is excluded by strict monotonicity of distance
along it away from the direct-contact base tip.
The arcs meet at the two base tips and the common
unit neighbor at the top, all sampled. At d=d0
there are at most two extra nonconsecutive chords,
one per base tip as in step 3, so m+2 plus the S-S
pair is <=n. Suppose d>d0. Then nonconsecutive
minimum chords are between an A arc and one upper
arc, since the active-center bound is >1 in this d
range; the base tips themselves also admit a base
center within 1 of all centers, so cannot be endpoints.
Each upper arc lies in the transverse half of the
A,S lens toward its corresponding base tip (for
S_left its transverse coordinate is x*cos(alpha)
+(h-y)*sin(alpha)>=0 since this upper arc is on the
right side of the symmetry axis). A chord of length
d<2-D cannot go to the opposite half: using the
coordinates of d8cfc4f, the square of its length
is >=(2-D)^2 since 2(2-D)/(1+D/2)<1.

Let the depth on either unit arc from the base tip
be the subtended angle s in [0,psi], and let
R(s)=cos(psi-s)-D/2 be the magnitude of the horizontal
coordinate in this lens frame. For a0=2 asin(d/2) the
two endpoints of every minimum chord have depths
>=a0. Disjoint minimum chords cannot cross, since
their nearer endpoints to the crossing would be
at distance <d. Thus if there were two disjoint
nonconsecutive chords at one tip, both depths of the
deeper chord would be >=2*a0. This is impossible
if 2*a0>psi; otherwise their horizontal gap is
>=2R(2*a0)>d. In fact, with k0=sqrt(1-D^2/4),
 R(2*a0)/d =
  -D*d*(1-d^2/4)+2*k0*sqrt(1-d^2/4)*(1-d^2/2)
  >1/2.
For the last inequality d*(1-d^2/4) increases for
d<=.359. Bound its value at .359, use D<1.619,
k0>.587, and bound the square-root and last factor
below by .9837 and .9355. These bounds yield >1/2
by the rational check below. Thus per tip all the
extra chords share an endpoint (bipartite graph);
there are at most two because the opposite arc is
circular and its circle differs from that endpoint's
radius-d circle.

As in d8cfc4f each base tip loses at least one of its
two consecutive d-edges if the A arc is sampled
internally. If both existed, their endpoints would
be at depth a0 on either side (both in [0,psi] since
d<.359 and psi>30°), at mutual length 2R(a0)<d.
Here 2R(a0)/d=2*k0*sqrt(1-d^2/4)-D*d/2 decreases
strictly and equals 1 at d0. The lost edges at the
two tips are distinct: the lower chain has an
intermediate point by hypothesis, and the upper
chain contains the common unit neighbor. There are
then <=m-2 consecutive and <=4 nonconsecutive
edges, hence <=m+2 cap pairs. If there is no internal
sample on A's arc there are no nonconsecutive edges
at all. In either case add at most the single
exterior-exterior pair to get <=m+3=n, as desired.

The cited prior notes and this one cover all triangle
types near phi, including below it by some eta>0.
No conjecture resolution below that neighborhood
or for triangle-free runner-up graphs is asserted.

Status check: indexed Erdős catalogue/forum (direct
opens unavailable), primary source and Clemen–
Dumitrescu–Liu arXiv:2505.04283v5, repository policies,
shared tracking issue #1138, and related PR search.
*/
import assert from "node:assert/strict";
const M=10000n,sq=x=>x*x;
let count=0;
const check=b=>{assert(b);count++};
check(sq(15300n)+sq(M)/4n<sq(16100n));
check(sq(17321n)>3n*sq(M)&&sq(8661n)>3n*sq(M)/4n&&sq(8660n)<3n*sq(M)/4n);
check(15300n-8661n>6630n);
check(sq(3130n)+sq(9500n)>sq(M)&&sq(8130n)+sq(5800n)<sq(M));
check(sq(8150n)+sq(5800n)>sq(M)&&3130n+5800n>8661n);
check(2n*3150n===6300n&&6300n<6630n);
check(sq(6740n)<sq(M)/4n+sq(5300n));
check(sq(16190n)> (3n*M*M/2n+22362n*M/2n) && sq(22362n)>5n*sq(M));
check(4n*sq(5870n)<4n*sq(M)-sq(16190n));
check(4n*sq(5933n)>4n*sq(M)-sq(16100n));
const d0num=2n*17321n*5933n-16100n*M;
check(d0num<2n*2240n*M&&d0num*16100n<2n*3590n*M*M);
check(sq(9930n)+sq(1120n)<sq(M));
check(3n*(9930n*M/2n-8661n*1120n)>sq(M));
check(16100n*9930n>15970n*M);
check(sq(9600n)+sq(2700n)<sq(M));
check(2n*16190n*1120n<sq(M));
check(sq(9800n)*sq(M)+sq(16190n)*sq(1120n)<M**4n);
check(16190n-9800n<6400n&&6400n*1120n<720n*M);
check(8660n-6400n>2200n);
check(sq(5720n)+sq(2700n)<sq(M));
check(3590n<2n*M-16190n&&3590n<16100n-M);
check(4n*sq(9837n)<4n*sq(M)-sq(3590n));
check(2n*9355n*M<2n*sq(M)-sq(3590n));
check(8n*5870n*9837n*9355n*M-16190n*3590n*(4n*sq(M)-sq(3590n))>2n*M**4n);
check(4n*(2n*M-16100n)<2n*M+16100n);
check(17320n*9837n-3590n*M/2n>sq(M)&&sq(17320n)<3n*sq(M));
let budgets=0;
for(let m=2;m<=500;m++)for(let k=1;k<=100;k++)for(let z=0;z<=m-2;z++){
 const n=m+k+1,unit=3+(m-2-z)+2+Number(k>=2);
 if(unit>n)assert(z===0&&k<=2&&unit===n+1);
 budgets++;
}
console.log({exactScalarChecks:count,budgets});
