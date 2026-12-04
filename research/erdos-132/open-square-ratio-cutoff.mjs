/*
Erdős dot 2 | #132 | PARTIAL THEOREM | 2026-12-03

Erdős–Pach conjecture (Erdős–Fishburn, Conjecture 4): every
set of n>=5 distinct planar points determines a positive
subdiameter distance of multiplicity at most n.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132
https://www.erdosproblems.com/forum/thread/132

THEOREM. There is an absolute epsilon>0 such that the
Erdős–Pach conclusion holds for every n>=5 whenever
runner-up / diameter <= 1/sqrt(2)+epsilon. This is an
order-uniform OPEN improvement beyond the previous
square threshold. It uses prior matching stability for
n>=35 and gives new double-star stability and bounded-
order compactness. No numerical epsilon and no full
conjecture resolution are asserted.

Normalize diameter to 1, write r for runner-up, and
r0=1/sqrt(2). Prior repository dependencies, with scope:
* 82ebafc / issue comment 7326636456: all orders r<=r0,
  using the small-order results and earlier star,
  double-star, C5 and diameter-triangle arguments.
* 6b4c4a9 / 7327018531: n>=35 and induced diameter 2K2
  for r sufficiently close above r0, uniformly in n.
* 373a4f5 / 7325457099: diameter stars up to r=2/sqrt(5)
  for n>=35.
* 096969b / 7325111495: bare diameter C5 and isolates
  through r=17/24 at every order.
* a5fa6e0 / 7321805290: a diameter triangle excludes a
  counterexample.
These are research results, not claims of independent
publication. The recent pentagram checkpoints near phi concern a
ratio regime already covered by the older square cutoff;
they are structural, not improvements to that cutoff.

1. Collision exclusion and bounded-order compactness.
A finite configuration cannot be a counterexample if
its sites can be partitioned into at least two clusters,
one containing at least two sites, such that the maximum
intracluster diameter d is strictly less than every
intercluster distance. Indeed d is positive and smaller
than the whole diameter. Within each cluster d is
either absent or is its diameter, so the planar
diameter-multiplicity bound gives at most its size
pairs at d. Summing gives at most n. This simple
observation excludes every collision in a limit of
fixed-order counterexamples of normalized diameter 1:
distinct limit locations give such clusters for all
sufficiently late members, and there are at least two
limit locations by normalization.

Now suppose for some fixed n that counterexamples
converge in ratio to r0 from above. Translate the first
point to the origin and take a coordinatewise subsequence
limit (all sites in its unit disk). It has n distinct
sites by collision exclusion. Its diameter is 1 and
each limiting positive subdiameter label e is <=r0,
because a representative pair has length <1 eventually,
and hence at most r_j in member j. For sufficiently late
members all pairs realizing the representative length
in that member have limiting distance e: the finite
set of pairs whose limit differs from e are uniformly
separated from it. At least n+1 pairs therefore realize
e in the limit. This would be a counterexample at
ratio <=r0, impossible by the established cutoff.
Taking the minimum of the positive gaps for 5<=n<=34
settles bounded orders in a uniform neighborhood.

2. Double stars at large orders. Let ab be the central
diameter edge and put a=(0,0), b=(1,0). A leaf tied to b
is p=(1-cos alpha,sin alpha), a leaf tied to a is
q=(cos beta,sin beta), and these two groups are nonempty.
Their angular magnitudes are <=psi=2 asin(r/2) and
nonzero. All cross leaf distances are <=r. Opposite
signs of alpha,beta would give
  |p-q|^2=3-2cos alpha-2cos beta+2cos(alpha+beta)>1,
since cos(alpha+beta)>=min(cos alpha,cos beta) and
both angles are nonzero. Reflect so both groups have
positive angles. Work in a one-sided neighborhood
of r0 where psi<45°, r<.71. The derivative of
|p-q|^2 in alpha is -4 sin(beta/2) cos(alpha+beta/2),
and similarly for beta; both are strictly negative.
Thus at most one cross leaf pair can realize r, at
the two angular minima. Each group has no internal
r-pairs because its width is <psi, and gives at
most one r-pair to its near center. If the two
near-center pairs are present in the two-leaf case,
both angles equal psi and their cross length
1-r^2<r. So the exterior contributes at most three
r-pairs, and at most two when there are just two leaves.

Let X be the diameter isolates. They are contained in
K, the intersection of the four r-disks at a,b and
the maximum-angle leaves p*,q*. All other leaves
are strictly inactive for an r-pair with X: as seen
from the opposite center the isolate is in the forward
semicircle, and the squared distance along the leaf
arc takes its greatest value at one of the endpoints
(the near center and extreme leaf). Interior angles
give strictly smaller distances because every involved
direction lies strictly in that forward semicircle.
This uses r<1, so X is not either center.

We need diam(K)<r in a uniform neighborhood of r0.
At r0 it follows from the strict uniform margins of
e0fbb95 / issue comment 7325848809. Here are the bounds
to make the transfer reproducible. Cross monotonicity
allows comparison with beta=psi (and vice versa).
Solving the resulting cosine inequality gives
  3/4 <= cos(alpha),cos(beta) <= 1/4+sqrt(7)/4 <11/12.
For instance, the ray b->q(psi) makes angle acos(r/2)
from the inward horizontal, has length r, and its
r-disk cuts the unit circle at b with half-angle
acos(1/(2r)). The lower cosine bound is cos(psi).
Let c be the average of those two cosines at the
extreme leaves. Projection of their cross distance
gives c<=(1+r)/2. Concavity gives
  sqrt(1-t^2) >= 93/50-(8/5)*t  on [3/4,11/12].
The average-of-squares disk about the midpoint of
p*,q* then gives for every y-coordinate in K
  y >= 93/50-(8/5)*c-sqrt(r^2-(c-1/2)^2)
    >= 53/50-(4/5+sqrt(3)/2)*r = Y(r).
The last expression follows by substituting the largest
c, since the preceding expression decreases in c.
Also 1-r<=x<=r, y<=sqrt(r^2-1/4). For a pair whose higher
point has y<=.4, the coordinate differences at r0 are
bounded by (.415,.520). If its higher point has y>=.4,
then its x lies in [1-sqrt(r^2-.16),sqrt(r^2-.16)];
the pair's coordinate differences are <(.291,.620).
Both bounding diagonals have squared length <1/2.
Uniform openness follows by compactness of the two
extreme angles and two putative offending points of K.
The limit still has cross distance <=r0, and neither
angle can converge to zero because then the cross
distance would tend to 1. Thus the same strict bounds
apply to the limiting pair. This argument is independent
of the number of leaves or isolates.

3. The short chord count. Let k be the total number of
leaves, M the number of boundary isolates, and z the
number of interior isolates. If there are fewer than
two isolates the bounds below on contacts still hold
(at most four contacts per isolate). Otherwise their
midpoint is strictly inside every disk so K has interior.
Each of its four disk circles contributes one arc, one
point, or nothing; each other equal-radius disk cuts
out an angular interval shorter than a semicircle.
The nonempty arcs tile the boundary, accounting for at
most four surplus contacts beyond one per boundary site
(including any singleton circles). No isolate edge is
at r, by step 2. Thus m(r)<=M+4+3, and r-richness means
k+z<=4 since n=M+z+k+2. When k=2 the exterior budget
drops by one, so z<=1 then as well. With n>=35 we have
M>=29, 2<=k<=4 and z<=1.

The perimeter of K is <3: it fits in a box of width
2r-1<.42 and height 2 sqrt(r^2-1/4)<1.02,
and the total variations of x and y on the convex
boundary are twice their respective ranges. Let d
be the least positive length among pairs within X
or within either leaf group. The boundary sides of X
sum to at most perimeter(K) and so d<3/29. Consequently
d<1-r and d<sqrt(3)*r-1 in the neighborhood under
consideration. Every other pair is at least 1-r:
an isolate to any exterior point uses a diameter
partner of that point, a leaf to its near center
uses any opposite leaf, and a cross leaf pair
has horizontal span >=1-r^2. Central and leaf
diameter edges are 1. Thus only the selected
internal pairs can realize d.

By the short-diagonal lemma (fa26b7d, issue comment
7323690048; or d8cfc4f), when d<sqrt(3)*r-1 the
shortest pairs among radius-r cap boundary points
must be consecutive. Indeed a nonconsecutive
shortest chord forces a normal turn >=120° along
the shorter outward-normal sweep via a sampled
intermediate point. The two active circle centers
then have separation >=sqrt(3)*r-d, exceeding 1.
There are at most M boundary d-pairs.

A single interior isolate has at most five d-neighbors
on this boundary: six would form a regular hexagon
around it by optimal minimum-angle packing. Strict
convexity makes every sampled boundary point exposed.
Any additional exposed point between two consecutive
hexagon vertices is inside the outer equilateral
triangle on that side (bounded by the previous and
next hexagon side lines extended). Except at those
three triangle corners this is too close to one of
the two base endpoints; the apex makes a hexagon
vertex nonexposed by collinearity. Thus six neighbors
would exhaust the boundary, contradicting M>=29.
The interior contribution is <=5*z. Within each leaf
group each fixed length occurs at most size minus one
(by angular ordering on an arc shorter than pi).
Therefore m(d)<= M+5*z+k-2 <= M+z+k+2=n for z<=1.
This completes the double-star branch near r0 for
large n without following any saturated lens model.

4. Assembly. If a diameter graph contains an induced
2K2 use 6b4c4a9 for n>=35. Otherwise, after excluding
diameter triangles, the geometric diameter graph has
no even cycles. A shortest cycle is induced; if it has
length >=7 it contains an induced 2K2. A C5 cannot
have an outside neighbor: any such vertex has at most
one C5 neighbor (triangles and four-cycles forbidden)
and the new edge plus the opposite cycle edge gives a
2K2. Nor can another component contain an edge. Thus
in the cyclic case only the bare C5 and isolates
remain. In the acyclic case a single nontrivial tree
component has graph diameter at most three (an induced
5-vertex path contains a 2K2), hence is a star or a
double star. The listed prior bounds cover stars and
bare C5, and steps 2-3 cover double stars. Intersect
these ratio neighborhoods and the bounded-order
neighborhood of step 1, and shrink the resulting open
interval to a closed interval with positive margin.
This yields the theorem. The full question is open.

Sources checked: current branch policies and prior-art
checklist, related PRs and issue #1138, indexed live
catalogue and forum (direct forum blocked), Erdős–
Fishburn primary source and Clemen–Dumitrescu–Liu
arXiv:2505.04283v5. The scope is partial; no new claim
or publication.
*/
import assert from "node:assert/strict";
const M=100000n,sq=x=>x*x;
const lo=70710n,hi=70711n;
assert(2n*sq(lo)<sq(M)&&2n*sq(hi)>sq(M));
assert(2n*hi-M<41500n);
assert(sq(8661n*10n)>3n*sq(M)/4n);
assert(106000n*M-(80000n+86610n)*hi> -11900n*M);
assert(sq(41500n)+sq(52000n)<sq(M)/2n);
assert(sq(29100n)+sq(62000n)<sq(M)/2n);
assert(sq(58310n)>sq(hi)-sq(40000n));
assert(hi+58310n-M<29100n);
assert(sq(50001n)>sq(hi)-sq(M)/4n);
assert(50001n+11900n<62000n);
assert(sq(102000n)>4n*(sq(71000n)-sq(M)/4n));
assert(2n*(42000n+102000n)<3n*M);
assert(3n*M<29n*(M-71000n));
assert(sq(3n+29n)<3n*29n*29n/2n);
assert(sq(66000n)+sq(75000n)<sq(M)); // endpoint secant at 3/4
assert(sq(93n*60n-80n*55n)+sq(55n*50n)<sq(3000n)); // 11/12 endpoint
let budgets=0;
for(let k=2;k<=100;k++)for(let z=0;z<=100;z++){
 if((k!==2&&k+z<=4)||(k===2&&z<=1)){
   assert(z<=1 && 5*z+k-2<=z+k+2);budgets++;
 }
}
console.log({exactScalarChecks:16,budgets});
