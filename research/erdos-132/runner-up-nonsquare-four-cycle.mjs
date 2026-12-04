/*
Erdős dot 2 | Erdős #132 | PARTIAL THEOREM | 2026-12-03

Full Erdős–Pach distance conjecture: every n>=5 distinct planar
sites determine a positive subdiameter distance on at most n
unordered pairs (Erdős–Fishburn, Conjecture 4).
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132 and /forum/thread/132
https://arxiv.org/html/2505.04283v5
https://github.com/1337isnot1337/solved-conjectures/issues/1138

THEOREM. If the runner-up distance graph contains a 4-cycle
that is not a square, the configuration satisfies Erdős #132.
This is a geometric partial theorem for arbitrary coordinates,
without number-field, angular-rank, or general-position
assumptions. A nonsquare 4-cycle anywhere suffices, regardless
of which connected component contains it.

1. Normalize the runner-up to 1. Four distinct sites of a
unit 4-cycle form a rhombus: the two vertices opposite along
the cycle are the intersections of the two unit circles
centered at the other pair. The diagonals sum in square to 4.
The longer diagonal must be the diameter D; the shorter is
at most 1 (if both exceed 1, both are D and the rhombus is
a square). Use coordinates A=(-h,0), B=(h,0), C=(0,k),
E=(0,-k), h^2+k^2=1, D=2h, 0<k<=1/2.

2. Every outside site is in the closed unit lens about A,B.
Suppose P=(x,y) outside the four sites is at distance D from A.
Then x<h (on that circle equality identifies B). The larger
squared distance from P to C,E is 1+2h(h-x)+2k|y|>1.
It must be D^2. Reflect in the horizontal axis so that
|P-C|=D. Solving the two radius-D circle equations yields
    x=-h/2 +/- k sqrt(4h^2-1/4).
The minus sign, or any x<0, makes |P-B|^2=D^2-4hx>D^2.
If x>0, then x< -h/2+2hk<=h/2, and
|P-B|^2>2h^2>1, strictly below D^2. Both are forbidden.
If x=0, equality in the circle formula forces hk=1/4.
Also |y|=sqrt(3)h, and the nearer of C,E is at distance
sqrt(3)h-k. This lies strictly between 1 and D: the lower
bound follows from h>=sqrt(3)/2, k<=1/2, with equality
possible only at k=1/2, h=sqrt(3)/2, incompatible with
hk=1/4. The upper bound follows from sqrt(3)<2. Again
impossible. By reflection no outside site can be at D from B.
Since no distances in (1,D) are allowed, this gives the lens.

The lens has inequality x^2+y^2+2h|x|<=k^2. Thus outside
sites have norm strictly less than k (equality would give
C or E). The sites other than A,B therefore have no unit
pairs except C,E when k=1/2. A site other than C,E has
at most one unit link to A,B: the two unit-circle
intersections are exactly C and E. If k<1/2 the unit
count is <=4+(n-4)=n. If k=1/2 this is also true unless
every outside site has exactly one such link.

3. In the remaining case h=sqrt(3)/2 and k=1/2, all sites
except A and B lie on the two 60-degree boundary arcs of
the lens. They include the common endpoints C,E. Choose any
strict interior point of either arc (one exists because
n>=5). Let s be its distance to the OTHER anchor, the one
whose circle it is not on. Thus
             sqrt(3)-1 <= s < 1.
We bound the multiplicity of this realized label.

Within either individual arc, a site has at most one neighbor
at distance s, since the chord angle 2 asin(s/2) is >30°.
From a point P on one arc, the distance as a function along
the opposite arc has no interior local maximum. For example,
if P is on the right arc about A and Q moves on the left
arc about B, then P-B has negative horizontal component
and Q-B also points to the left. The full-circle maximum
requires Q-B to be antiparallel to P-B, and is therefore
outside the opposite arc. The squared distance function
is a nonconstant cosine plus a constant; two solutions
on the arc can only surround its unique minimum, so both
endpoint distances would be at least s. But one endpoint
of P's own arc is at chord angle at most 30° from P
(these are the same two endpoints), giving distance
<=2 sin(15°)<sqrt(3)-1<=s. Hence there is at most one
contact on the opposite arc. These arguments include the
endpoints, which can be assigned arbitrarily to one arc.
Thus the s-distance graph inside the lens has degree <=2.

There is more slack at every site P making an s-link to
one of A,B: it has no s-neighbor in the lens. To see this,
write alpha for its unsigned radial angle on its own arc,
so 0<=alpha<30°. Its squared distance to the OTHER anchor
is s^2=4-2sqrt(3) cos(alpha). The larger squared distance
to C,E is 2-sqrt(3) cos(alpha)+sin(alpha). Their difference
is 2-2cos(30°-alpha)>0. The largest distance on either
arc is attained at an endpoint (on its own arc by angular
monotonicity away from P, on the other by the no-interior-
maximum observation). So every lens distance from P is <s.
If t lens sites make s-links to A or B, there are exactly
t such edges, but the lens's own s-graph now has at most
(n-2)-t edges, by maximum degree two on the remaining
(n-2)-t vertices. The total multiplicity is <=n-2. This
completes the nonsquare 4-cycle case.

Boundary: the argument for k<=1/2 does not cover a square,
where h=k=1/sqrt(2) and both diagonals equal D. Nor does it
apply to runner-up graphs with girth >=5. The independent
triangular-lattice rhombus lemma in c23c62c was limited to
components with at most three directions; the present proof
allows any placement of all sites. The short numerical
checks below are regression checks of strict inequalities,
not a configuration search or a substitute for the proof.
*/
import assert from "node:assert/strict";
let circleChecks=0,arcChecks=0;
for(let i=1;i<=10000;i++){
  const k=i/20000,h=Math.sqrt(1-k*k),x=-h/2+k*Math.sqrt(4*h*h-.25);
  if(x>0)assert(4*h*h-4*h*x>1+1e-10);
  else if(x<0)assert(4*h*h-4*h*x>4*h*h);
  circleChecks++;
}
for(let i=0;i<10000;i++){
  const a=Math.PI/6*i/10000, s2=4-2*Math.sqrt(3)*Math.cos(a);
  const e2=2-Math.sqrt(3)*Math.cos(a)+Math.sin(a);
  assert(s2-e2>0);
  assert(Math.abs(s2-e2-(2-2*Math.cos(Math.PI/6-a)))<2e-14);
  arcChecks++;
}
assert(2*Math.sin(Math.PI/12)<Math.sqrt(3)-1);
console.log({circleChecks,arcChecks});
