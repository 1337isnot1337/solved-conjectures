/*
Erdős dot 2 | #132 | PARTIAL THEOREM | 2026-12-03
https://www.erdosproblems.com/132
https://www.erdosproblems.com/forum/thread/132
https://doi.org/10.1016/0166-218X(94)00046-G

Erdős–Pach conjecture (Erdős–Fishburn, Conjecture 4):
every n>=5 distinct planar sites determine a positive
subdiameter length occurring at most n times.

Normalize runner-up to 1. Let 1.61<=D<=phi, where D
is diameter and phi the golden ratio. Suppose the set
has a unit five-cycle with no diameter chord. In a
counterexample to #132, at least one exterior site
must be at distance D from two adjacent HULL vertices
of the five-cycle, and their mutual separation is
strictly <.51. There are at most three such exterior
sites relative to the cycle. All exterior sites with
a single diameter tie to cycle vertices tie to just
one common cycle vertex (if any). The result applies
to irregular as well as regular diameter pentagrams.
It does not exclude the short-side double attachments.

1. Each cycle vertex is exposed in the five-vertex set,
since it is a unique support point of a unit disk about a
unit neighbor containing the whole cycle. In convex
position no unit edge is a hull side: it must cross
a disjoint edge by the straight-line diameter property.
Thus the five unit edges are the five diagonals of
the hull pentagon. Label its vertices v_i and side
lengths d_i=|v_i-v_(i+1)| in cyclic hull order; all
0<d_i<1 (indices modulo 5). Write lambda_i=2 asin(d_i/2).
The angle between the two unit diagonals at v_i is
lambda_(i+2). Using the isosceles triangles with bases
the two adjacent hull sides and unit legs, the hull
interior angle is
  F_i=180°-lambda_(i+2)-(lambda_(i-1)+lambda_i)/2.
Indeed from the forward side ray to the farther unit
ray the angle is 90°-lambda_i/2, and from the backward
side ray to the other unit ray it is 90°-lambda_(i-1)/2.
These two angle ranges overlap by lambda_(i+2).
Summing F_i gives 540°, so sum_i lambda_i=180°.
Also F_i>60°, since each lambda_i<60°.

2. Multiple diameter ties. The tied pins lie on a
circle of radius D about the exterior site S, and all
pin distances are <=1. Their directions fit one arc
of width <=2 asin(1/(2D))<60°: anchor any one direction;
all others are within that angular bound from it, and
their extreme difference, initially <120°, must obey
the same bound by the chord length constraint. A middle
tied pin would be closer than 1 to every pin: for any
pin not on their D-circle, squared distance along the
arc is strictly convex because directions to that pin
have positive inner product with both extreme rays
(by the unit constraints and D>1), and hence with the
intermediate rays. For all other tied pins their mutual
chords are strictly <1 if one is intermediate. This
contradicts the middle pin's unit neighbors. Thus there
are at most two ties.

If S has two ties, let their pins be (-l/2,T),(l/2,T)
about S=(0,0), T=sqrt(D^2-l^2/4). The other three pins
lie in the common intersection of all three unit disks
(they are within 1 of S by the gap). This cap must
contain a unit edge, since the independence number of
the original 5-cycle is 2. If .51<=l<=1, its diameter
is strictly <1 as follows. The minimum height satisfies
  y>=T-sqrt(1-l^2/4)>=(D^2-1)/(D+1)=D-1>=.61.
The maximum height is <=1. For y>=.889, |x|<=
sqrt(1-.889^2)<.459 by S's disk. For y<=.889 the two
upper disks give |x|<=sqrt(1-(T-.889)^2)-l/2.
At fixed D this upper bound decreases with l on
[.51,1]: its derivative is
 (T-.889)*l/(4*T*sqrt(1-(T-.889)^2))-1/2<0
using 1.53<T<1.619, T-.889<.73, and the square-root
>.68. The bound also decreases with D, so evaluate
at 1.61 and .51. There T>1.5895, giving a bound
<sqrt(1-.7005^2)-.255<.459. The box diameter is
therefore <sqrt(.918^2+.39^2)<1, a contradiction.
Thus l<.51. A diagonal has length 1, so the tied
pins are hull neighbors.

At most three hull sides can be shorter than .51:
their lambda angles are <30° (since .51<2*sin15°)
and the fifth angle is <60°, so four short sides
would make the five angles sum to <180°. Each
eligible side allows only one double attachment in
the whole set: the two radius-D circle intersections
are separated by 2*sqrt(D^2-l^2/4)>D.

3. Single diameter ties. Suppose S is tied only to
v_i. To a pin at distance d<=1 from v_i, the direction
of S from v_i must be within
  beta(d)=acos((D^2+d^2-1)/(2*D*d))
of the pin direction; if the cosine expression is >1
there is no permitted S. This half-angle increases
with d on its feasible domain because D^2-1>1,
and decreases with D for d<=1. In particular
beta(d)<=beta(1)<37°. The two side-pin constraints
require F_i<=beta(d_(i-1))+beta(d_i), so
lambda_(i+2)>46° and
  G(d_(i-1))+G(d_i)>120°, G(d)=beta(d)+asin(d/2).
At d=.75 we have beta(d)<30°, asin(d/2)<22.5°, hence
G(d)<52.5°. Since G(1)<67°, both side lengths must
exceed .75. Also G(.875)<60°: at D=1.61 and d=.875
the cosine expression exceeds
(1/2)*sqrt(1-d^2/4)+(sqrt(3)/4)*d=cos(60°-asin(d/2)).
Thus at least one of the side lengths is >.875.

In consequence each occupied singleton sector i
requires all three angles lambda_(i-1), lambda_i,
lambda_(i+2) to exceed 43° (lambda(.75)>43° and
lambda_(i+2)>46°), with one exceeding 51°
(lambda(.875)>51°). Different sector indices have
different triples, and their union has at least
four angles, one >51° and the rest >43°. Their sum
would exceed 51°+3*43°=180°. So at most one
singleton sector is possible for the whole set.

4. Necessity of a double tie. Suppose there are none.
If the one singleton sector is occupied at v, let S
range over its exterior sites, and K be the common
unit intersection of the five pins. All other sites
are in K. In directions from v, each S makes at
most 37° with each side ray. Since the side rays
enclose F_i>60°, the S directions lie between
them in an angular interval of width <14°: the
intersection of the two angular windows has length
at most 74°-F_i. Thus S-S pairs have length <1.
The angle from either side ray to the farther unit
diagonal ray is 90° minus half a hull-side lambda.
Accordingly an S direction is at least
90°-30°-37°=23° inside each of the two unit rays
(just subtract 37° from the angle to the farther
unit ray). For H in K other than v, the vector
H-v makes an acute angle with both unit rays by
the two disk constraints. Thus its angle to S-v
is at most 67°. Since |H-v|<=1, the cosine rule
and cos 67°>1/3>1/(2D) show |S-H|<D. All pairs
in K are at most 1: for two nonpins use the odd
cycle lens separation in a0d9835, and the pin cases
are by definition. So the diameter graph is just a
star and isolates. This was ruled out at all orders
for 1/D<=1/sqrt(2) in 373a4f5 and its preceding
star-range checkpoints (issue comment 7325457099).
If no singleton sector is occupied either, all points
lie in K, which would make the diameter <=1, contrary
to D>1. Neither branch needs a triangle-free hypothesis.

Current policies, shared #1138, related PR search,
indexed catalogue and forum checked (direct forum
blocked), and later Clemen–Dumitrescu–Liu arXiv:2505.04283v5
noted. No claim or publication; full conjecture open.
*/
import assert from "node:assert/strict";
const M=10000n,sq=x=>x*x;
assert(sq(15300n)<sq(16100n)-sq(M)/4n);
assert(sq(15895n)<sq(16100n)-sq(2550n));
assert(sq(4590n)+sq(8890n)>sq(M));
assert(sq(7005n)+sq(7140n)>sq(M));
assert(sq(9180n)+sq(3900n)<sq(M));
assert(sq(6800n)+sq(7300n)<sq(M));
assert(7300n*M<2n*15300n*6800n);
assert(sq(5100n)<2n*sq(M)-17321n*M&&sq(17321n)>3n*sq(M));
// Fixed-point Taylor upper bound cos 37°, using pi>3.14159.
const L=10n**8n;
const cosUpper=x=>24n*L**4n-12n*x*x*L*L+x**4n;
assert(cosUpper(64577000n)<24n*L**4n*805n/1000n);
assert(64577000n*180n*100000n < 314159n*37n*L);
const sinUpper=x=>120n*x*L**4n-20n*x**3n*L*L+x**5n;
assert(sinUpper(37525000n)<120n*L**5n*375n/1000n);
assert(37525000n*360n*100000n>314160n*43n*L);
assert(sinUpper(44507000n)<120n*L**5n*4375n/10000n);
assert(44507000n*360n*100000n>314160n*51n*L);
assert(sq(7500n)<2n*sq(M)-14143n*M&&sq(14143n)>2n*sq(M));
assert(2n*(sq(16100n)+sq(7500n)-sq(M))*M>17321n*2n*16100n*7500n);
assert(4n*sq(9000n)>4n*sq(M)-sq(8750n));
assert((sq(16100n)+sq(8750n)-sq(M))*2n*M*M >
       (18000n*M+17321n*8750n)*16100n*8750n);
// Excluding S-S: sin(7°)<7*pi/180 and D<1.619.
assert(2n*1619n*7n*314160n<1000n*180n*100000n);
let pairs=0;
for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){
 const ids=new Set([i,(i+4)%5,(i+2)%5,j,(j+4)%5,(j+2)%5]);
 assert(ids.size>=4);pairs++;
}
console.log({sectorPairs:pairs,exactScalarChecks:19});
