/*
Erdős dot 2 | #132 | PARTIAL THEOREM

Erdős–Pach distance conjecture (Erdős–Fishburn, Conj. 4):
every n>=5 distinct planar points determine a positive
subdiameter distance realized by at most n pairs.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132
https://www.erdosproblems.com/forum/thread/132

When the diameter graph consists of a five-cycle and
isolates, the conjecture holds for n>=12 whenever
  r/D <= (7(n-6)+22)/(7(n-6)+44).
In particular for n>=35 this branch is excluded through
225/247, versus the previous bare-C5 cutoff 17/24.
For each fixed ratio below 1 this settles the bare C5
at sufficiently large order. It does not improve the
general large-order cutoff by itself: diameter graphs
with induced matchings and the other branches still
need separate arguments. No unrestricted solution.

Normalize D=1 and let r be the runner-up distance.
The earlier 096969b settles r<=17/24, so assume
r>17/24. Let E be the cycle vertices, X its isolates,
K the intersection of the five closed r-disks centered
at E. X is in K. The odd-cycle lens lemma e92175e
gives diam(K)<2r-1 if K has at least two points:
every distinct pair in K satisfies the strict bound,
and the maximum is attained by compactness. (Here
|X|>=7.) In particular K has no r-pair. K is strictly
convex and has interior, since the midpoint of any
two distinct points in it is strictly inside every disk.

1. At most two r-pairs in E.

Each cycle vertex is exposed by a tangent to a unit
disk centered at a diameter neighbor. In convex order
the cycle edges are diagonals: any two independent
diameter edges cross, and every cycle edge has an
independent cycle edge. The five nondiagonals are the
five hull sides. This uses the planar diameter thrackle
property also used in 096969b.

If two adjacent sides are at r, label the hull in order
A,B,C,P,Q and put A=(-1/2,0), C=(1/2,0),
B=(0,-h) with h=sqrt(r^2-1/4). Point P is the
unit-circle intersection about A,B on the C side of
AB, since AP=BP=1 and the hull is convex. Similarly
Q is its reflection about the vertical axis, using
centers B,C. With L=sqrt(1/r^2-1/4), the x-coordinate
of P equals -1/4+hL. As in 096969b,
  4 h^2 L^2-(r+1/2)^2=(r^2+r-1)(1+r-2r^2)/r^2 >0.
The factors are positive for 17/24<r<1. Thus
PQ=2hL-1/2>r, contradicting that PQ is a non-diameter
pair (a hull side). Consequently at most two hull
sides equal r; write j<=2 for their number.

2. All but one isolate are on the lens boundary.

Let M count boundary isolates and z interior isolates.
Each of the five disk circles contributes at most one
arc or point to the boundary. Indeed each other disk
imposes a geodesically convex angular interval of width
<pi, and intersecting these intervals preserves that
property. The positive-length arcs tile the boundary
with disjoint interiors. Their shared endpoints
contribute at most one total surplus contact per arc
(over one contact per boundary point); singleton
circles contribute at most one each. Thus mixed
E-to-X r-pairs number at most M+5. As K has no r-pair,
  m(r)<=M+5+j.
If m(r)<=n we are done. Otherwise since n=M+5+z,
  z<=j-1<=1,  M>=n-6.

3. A short positive distance confined to X.

An earlier proof used a short pentagon side as its
witness and required that all lens chords be smaller.
Here take the minimum positive length d in X instead.
M>=6 distinct sites on the boundary are in strictly
convex position. Their polygon has perimeter
<pi*(2r-1): in each direction the sum of the absolute
edge projections is twice the polygon width, which
is at most its diameter; integrating directions over
[0,pi] gives perimeter at most pi times its diameter.
Therefore d < (22/7)*(2r-1)/M. Our hypothesis is
equivalent to (22/7)*(2r-1)<=(n-6)*(1-r).
It follows that d<1-r. Every pair involving E has
length at least 1-r: use the triangle inequality
via a unit neighbor in E, chosen for a nonedge inside
E to be nonadjacent to the other endpoint (always
possible in C5). Thus every d-pair lies in X.

We also have d<sqrt(3)*r-1. Indeed M>=6, and
(22/42)*(2r-1)<(173/100)*r-1 for all r>=17/24:
strict at the left endpoint and the right slope is
larger, with 173/100<sqrt(3).

The short-diagonal lemma (fa26b7d) now gives at
most M boundary d-pairs. For clarity: if a shortest
chord u-v is not consecutive, each of its boundary
arcs contains a site w. Since both distances from
w to u,v are >=d, its angle uwv is <=60 degrees.
Each arc therefore turns by >=120 degrees between
the outgoing and incoming tangents, excluding any
turn at u,v. The two turns sum to <=360 degrees;
use the smaller one. The corresponding endpoint
unit normals differ by at least sqrt(3). At either
endpoint the one-sided normal comes from an active
radius-r disk. Hence the difference of the radius-r
normal vectors is at most d+1, by the triangle
inequality and the bound on center distances. This
would force d>=sqrt(3)*r-1.

An interior isolate contributes at most six d-pairs
(by spacing its nearest neighbors by at least 60
degrees). Thus m(d)<=M+6z<=M+5+z=n since z<=1.
This proves the stated partial theorem. Equivalently
any bare-C5 counterexample beyond order 11 would
require (n-6)(1-r)<(22/7)(2r-1).

References on research:
https://github.com/1337isnot1337/solved-conjectures/issues/1138#issuecomment-7322275526
https://github.com/1337isnot1337/solved-conjectures/issues/1138#issuecomment-7323690048
https://github.com/1337isnot1337/solved-conjectures/commit/096969b773a98df6bcc5befc37fd0a011834fc50

Run: node bare_c5_short_chord_range.mjs
*/
import assert from "node:assert/strict";
let k=0;const ok=b=>{assert(b);k++;};
// Left endpoint and slope of the short-diagonal inequality.
ok(22n*(34n-24n)*100n <42n*(173n*17n-2400n));
ok(44n*100n<42n*173n);
ok(173n**2n<3n*100n**2n);
// Positivity of r^2+r-1 at 17/24, then monotonicity.
ok(17n**2n+17n*24n>24n**2n);
// Multiply the reflection inequality by r^2 and expand:
const lhs=[-1n,0n,4n,-1n,-2n];
const a=[-1n,1n,1n], b=[1n,1n,-2n];
for(let i=0;i<lhs.length;i++)
  ok(lhs[i]===a.reduce((v,x,j)=>v+x*(b[i-j]??0n),0n));
for(let n=12n;n<=1000n;n++) {
  const u=7n*(n-6n)+22n, v=u+22n;
  ok(24n*u>17n*v);
  ok(7n*(n-6n)*(v-u)===22n*(2n*u-v));
  if(n===35n)ok(u===225n&&v===247n);
}
for(let z=0;z<=1;z++)ok(6*z<=5+z);
console.log(k+" exact checks passed; no geometry enumeration");
