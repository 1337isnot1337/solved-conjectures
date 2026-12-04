/*
Erdős dot 2 | #132 | PARTIAL THEOREM: near-half circular density.
Primary source: Erdős–Fishburn, Conjecture 4,
https://doi.org/10.1016/0166-218X(94)00046-G
Live entry: https://www.erdosproblems.com/132
Discussion: https://www.erdosproblems.com/forum/thread/132
Issue: https://github.com/1337isnot1337/solved-conjectures/issues/1138

For sufficiently large n, #132 holds whenever one circle
contains at least n/2+1024*sqrt(n) of the n sites. No constraint
on diameter endpoints, or on the complement of the circle.
Also, independently, if m>=n/3+epsilon*n sites lie in one
angular coset of an order-N subgroup on a circle, with N<=2n,
then #132 holds for sufficiently large n (depending on epsilon).
The second result is about a grid whose order is bounded,
not an arbitrary circle with one-third of the sites.
These improve/extend 2faa163's two-thirds density result.
The unrestricted conjecture is open.

1. Circle-angle preliminaries.
A counterexample has at most floor(n/2) distinct labels
including diameter: all others use at least n+1 pairs,
while the diameter uses at least one. Normalize the large
circle to radius one and take A to include all its sites.
Write m=|A|, k=n-m. Treat A as an angle set in the circle
group modulo 2*pi. The signed angular difference set S=A-A
has s=|S|<=n+1, since one positive chord gives at most two
signed differences, and zero adds one. For the first theorem
let H be the translation stabilizer of S. It is finite since
S is nonempty finite. Its order N gives its angular step
2*pi/N. Put r=|A/H| and j=|S/H|, where the quotient notation
counts occupied cosets. By Kneser's theorem
  s=j*N >= (2*r-1)*N >= 2*m-N.
See https://arxiv.org/abs/1303.3539 (DeVos's Theorem 1).
Because m>=n/2+1024*sqrt(n), N>=2*m-s>=1024*sqrt(n).
Also r*N<=s, j<=2*r, and r<=2*sqrt(n)/1024:
use m<=r*N, s<=n+1<2*m, and r<=s/N.
In the quotient group, Plunnecke–Ruzsa applied to A/H and
its negative gives
  |(S-S)/H| <= 2^4*r = 16*r
from |S/H|<=2*r. See Petridis
https://arxiv.org/abs/1101.3507 and the Plunnecke–Ruzsa form
https://people.maths.ox.ac.uk/greenbj/papers/additive-combinatorics.pdf
Theorem 4.4.1. These results apply to finite subsets of any
abelian group, so the quotient need not be finite.

2. Convex cosine graph, using many translated grids together.
If a,b are real and a*b!=0, the graph y=acos(a-b*cos(x)) for
x in [0,pi] and |a-b*cos(x)|<=1 consists of at most three
strictly convex/concave open pieces plus at most four points
(endpoints and splitting). The equality also permits the
negative branch -y with the same bounds. This follows because
the second derivative has, up to a nonzero factor and positive
denominator, numerator
  a*b*cos(x)^2+(1-a^2-b^2)*cos(x)+a*b,
a nonzero quadratic. Each branch is monotone, so after
multiplying both coordinates by N/(2*pi) its total variation
in Manhattan length is at most N. There is no dependence on
how close a,b are to a linear exceptional case.

A point P off the unit circle, of radius z>0 and phase phi,
meets a circular site at angle theta at an internal chord
length squared 2+2*cos(x) only when
  cos(theta-phi)=a-b*cos(x), a=(z^2-1)/(2z), b=1/z.
Here x=pi-v for a canonical chord angle v in S intersect
[0,pi], and z!=1 so the curvature argument applies. On each
branch a contact is represented uniquely by its vertex angle
and chord label. Lifting the phase and angles in a branch
does not change their classes modulo 2*pi/N. On a strictly
convex/concave piece consecutive contacts have distinct
displacement vectors (their secant slopes are strictly
monotone). After scaling, the first coordinate displacements
modulo one are from (S-S)/H and the second from S/H.
There are therefore at most 32*r^2 possible fractional
coordinate pairs for the displacement vectors, even as
consecutive contacts switch between translated grids.

For a Manhattan norm bound R>=1, each fractional pair
provides at most (2R+1)^2<=9R^2 vectors, so there are at most
288*r^2*R^2 in total. If h>=576*r^2 consecutive displacements
occur on a piece, set R=sqrt(h/(576*r^2)). At least h/2 vectors
have norm at least R, while their total norm is at most N.
Hence h<=(48*r*N)^(2/3). If h<576*r^2 use that bound instead.
Allowing six pieces and eight exceptional points gives at most
  E = 14+3456*r^2+6*(48*r*N)^(2/3)
contacts between P and the circle at the internal chord labels.
This works without assuming the different cosets share a
common phase. The case z=0 causes only length 1, which is
excluded from the selected labels below.

A simpler special case will be useful. For two families of
squared lengths u+v*cos(theta), u'+v'*cos(theta'), both
nonzero amplitudes, each angle family in a bounded number of
H cosets, unequal shifts u!=u' imply only O(N^(2/3)) common
labels. After solving for the second cosine the affine
constant a is nonzero. Fold angle cosets into [0,pi] (at most
two arithmetic grids per coset), and apply the same proof
with integer displacements to each pair of translated grids.
The constant depends only on the number of cosets, not on
phases, amplitudes or shifts. We use the bound only for a fixed
absolute number of cosets. This is the lattice-arc idea of
2faa163, but uses the entire angular interval.

3. Finish for r>=2.
Let L be the number of circular chord labels after omitting
the global diameter if present and length 1 if present.
Then L>=(s-5)/2, and every retained label has at most m
occurrences wholly on the circle (degree at most two).
When r>=2, N<=(n+1)/3 by Kneser. Using m>=n/2 and k<=n/2,
  L-(k-1)/2 >= (s-k-4)/2
                >= n/12-13/6 >= n/16   (n>=104).
On the other hand, E<=n/32 for sufficiently large n:
3456*r^2<=13824*n/1024^2<n/64, and the other terms are
O(n^(2/3)) since r*N<=n+1. Off-circle pairs contribute at
most binom(k,2) and cross pairs contribute at most k*E to
these labels together, including the case of an off-circle
center since length 1 was omitted. Thus the pairs not wholly
on the circle number less than k*L on these labels if k>0
(and zero if k=0). But counterexample multiplicities would
require at least (k+1)*L. This proves the first theorem for
the multi-coset case.

4. Single-grid case and the one-third corollary.
It suffices to prove the second theorem for m>=n/3+epsilon*n
and N<=2n. The first theorem's r=1 case is contained in this
by taking epsilon=1/6 (and N<=n+1). Write A subset alpha+H
and absorb all sites of X that lie in that angular grid.
Its internal chord label set has size at least (m-1)/2
(use a single vertex and at most two mates per length).
Every point P of nonzero radius z not in A has at least
m/2 pinned labels to A (at most two per label).

If some P on the same circle is off-grid, its pinned labels
are disjoint from the internal A chord labels: equality
of cosines would put its angular phase in alpha+H.
If there is also a Q of radius not in {0,1}, its pinned
labels have a different squared shift from the first two
families. Their pairwise overlap bounds from section 2
give a union of size (3*m-1)/2-O(N^(2/3))>n/2.
Otherwise the whole set lies on the circle plus at most
its center. Any circular label other than length 1 and
the diameter is then rare by the degree-two bound, and
such a label exists since m is large. Thus assume all
sites on the circle belong to A.

If at most one point lies off the circle, that point is
either the center (choose a short chord other than length 1)
or has only O(N^(2/3)) contacts at internal chord labels
by the special case of section 2. In the latter case the
linear number of circular labels cannot all be augmented
by off-circle pairs, so a subdiameter label is rare.

Otherwise there exist noncenter exterior points.
The internal labels of A have squared shift 2, and the
pinned labels of P have shift 1+z^2. If two noncenter
off-circle points P,Q have unequal radii, there are three
different shifts and hence all three label sets have only
O(N^(2/3)) pairwise overlaps. Their union has size at least
(3*m-1)/2-O(N^(2/3))>n/2 for large n by the fixed epsilon
assumption. Thus all noncenter off-circle points have the
same radius z!=1. For phases phi_P and phi_Q at this
radius their pinned label sets are disjoint unless
phi_P-alpha and phi_Q-alpha agree modulo H up to sign:
an equality of cosines gives exactly one of those two
linear congruences. Disjointness would give the same
three-set count (only overlaps with the circular set need
curvature). Hence the off-circle noncenter sites form a
set B with all phases in two opposite translates of H
about alpha, i.e. phi+H and 2*alpha-phi+H for a fixed phi.
Here |B|>=k-1 by omission of at most the center.

Now use the three distance families within A, within B,
and across A,B. Their squared shifts are 2, 2*z^2, 1+z^2,
all distinct. The first angles lie in H, the second in
at most three H cosets, and the cross angles in at most
two, so the special cosine bound cuts pairwise overlaps
to O(N^(2/3)). For |B|>=1 their sizes are at least
(m-1)/2, (|B|-1)/2 and m/2, using circle intersections.
Their union therefore has size at least
n/2+m/2-O(N^(2/3))-3/2 > n/2 for sufficiently large n.
Contradiction. This also handles the case of a single
noncenter point together with the center. No special
placement of diameter pairs is required.

The new mechanism in section 2 is to count fractional
classes of DISPLACEMENTS instead of separately counting
contacts for every pair of occupied cosets. A direct sum
over coset pairs loses the square-root threshold.
The remaining obstacle at the half threshold is that
Kneser need not give N of order sqrt(n) when the circle
contains n/2+o(sqrt(n)) points and more than one coset.

Rechecked the live entry and discussion, earlier 2faa163 and
94b1f37, and the distinct-distance context in
https://arxiv.org/html/2505.04283v5. The additive theorems
are inputs, not resolutions of #132. Replay tests exact
coset/budget implications and exact modular
phase-collision cases; neither is required for the proof.
*/
import assert from "node:assert/strict";
let budget=0;
for(let n=104n;n<100000n;n++){
  const m=(n+1n)/2n,k=n-m,N=(n+1n)/3n;
  const s=2n*m-N;
  assert(8n*(s-k-4n)>=n); // (s-k-4)/2 >= n/16
  budget++;
}
assert(13824n*64n<1024n**2n);
let cosetChecks=0, seed=271828182n;
const rand=n=>{ seed=(1664525n*seed+1013904223n)%4294967296n;return Number(seed%BigInt(n)); };
const dif=(a,b,q)=>new Set([...a].flatMap(x=>[...b].map(y=>(x-y+q)%q)));
for(let q=3;q<=100;q++)for(let j=0;j<120;j++){
 const A=new Set(Array.from({length:1+rand(q)},()=>rand(q))), S=dif(A,A,q);
 const HH=Array.from({length:q},(_,i)=>i).filter(h=>[...S].every(x=>S.has((x+h)%q)));
 const Ah=new Set([...A].flatMap(a=>HH.map(h=>(a+h)%q)));
 const N=HH.length,r=Ah.size/N;
 assert(S.size>=(2*r-1)*N);
 if(S.size<=2*Ah.size)assert(dif(S,S,q).size<=16*r*N);
 cosetChecks++;
}
let phaseChecks=0;
for(let N=5;N<=85;N++){
 const q=11*N, selected=Array.from({length:N},(_,i)=>11*i);
 // cos(alpha)=cos(beta) iff their folded residue indices agree.
 const F=p=>new Set(selected.map(a=>{let x=(a-p+q)%q;return Math.min(x,q-x);}));
 for(let p=0;p<11;p++)for(let z=0;z<11;z++){
  const collision=[...F(p)].some(x=>F(z).has(x));
  assert(collision===((z-p)%11===0||(z+p)%11===0));
  phaseChecks++;
 }
}
console.log({budget,cosetChecks,phaseChecks});
