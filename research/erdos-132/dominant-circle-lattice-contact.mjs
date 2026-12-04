/*
Erdős dot 2 | #132 | PARTIAL THEOREM: stronger circular-density
obstruction, with no exclusion of diameter endpoints.
Primary source: Erdős–Fishburn, Conjecture 4,
https://doi.org/10.1016/0166-218X(94)00046-G
Live entry: https://www.erdosproblems.com/132
Discussion: https://www.erdosproblems.com/forum/thread/132
Tracking: https://github.com/1337isnot1337/solved-conjectures/issues/1138

Theorem. For all sufficiently large n, if a circle contains at
least (2*n+3)/3 of the sites of X, a positive subdiameter length
has multiplicity at most n. In particular for any fixed
epsilon>0, density >=2/3+epsilon suffices at large n.
A precise sufficient size gate in the proof is that
L=floor(7*N/24)-1 >=1152^3, where N is the angular grid size
deduced under the counterexample hypothesis. It is enough to
impose this with N replaced by ceil((2*n+3)/3).

This strengthens the circular-core statement in 94b1f37, which
used density >5/6 (asymptotically) and excluded diameter
endpoints from the circle. The difference-set step below is the
same elementary 3/2 lemma. The new step counts long-chord links
from each point off the circle via a convex lattice-arc bound,
which is proved here directly. The general conjecture remains
open; no density conclusion is claimed around or below 2/3.

1. A regular grid is forced, not assumed.
Assume every subdiameter label has multiplicity at least n+1.
There are at most floor(n/2) labels including the diameter:
if b counts short-of-diameter labels, then
b <= floor((binom(n,2)-1)/(n+1)) <= floor(n/2)-1
(the diameter occupies at least one pair). Let m be the number
of all sites of X on the given circle, and A their angle set in
R/(2*pi*Z). Put S=A-A. A chord length specifies at most two
signed angular differences, hence |S|<=n+1<3m/2.

For d=a-b in S, the translates A-a and A-b both lie in S,
so |A intersect (A+d)|>=2m-|S|>m/2. If d,e are in S, find x
in both A intersect (A+d) and A intersect (A-e); then x-d,x+e
are in A, so d+e is in S. Thus S is a finite subgroup of the
angle circle. Its order N lies between m and n+1. Up to rotation
the m sites lie on the regular N-grid, and every grid chord
occurs among those m sites because each grid difference is in
S. Let k=n-m be the number of off-circle sites. Our hypothesis
implies k<=m/2<=N/2.

Write L=floor(7*N/24)-1. Choose the L positive chord labels
with angular indices floor(N/2)-1 through floor(N/2)-L.
The largest grid chord is omitted, so every selected label
is strictly below the diameter of X, regardless of whether
a diameter endpoint lies on the circle. After rescaling the
circle to radius one, these lengths have squared form
  2+2*cos(t),  0<=t<=7*pi/12,
with t on a shifted grid of step 2*pi/N. Specifically
t=pi-2*pi*j/N and t*N/(2*pi)<=L+1/2. Each is >6/5 in length:
the minimum squared bound is 2+2*cos(7*pi/12)
=2+(sqrt(2)-sqrt(6))/2 > 36/25.
Within the m circular sites each label occurs at most m times
by the circle intersection bound (at most two incidences per
site for a fixed radial chord).

2. Off-circle contact lemma.
Fix any point P off the circle, with radius z and angle phi
from its center, in the normalized coordinates. z=0 gives
no selected contact (all distances 1). If a selected contact
exists, triangle inequalities give 1/5<z<=3. A grid site of
angle theta at one of the selected lengths from P satisfies
  cos(theta-phi)=a - b*cos(t),  a=(z^2-1)/(2z), b=1/z.
Let T=2*pi*(L+1/2)/N. On the connected subset of [0,T]
where |a-b*cos(t)|<=1, the two branches for theta-phi
are +/-f(t), where f(t)=acos(a-b*cos(t)). For a single branch
both coordinates, multiplied by N/(2*pi), lie on a translate
of the integer lattice at contacts (t is a chord grid index,
theta a vertex grid index; angles can be lifted on each branch).
There is at most one actual vertex per lifted point on each
branch. Counting both branches may double-count an endpoint,
which is harmless.

Each branch has coordinate variation O(L), uniformly.
Indeed the cosine varies by <=b*T^2/2. For 0<=x<=y<=pi,
cos(x)-cos(y)>=2*((y-x)/pi)^2, by the sine product and the
chord bound for sine on [0,pi/2]. Hence the variation of f
is at most (pi*sqrt(b)/2)*T <4*T because b<5.
On the rescaled lattice plot, the total Manhattan length
of each branch is therefore <=5*(L+1/2)<=7.5*L.

Moreover each branch splits into at most three strictly
convex or concave open pieces. Put x=cos(t), g=a-b*cos(t).
Apart from the fixed factor -b and the positive denominator
(1-g^2)^(3/2), the second derivative of f is
  x*(1-g^2)+b*g*(1-x^2)
  = a*b*x^2+(1-a^2-b^2)*x+a*b.
Since z is nonzero and z!=1, a*b!=0, so this polynomial
has at most two roots on the monotone cosine interval.
The possible branch endpoints where acos is singular,
and the splitting points, can each contribute at most
one extra lattice point.

For a strictly convex or concave graph piece in a translated
integer lattice, its consecutive contact points in increasing
first coordinate have pairwise distinct displacement vectors:
the secant slopes are strictly monotone. If there are h>=18
such vectors, at most h/2 have Manhattan norm <=sqrt(h/18),
since the count is bounded by (2*sqrt(h/18)+1)^2<=h/2.
The sum of the norms is therefore at least h*sqrt(h/18)/2.
That sum is at most the Manhattan branch length <=7.5*L.
So h<= (15*sqrt(18)*L)^(2/3) <16*L^(2/3). If h<18 the
piece has <=18 points already. We can uniformly allow
19*L^(2/3) contacts per open piece. Six pieces and at most
eight exceptional endpoints give <=128*L^(2/3) contacts
from P to circular sites at all selected lengths together.
This elementary lattice-step proof is the needed form of
Jarnik's convex-arc argument (background:
https://personal.science.psu.edu/rcv4/Jarnik.pdf).
In particular its constant does not deteriorate when P
approaches the circle or the extrema of the cosine branches.

3. The pair budget contradicts counterexample.
For N>=192, L>=9*N/32, hence binom(k,2)<=k*N/4<=8*k*L/9.
For L>=1152^3 the off-circle contact lemma gives each P at
most L/9 links to the circle across all selected labels.
Thus all pairs not wholly on the circle contribute at most
k*L to those labels together. But if each of the L labels
occurs at least n+1 times globally, and contributes at most
m circular pairs, at least (k+1)*L such additional pairs
are required. Contradiction.

Prior-art scope: compare 94b1f37 and the newer fixed-cover
theorem e3a225e; neither gives this unrestricted-circle
density bound. The related bounds on a circle versus an
arbitrary set (McDonald–McDonald–Passant–Sahay,
https://math.colgate.edu/~integers/v55/v55.pdf) count all
distinct distances and do not give the selected long-label
contact count used here. The live statement/discussion and
Clemen–Dumitrescu–Liu https://arxiv.org/html/2505.04283v5
still leave the general conjecture open.

Replay: exact integer and rational-identity regression.
No numerical search is used for the proof or threshold.
*/
import assert from "node:assert/strict";
let budgets=0,curvature=0;
for(let n=5n;n<=120000n;n++){
  const b=(n*(n-1n)/2n-1n)/(n+1n);
  assert(b+1n<=n/2n);
  const m=(2n*n+5n)/3n;
  assert(2n*(n+1n)<3n*m);
  const k=n-m;
  for(const N of [m,m+1n,n,n+1n])if(N>=192n){
    const L=7n*N/24n-1n;
    assert(32n*L>=9n*N && 2n*k<=N);
    assert(9n*k*(k-1n)<=16n*k*L);
    budgets++;
  }
}
const M=37n;
for(let a=-40n;a<=40n;a++)for(let b=1n;b<=40n;b++)for(let x=-M;x<=M;x+=3n){
  const g=a*M-b*x; // a,b,x each scaled by M, g by M^2
  const lhs=x*(M**4n-g*g)+b*g*(M*M-x*x);
  const rhs=a*b*x*x+(M*M-a*a-b*b)*x*M+a*b*M*M;
  assert(lhs===M*rhs);curvature++;
}
console.log({budgets,curvature});
