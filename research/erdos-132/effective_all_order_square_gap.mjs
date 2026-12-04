/*
Erdős dot 2 | Erdős #132 | PARTIAL THEOREM

Erdős–Pach conjecture (Erdős–Fishburn, Conjecture 4):
Every set of n>=5 distinct planar sites has a positive
subdiameter distance realized by at most n pairs.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132
https://www.erdosproblems.com/forum/thread/132

Combined with research commit 1ce7e5a, this proves the
conclusion for all n>=5 if the squared runner-up/diameter
ratio is at most 1/2 + 2^(-2^142). For n>=35 retain the
much stronger 1/2 + 10^-5. The new constant is very
small: this is an effectivization of bounded-order
compactness (63976f7), not a resolution of #132.

1. Uniform no-collision bound at fixed order.

Normalize the diameter to 1. A counterexample cannot
split into two or more parts, at least one nonsingleton,
with the largest within-part diameter strictly less than
all between-part distances. Such a largest within-part
diameter is positive and subdiameter, and its pairs
number at most n by applying Hopf–Pannwitz within
each part where the length occurs.

Take a Euclidean minimum spanning tree and sort the
edge lengths l_1<=...<=l_(n-1). A shortest pair length
equals l_1 by the MST exchange property. For
1<=j<=n-2, the components of the first j edges have
within-part diameters at most S_j=sum_(i<=j) l_i, by
the tree paths. Every between-part distance is at
least l_(j+1): its tree path has an omitted edge, which
could be replaced to shorten the MST if the pair
distance were smaller. Therefore l_(j+1)<=S_j in a
counterexample, giving S_(n-1)<=2^(n-2) l_1.
A path joining diameter endpoints has length >=1.
In particular every pair has distance >=2^(2-n).

2. Closed polynomial encoding, with no lower bound
needed on the difference of *distinct* subdiameter labels.

Set the first diameter pair at (0,0),(1,0), label the
remaining sites, and let K=2n-4 be the number of
coordinate variables. Write Q_e for the squared distance
of pair e. Partition the pairs into one nonempty diameter
block containing pair 12 and nonempty subdiameter
blocks each of size >=n+1. Designate a representative f
of one subdiameter block as runner-up. For this pattern
use these integer polynomial constraints:
  * Q_e=1 for every diameter pair;
  * Q_e=Q_rep within each subdiameter block;
  * Q_e<=Q_f for every subdiameter pair;
  * 4 Q_f<=3;
  * 2^(2n-4) Q_e>=1 for every pair.

No pair outside the diameter block can attain 1.
Two subdiameter blocks may merge; this can only
increase a positive length's multiplicity. The final
constraints keep all sites distinct. Every feasible point
is therefore a counterexample with runner-up squared
Q_f<=3/4; conversely every normalized counterexample
with that upper bound belongs to some such pattern by
step 1. Each pattern defines a compact basic closed set
(all sites lie in the closed unit disk about the origin).
There are at most M=3*binom(n,2)+1 constraints:
one equality and at most one upper bound per pair,
one lower bound per pair, plus the cap on Q_f.

In fact the first obstruction ratio at a fixed order,
if a counterexample exists, is attained and algebraic:
replace 3/4 by a rational squared cap strictly above the
ratio squared of any one witness and below 1. Minimize
over the finitely many nonempty compact patterns.
This avoids open-stratum issues at both collisions and
equal distances. This gives an exact decision problem
in the existential theory of the reals at each order,
not a practical enumeration and not a decision at
unbounded order.

3. Explicit separation using a published minimum bound.

Use Theorem 1 of Jeronimo–Perrucci–Tsigaridas, SIAM J.
Optim. 23 (2013), 241–255, DOI 10.1137/110857751:
https://arxiv.org/pdf/1112.0544
For K variables, M constraints, even degree bound d
and coefficient bound H (including the objective), a
nonzero minimum on a compact connected component
has absolute value at least
  (2^(4-K/2) * max(H,2K+2M)^d * K)^(-K*2^K*d^K).
Its algebraic degree is at most 2^(K-1)*d^K.

Minimize g=2 Q_f-1 on each nonempty pattern at
5<=n<=34. The established square cutoff (82ebafc
and 63976f7) makes g strictly positive everywhere.
A global minimizer lies on a compact connected
component, and is its minimum too. For our d=2,
K<=64, M<=1684 and H=2^65: the cross-term
coefficient in Q_e is at most 2 before multiplication
by 2^(2n-4), and 2n-4<=64.
Then the base is at most 2^(4+130+6)=2^140
and the exponent at most 64*4^64=2^134.
Consequently (Q_f-1/2)>=2^(-(140*2^134+1)),
strictly greater than 2^(-2^142).
The intended interval lies strictly below the 3/4 cap.
The displayed integer inequalities are replayed below.
No feasibility problem was solved numerically.

Dependencies:
https://github.com/1337isnot1337/solved-conjectures/commit/82ebafc3878d1db2af6dd9c5b28df2fa36868075
https://github.com/1337isnot1337/solved-conjectures/commit/63976f72110be3a4d037fc278d004f36a68a6fb9
https://github.com/1337isnot1337/solved-conjectures/commit/1ce7e5a6f384275ba3b5c8c49b2ae5f49fe1ca22

Remaining gap: beyond this explicit ratio interval, there
is no argument that rules out all distance patterns.
*/
import assert from "node:assert/strict";
const H = 2n**65n, B = 2n**142n;
let checks=0;
for (let n=5n;n<=34n;n++) {
  const K=2n*n-4n, M=3n*n*(n-1n)/2n+1n;
  const S=2n**(2n*n-4n);
  for (const b of [
    K<=64n, M<=1684n, 2n*K+2n*M<=H, 2n*S<=H, 8n<=H,
    16n*H**2n*K<=2n**140n, K*4n**K<=2n**134n,
    140n*K*4n**K+1n<B
  ]) {assert(b);checks++;}
}
assert(B>17n); // 2^-B < 10^-5 and 2^-B < 1/4.
assert(2n**17n>100000n);
console.log(checks+" exact bound checks passed (30 orders); no geometry search");
