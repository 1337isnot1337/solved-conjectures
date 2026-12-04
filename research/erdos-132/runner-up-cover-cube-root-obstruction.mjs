/*
Erdős dot 2 | #132 | PARTIAL THEOREM: polynomial runner-up cover
obstruction. Unlike earlier fixed-cover cases, the allowed cover
size now grows with the order and need NOT meet diameter edges.
Original: Erdős–Fishburn, Conjecture 4,
https://doi.org/10.1016/0166-218X(94)00046-G
Live entry: https://www.erdosproblems.com/132
Discussion: https://www.erdosproblems.com/forum/thread/132
Tracking: https://github.com/1337isnot1337/solved-conjectures/issues/1138

Theorem. There is an absolute rho>0 such that any hypothetical
n-point counterexample to #132 has vertex-cover number of its
SECOND-largest-distance graph greater than rho*n^(1/3).
Consequently that graph has a matching of size >rho*n^(1/3)/2.
In particular every bounded runner-up cover, regardless of
its diameter edges, is ruled out for sufficiently large n.
No assertion is made for unrestricted cover sizes.

1. An elementary dominant-arc lemma.
Suppose a planar n-point set contains m>=2 sites on a circular
arc of angular span at most pi, whose extreme chord is less
than the overall diameter. If m >= (sqrt(3)-1)*n then the
#132 conclusion holds.

Lift the arc angles into an interval of length <=pi, let
omega>0 be the angular separation of the extreme occupied
sites, and put k=floor(m/2). At least k distinct chord labels
come from angular gaps strictly greater than omega/2: each of
the m-2 internal sites except a possible midpoint in angle
contributes at least one such chord to an extreme site. A
label can arise in this list at most twice since the chord
lengths from either fixed extreme are strictly monotone, and
the full extreme chord (also selected) has only one pair.
This gives at least 1+ceil((m-3)/2)=k labels. For every
selected label the graph on the m arc sites is a matching:
two neighbors for one angle would have to be on opposite
sides at the same angular offset, which would use more than
the total span. Each label thus uses at most k pairs wholly
on the arc. The labels are all positive and subdiametral.

If each has multiplicity >=n+1 overall, the pairs not
wholly on the arc must number at least k*(n+1-k). This
exceeds binom(n,2)-binom(m,2): the difference, after
expansion, is
  (m*n/2+m^2/4-n^2/2) + n/2              for m even;
  (m*n/2+m^2/4-n^2/2) + m/2-3/4          for m odd.
The parenthesized term is nonnegative by the threshold,
and the residual is strictly positive. This is a pairing
argument, not a distance-enumeration assumption.

2. Many unit-active sites and one heavy circle.
Normalize the second-largest distance to 1 and write D>1
for diameter. For n>=5 there must be at least two positive lengths:
an equidistant planar set has at most three sites. Hence
a counterexample has a runner-up and m(1)>n.

Let K be a cover of the unit graph of size r and Q its
complement. We do not assume that K covers D. If e is the
number of internal unit edges of K, and z the number of
sites in Q with no unit neighbor in K, then
  m(1) = e+(n-r-z) + sum(max(d(q)-1,0)),
where d(q) counts unit neighbors in K. Each anchor pair
shares at most two unit neighbors, by circle intersection,
and max(d-1,0)<=binom(d,2). The overfull runner-up therefore
implies, with M=r+z,
  M <= e+2*binom(r,2)-1 <= (3/2)*r*(r-1)-1.
So all but M sites are in Q on one or more of the r distinct
unit circles centered at the anchors. Assign each such site
to one of its circles, with ties arbitrary.

A counterexample has at most n distinct distances in total:
all but the single diameter length consume >=n+1 pairs
each, and the pair budget is binom(n,2). Apply the two-curve
bound of Natarajan–Sheffer, *Distinct Distances on Pfaffian
Curves*, Theorem 1.2 (the two-circle specialization of their
theorem, based on the proximity technique of Solymosi–Zahl):
https://doi.org/10.1007/s00454-026-00872-4
https://arxiv.org/abs/2510.04337 .
For m and u sites on two nonconcentric circles its estimate
is c*min(m^(3/4)*u^(3/4),m^2,u^2), with absolute c>0,
uniform in the circles (they have degree two with trivial
Pfaffian chain). Here the two circles are never concentric
because the anchors are distinct. The earlier Pach–de
Zeeuw bound with exponent 2/3 gives the weaker n^(1/4)
cover obstruction by the same argument.

Let B=max(1,c^(-1/2),c^(-4/3)) and rho=1/(32*B).
If m is the biggest assigned group and u any other size,
m>=u, so either u<=B*sqrt(n) or u<=B*n^(4/3)/m.
Assume r<=rho*n^(1/3). Then M<=1.5*r^2<=n/32,
and hence m>=n/(2r) by the pigeonhole principle. Every
other group has size <= B*sqrt(n)+2*B*r*n^(1/3) (also
true of empty groups). Their sum is at most
  B*r*sqrt(n)+2*B*r^2*n^(1/3)
  <= (B*rho+2*B*rho^2)*n <= 17*n/512 < n/16.
Consequently the largest group has size >=29*n/32.
The constants are explicit in terms of the uniform curve
constant; no numerical value for c is assumed.

3. Turn the heavy circle into an eligible arc.
The largest group is a subset of Q, which has no unit
pairs, although it can have D pairs. Pick one site p in
it. At most two sites on its assigned unit circle are
distance D from p (intersect that circle with the circle
centered at p of radius D; they cannot coincide). Delete
these sites. Every remaining site is at distance <1 from p
and therefore at angular displacement <pi/3 from p.
The resulting occupied angles span <2*pi/3. Chord length
is increasing on that span, so if any pair realizes D
it is the unique extreme pair. Delete one of those two
extremes if necessary. The remaining heavy arc has all
chords <1 and loses at most three sites in total.

We now have at least 29*n/32-3 sites in the eligible arc.
If the cover exists, r>=1, hence n>=(1/rho)^3>=32768 and
25*n/32-3 > 3*n/4 > (sqrt(3)-1)*n. Part 1 contradicts
overfull multiplicities. Finally, the endpoints of a
maximal matching form a vertex cover of any graph, so the
runner-up graph of a counterexample must contain the
asserted disjoint pairs. This does not bound general
counterexamples whose runner-up graph has larger covers.

Prior-art scope. Rechecked the live entry/discussion, the
1995 source, and Clemen–Dumitrescu–Liu's partial results
(https://arxiv.org/html/2505.04283v5, section 2).
The curve theorem is an input concerning distinct labels,
not a prior resolution of the multiplicity conjecture.
This argument does not rely on the earlier four-cover
shape classifications or the relative sizes of 1 and D.
The replay tests the integer pair budget and the last
size inference. It is not the proof of the curve bound.
*/
import assert from "node:assert/strict";
let budgets=0,sizes=0;
for(let n=5n;n<=80000n;n++){
  const top=2n*n*n; // compare m^2+2mn with 2*n^2
  const ok=m=>m*m+2n*m*n>=top;
  let lo=0n,hi=n;
  while(hi-lo>1n){const m=(lo+hi)/2n;if(ok(m))hi=m;else lo=m;}
  for(const m of [hi,hi+1n,hi+2n,n])if(m<=n){
    const k=m/2n, gap=k*(n+1n-k)-(n*(n-1n)-m*(m-1n))/2n;
    assert(gap>0n);
    const g4=m*m+2n*m*n-2n*n*n+(m%2n===0n?2n*n:2n*m-3n);
    assert(4n*gap===g4);
    budgets++;
  }
  if(n>=32768n){assert(29n*n-96n>24n*n);sizes++;}
}
console.log({budgets,sizes});
