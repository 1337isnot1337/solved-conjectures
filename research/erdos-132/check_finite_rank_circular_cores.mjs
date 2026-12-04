/*
Erdős dot 2 | #132 | PARTIAL THEOREM | finite-rank circular cores.
The unrestricted Erdős–Pach distance conjecture remains open:
for n>=5 planar sites there is a positive subdiameter distance
of multiplicity at most n.
Entry and discussion: https://www.erdosproblems.com/132
https://www.erdosproblems.com/forum/thread/132
Erdős–Fishburn Conjecture 4: https://doi.org/10.1016/0166-218X(94)00046-G
Related partial results: https://arxiv.org/abs/2505.04283
Repository discussion: https://github.com/1337isnot1337/solved-conjectures/issues/1138

Theorem. Fix a nonnegative integer k. There is a constant C_k
such that in an n-point planar set, if m>=C_k*sqrt(n) sites
lie on a circle and their unit directions from its center are
in a single coset of a group G<=S^1 of torsion-free rank <=k,
then at least m/4 positive subdiameter distances occur at most
n times. Constants are uniform in G, its torsion, the coset and
the positions of the other sites. In particular a subset of any
regular polygon (order unrestricted), or any finite subset of
one circular orbit of a rotation (even an irrational rotation
with gaps and multiple wraps), suffices at this scale. Earlier
f462885 required C*n^(8/9) sites in a progression of length O(n)
within one turn. This result does not cover an arbitrary circle.

1. Uniform overlap lemma. Let z,w range separately in cosets of
G in S^1. For real u,u',v,v' with v,v'>0, two families
u-v*Re(z), u'-v'*Re(w) with (u,v)!=(u',v') have O_k(1)
common values. In fact there are O_k(1) exact pairs (z,w).
Write z=z0*x,w=w0*y with x,y in G; multiplying out gives
  a + A*x + B/x + C*y + D/y = 0,
with A,B,C,D nonzero and |A|=|B|=v/2, |C|=|D|=v'/2;
a=u-u'. Keep the constant monomial only if a!=0.

Use Evertse–Schlickewei–Schmidt, Theorem 1.1 (Annals 155,
807–836): https://annals.math.princeton.edu/2002/155-3/p04
and https://arxiv.org/abs/math/0409604. For each solution
partition the terms into minimal vanishing blocks, all of
size >=2. In a block divide by an arbitrarily fixed term
(with coefficient, and move its -1 to the other side).
The resulting nondegenerate inhomogeneous linear equation
has at most four variables. Its tuple of monomial ratios
belongs to an image of G x G, hence rank at most 2k. Thus
each block permits a uniformly bounded number of ratio
tuples; for size two its ratio is forced. The number of
partitions of at most five terms is absolute.

If the collected differences of exponent vectors span Q^2,
fixing all these ratios leaves at most 16 possible (x,y):
take two independent differences e,f, of coordinates
bounded by 2. For any two solutions, the coordinate-wise
quotient lies in both monomial kernels, hence both its
coordinates have order dividing |det(e,f)|. The exponent
set is in the unit diamond, giving |det(e,f)|<=4: each
difference has l1 norm <=2 and the determinant is at most
the product of the two l1 norms. This gives the bound 16.

The five-term support has possible block sizes 5 or 2+3.
The only collinear triples are the two opposite pairs plus
the origin on their respective axes; the remaining pair
then runs along the other axis. So rank one is impossible
when a!=0. For the four-term support rank one requires two
pairs that run along parallel diagonals (the two opposite
axis pairs are perpendicular). Each diagonal pair cancels
one x-term against one y-term and |x|=|y|=1; then v=v'.
This is excluded when a=0. Rank zero is impossible since
each block has distinct exponents. This proves the lemma.
Let L>=1 be one fixed integer bound for the overlap.

2. Cover by angular cosets. Normalize the core circle to
radius 1 centered at O. If the total number of positive
labels exceeds n, the pair budget bounds the number of
labels of multiplicity >n by n(n-1)/(2(n+1))<n/2, so
discarding the diameter already proves the claim. Otherwise
there are at most n labels. Work with squared distances.

At each positive radius choose a maximal set of pins with
pairwise disjoint positive distance labels to the m core
sites. Each pin sees at least (m-1)/2 such labels (at most
one zero and at most two sites per positive label). At
different radii r,s the parameters (1+r^2,2r), (1+s^2,2s)
of pinned distances differ. The arguments of the cosines
for each pin range in one rotated coset of G, so intersection
is <=L. If there are at least q=ceil(4n/m) selected pins,
take q. Their union of labels has size at least
q*(m-1)/2 - q*(q-1)*L/2 > n, a contradiction: for m>=4
the first term is >=1.5n, and the second is at most
(25/2)*n^2*L/m^2. It suffices to require m^2>=1024*n*L.
Thus the pin count p is less than q and in particular
p<=5n/m. Since each occupied positive radius has a pin,
there are at most p such radii.

Write core directions as gamma*g, g in G. On a fixed
radius, each nonselected point shares a label with a
selected pin of unit direction q0 by maximality. If its
direction is z, cosine equality says gamma*g/z equals
gamma*h/q0 or its inverse, for some g,h in G. Accordingly
z lies in q0*G or (gamma^2/q0)*G. Pins themselves are covered.
This covers all noncenter vertices by B<=2p sets, each of a
single radius and with directions in one coset of G.

3. Weighted charging, not deletion of all mixed labels.
Fix a reference pin in the core and take its >=(m-1)/2
distinct positive squared chord labels. These have parameters
(2,2), with cosine arguments in G. Discard the global diameter
and the <=p labels from O if O is a site. Let M count all sites
on the reference circle, not merely the original m. Each
remaining candidate label has at most M same-circle pairs,
since it has degree <=2 on that circle. If M=n these are
already rare. Otherwise every overfull label needs more than
n-M pairs with an endpoint off the reference circle. Each
off-circle noncenter point sees at most L candidate labels
to each of the B coset sets, by the overlap lemma: a pair of
positive radii has (r^2+s^2,2rs)=(2,2) only if r=s=1.
At a fixed radius and positive pin radius, each value
has at most two partners. Thus the total number of charged
pairs across all candidates is <=2LB*(n-M); double counting
does not hurt this upper bound. The number of overfull
candidates is consequently <=2LB<=20Ln/m. Even if all
discarded labels were distinct, at least
  (m-1)/2 - 1 - 5n/m - 20Ln/m >= m/4
remain, for m>=8 under the displayed square threshold.
This completes the partial theorem.

Scope, limits and dead ends. The use of ESS is uniform even
when G has large or infinite torsion; a fixed-degree or
bounded-height restriction on coefficients is not needed.
A uniform Jarnik bound gave only O(N^(2/3)) shared lengths;
discarding every mixed label also summed over all B^2 pairs
of cosets. The two changes here remove those separate losses.
The argument still needs one low-rank coset to contain a
large subset. It gives no bound on the rank of an arbitrary
concyclic subset, and proves neither full source question.
Searches included the live entry, the Clemen–Dumitrescu–Liu
paper, and comparisons with the analytic point-counting
route (Binyamini–Novikov–Zak, https://arxiv.org/abs/2202.05305).
No reservation or publication.

Below: exact sanity checks of exponent partitions, cosine
phase lifting in finite cyclic groups, and numerical constants
in the pair budget. They do not verify the ESS theorem.
*/
import assert from "node:assert/strict";

function* partitions(n) {
  if (n === 0) { yield []; return; }
  for (const p of partitions(n-1)) {
    yield [...p,[n-1]];
    for (let i=0;i<p.length;i++) {
      const copy=p.map(a=>a.slice()); copy[i].push(n-1); yield copy;
    }
  }
}
const pts=[[1,0],[-1,0],[0,1],[0,-1],[0,0]];
const determinant=([a,b],[c,d])=>a*d-b*c;
let parts=0;
for (const n of [4,5]) {
  let rankOne=0;
  for (const p of partitions(n)) {
    if (p.some(block=>block.length<2)) continue;
    const diffs=p.flatMap(block=>block.slice(1).map(j=>
      pts[j].map((coord,i)=>coord-pts[block[0]][i])));
    const max=Math.max(...diffs.flatMap(a=>diffs.map(b=>Math.abs(determinant(a,b)))));
    assert(max<=4);
    if (!max) {
      ++rankOne;
      assert(n===4 && p.length===2 &&
        p.every(block=>block[0]<2 && block[1]>=2));
    }
    ++parts;
  }
  assert(rankOne===(n===4?2:0));
}
let lifts=0;
for (let N=1;N<=40;N++) {
  const mod=x=>((x%N)+N)%N;
  for (let g=0;g<N;g++) for (let h=0;h<N;h++)
    for (let q=0;q<N;q++) for (const sign of [-1,1]) {
      const gamma=mod(7*N+g+q+3);
      const z=mod(gamma+g-sign*(gamma+h-q));
      assert(sign===1?mod(z-q)===mod(g-h):mod(z-2*gamma+q)===mod(g+h));
      lifts++;
    }
}
let budgets=0;
for (let L=1n;L<=256n;L*=2n) {
  for (let n=1024n*L;n<=131072n;n=n*17n/16n+1n) {
    let m=1n; while(m*m<1024n*n*L) m++;
    for (const s of [m,(m+n)/2n,n]) {
      const q=(4n*n+s-1n)/s;
      assert(q*(s-1n)-q*(q-1n)*L>2n*n);
      assert(s*s>=6n*s+4n*(5n+20n*L)*n);
      budgets++;
    }
  }
}
console.log({parts,lifts,budgets});
