# Kelly–Ulam: degree-refined tests of two doubled-site inflations

2027-01-02. **Research only; general conjecture OPEN.** This is a further test of the residual cases in [ORDINARY-INVOLUTION-SKELETONS.md](ORDINARY-INVOLUTION-SKELETONS.md), not a conjecture resolution. Direct self-audit, no independent review, no Lean verification, priority unverified.

## Results

Let K be a finite prime graph of order at least four. Write K[u:l] for the inflation of u by a two-vertex fiber with edge indicator l in {0,1}; K[u:l,v:m] for two distinct doubled sites. Assume v,v' are automorphic in K, neither equal to u. Suppose the ordinary decks of the two candidate parents K[u:l,v:m] and K[u:l,v':m] agree.

1. Their site adjacency indicators agree, and for every skeleton degree d the number of common neighbors of u,v having degree d equals the corresponding number for u,v'. In the setting of two-point orbits of the previous note, this is the stronger necessary restriction (B diag(z^{d_i}) B)_ij=0 identically, not merely (B^2)_ij=0. In particular, a degree class with a nonzero signed two-step contribution excludes the mate.
2. If both u,v and u,v' have skeleton distance at least three, there is a full Laurent-polynomial interaction invariant of the two marked sites given in Section C. It includes degree-decorated paths at lengths three and four: at distance at least three all symmetrized internal-degree counts of length-three paths must agree; at distance at least four all center-degree and symmetrized side-degree counts of length-four paths must agree.
3. For a sole doubled site, equality of ordinary decks forces equality of the skeleton degree and the entire neighborhood-degree multiset at the proposed sites. Therefore a prime skeleton whose first two degree-refinement rounds separate its automorphism orbits has no unresolved single-doubled-site inflation. This condition can be combined with the prior deleted-characteristic-polynomial criterion.

These are sufficient tests for reconstruction when BGW fiber recovery and the preceding note have reduced the candidate set to these possibilities. They do not assert that equality of the tests implies equal decks.

## A. Known inputs and prior-art scope

The ordinary deck recovers total edges and hence every deleted vertex's degree. The multiset of the parent degrees of the neighbors of a deleted vertex is also recoverable from its card and the parent's degree histogram; this is classical, attributed to Nash-Williams, *The reconstruction problem*, in *Selected topics in graph theory* (1978), 205–236, Lemma 3.3. Arvind, Köbler and Verbitsky, *On the expressibility of the reconstructional color refinement*, https://arxiv.org/pdf/2406.09351, Lemma 4, explicitly give a stronger color-refinement-deck formulation; published https://doi.org/10.1016/j.tcs.2025.115321. That paper proves connectedness recognition from a stable-coloring card deck, not universal reconstruction or the inflation criterion here. The meanings of first and second refinement are degree and multiset of neighbor degrees; do not assume that arbitrary higher parent-round colors are reconstructible.

Brignall–Georgiou–Waters arXiv:1112.1509v2, Theorem 3.2, Lemmas 3.3–3.5 and Theorem 4.1 supply the recognizable prime skeleton, fiber types and absent-type reduction. Sathiyabama–Monikandan https://doi.org/10.1016/j.disc.2025.114881 have generalized join reconstruction results; full article remained unavailable, so overlap cannot be excluded. Earlier discussion of rooted generalized cospectrality https://arxiv.org/abs/2408.02488 and ordinary walk invariants remains relevant; direct targeted searches for degree-refined common-neighbor reconstruction and decorated walk cancellation yielded the classical neighborhood-degree invariant, not the exact reduction below. No novelty claim is warranted.

## B. Degree-polynomial interaction

Put d_x=deg_K(x), a_uv=A_K(u,v), P_H(z)=sum_{x in V(H)} z^{deg_H(x)}.

e(K[u:l,v:m]) = e(K)+d_u+d_v+l+m+a_uv.
Thus a_uv=a_uv' because v,v' are automorphic and total edges reconstruct.

The single-site change is exactly

P_{K[u:l]}-P_K = 2z^{d_u+l}-z^{d_u} + (z-1) sum_{x in N_K(u)} z^{d_x}.

Indeed the doubled site replaces one term by two equal terms and every external neighbor receives one extra neighbor. If two sole-site candidates have the same ordinary deck, equality of edge counts first gives equal d_u, then equality of P gives equal neighborhood-degree multiplicities. This proves 3, including the distinction between parent and skeleton degrees.

For two sites define the mixed difference
D_P(u,v)=P_{K[u:l,v:m]}-P_{K[u:l]}-P_{K[v:m]}+P_K.

At every x other than the two centers, the four terms give
z^{d_x}(z^{A(x,u)}-1)(z^{A(x,v)}-1).
This is (z-1)^2 z^{d_x} if x is adjacent to both sites and zero otherwise. At u itself the mixed term is
(z^{a_uv}-1)(2z^{d_u+l}-z^{d_u}),
because doubling v shifts the external degree at u by a_uv both before and after doubling u. Similarly at v. Therefore

D_P(u,v)=(z-1)^2 sum_{x in N(u) intersect N(v)} z^{d_x}
+(z^{a_uv}-1)(2z^{d_u+l}-z^{d_u}+2z^{d_v+m}-z^{d_v}).

There are no common neighbors at u or v themselves, since K has no loops. Deck equality gives P of the two parents equal; K[v:m] and K[v':m] are isomorphic. Thus D_P equal. Last terms coincide by adjacency equality, and cancellation of the nonzero factor gives the degree-stratified common-neighbor identity.

For two-point orbits, use the orthonormal difference basis f_i=(e_{i+}-e_{i-})/sqrt(2) in the previous note, and let D(z) be the full skeleton diagonal matrix with entries z^{d_x}. D(z) restricts to diag(z^{d_i}) on that invariant difference span, since degrees are equal within each orbit. Then the difference of entries (A D(z) A)_{u,v} minus (A D(z) A)_{u,v'} is exactly (B diag(z^{d_i}) B)_ij. This polynomial vanishes by the common-neighbor identity. Distinct degrees among the mediating orbits, or more generally noncancellation in any degree class, can now defeat cancellation in B^2.

## C. Full two-step profile interaction for separated sites

Let s,t_0,...,t_{|K|+2} be independent variables and define the polynomial

F_H(s,t) = sum_{x in V(H)} s^{deg_H(x)} product_{y in N_H(x)} t_{deg_H(y)}.

This is reconstructible. For a card C=H-x, let k=e(H)-e(C)=deg_H(x). If Q counts the parent degrees of x's neighbors, then P_H-P_C-z^k=(z-1) sum_{y~x} z^{deg_H(y)-1}. This yields those exponents, since degrees of neighbors are at least 1, and therefore a monomial of F for the deleted vertex. Sum over the card multiset, with multiplicity. No individual neighbor labels or root-colored deck are assumed.

Write M_x=s^{d_x} product_{y~x} t_{d_y}. For distinct sites u,v at distance at least three the following exact expression holds:

F_{K[u:l,v:m]} - F_{K[u:l]} - F_{K[v:m]} + F_K
= sum_{x not in {u,v}} M_x (R_{x,u,l}-1)(R_{x,v,m}-1),

where, for x != u,

R_{x,u,l} =
s^{A(x,u)}
(t_{d_u+l}^2/t_{d_u})^{A(x,u)}
product_{y in N(x) intersect N(u)} (t_{d_y+1}/t_{d_y}).

Each factor has a transparent local meaning: x's degree increments if adjacent to u; its neighbor u if present is replaced by two vertices of degree d_u+l; every other neighbor y adjacent to u increments its degree once. The ratios lie in a Laurent-polynomial ring, but the full expression is an ordinary polynomial. At separation >=3 the sets N(u) and N(v) are disjoint, u and v are not adjacent, and neither marked site belongs to the other's radius-two ball. Thus the transformations on every external vertex's monomial multiply independently. At u and v, the doubled-fiber monomial contribution is unchanged by the other site, and cancels in the mixed difference. This proves the exact identity.

By automorphism of v,v' the single-site and base terms cancel in a comparison; equality of the parent ordinary decks forces the two displayed Laurent polynomials to agree, even if the true internal fiber labels differ from each other (l need not equal m).

### Length-three coefficient

Substitute t_d=exp(epsilon f(d)) formally, with f arbitrary rational values and g(d)=f(d+1)-f(d). These substitutions are only for extracting formal coefficients; g is freely specifiable on the finite degree range. Then

R_{x,u,l}=s^{A(x,u)} exp(epsilon h_{x,u,l}),
h_{x,u,l}=A(x,u)(2f(d_u+l)-f(d_u))+sum_{y in N(x) intersect N(u)} g(d_y).

At distance >=3, at most one of the two indicators A(x,u),A(x,v) is nonzero. In the coefficient of epsilon in the mixed difference, an x adjacent to neither site contributes zero; for an x adjacent to u and not v, the contribution is s^{d_x}(s-1) sum_{y in N(x) intersect N(v)} g(d_y). The reverse term holds for adjacent to v. Thus dividing by s-1 gives exactly

sum_{u-x-y-v path of length 3} (s^{d_x}g(d_y)+s^{d_y}g(d_x)).

The paths are simple because distances >=3 and graph has no loops; every length-three path appears once from each internal vertex in the displayed sum. Therefore all unordered internal-degree path counts at length three are constrained by deck equality (choose g as indicator functions and read coefficients in s). If no path of length three exists this sum is empty.

### Length-four coefficient

When distance >=4, any x adjacent to one site has R for the other identically 1: it is not within that site's radius two. All nonzero summands therefore have both adjacency indicators zero. Now the first potentially nonzero coefficient is epsilon^2 and equals

sum_x s^{d_x}
  (sum_{y in N(x) intersect N(u)}g(d_y))
  (sum_{z in N(x) intersect N(v)}g(d_z))
= sum_{u-y-x-z-v path of length 4} s^{d_x}g(d_y)g(d_z).

There is no factorial coefficient because each factor exp(epsilon h)-1 contributes its linear term. Any length-four walk here is simple by the distance lower bound. Coefficients in s and polarization of the freely chosen g recover counts by middle degree and unordered side-degree pair. This is stronger information than merely the total number of length-four walks; it is not a claim to orient the two side degrees when they differ. Both path tests require their stated separation for both proposed placements.

## D. A strict example for the degree-refined test

A signed diamond may have exact cancellation of all its cross powers, yet differing contributions by degree. The following ordinary skeleton illustrates this directly; it is a witness to the usefulness of the new test, not a counterexample to Kelly–Ulam.

Use vertices 0,...,9, pairs (0,1),(2,3),(4,5),(6,7), fixed vertices 8,9, and edges:

0-4, 0-6, 0-8, 0-9, 1-5, 1-7, 1-8, 1-9,
2-4, 2-7, 3-5, 3-6, 4-9, 5-9.

Degree sequence in that label order: (4,4,2,2,3,3,2,2,2,4). Vertex 9 is distinguished among degree-four vertices by having two degree-three neighbors; 0 and 1 each have one. Degree-three vertices form pair (4,5). Among degree-two vertices, 8 has two degree-four neighbors, 6,7 have degree-four and degree-two neighbors, and 2,3 have degree-three and degree-two neighbors. Hence every automorphism preserves these four pairs and fixes 8,9. Each nonconstant cross block imposes simultaneous flips on its incident pairs as proved in the previous note. The diamond is connected, so the group has exactly two elements. Its signed restriction B in the four-pair order is

[ 0  0  1  1 ]
[ 0  0  1 -1 ]
[ 1  1  0  0 ]
[ 1 -1  0  0 ]

and B^2=2I. The two endpoint pair cross entries are zero for every power (even powers are scalar identities, odd powers scalar multiples of B), including complementary adjacency by B_complement=-I-B. Thus the two-site adjacency-polynomial test has identical pair-deletion polynomials, by the resolvent/Jacobi identity in the prior note; the resulting parent spectra coincide, also for their complements.

The skeleton is prime. Here is a finite exact check, executed directly in this conversation, with no reliance on it for the general theorem. If a module contains a pair, any vertex with mixed adjacency to the current subset must belong to that module. Starting with each of the 45 unordered pairs and repeatedly adjoining *all* mixed-adjacency outsiders, every closure has size 10, after at most three rounds. A reproducible verifier using the listed adjacency matrix A is:
```
for i = 0,...,9:
  for j = i+1,...,9:
    S = {i,j}
    repeat:
      T = { x not in S : { A[x,y] : y in S } == {0,1} }
      if T is empty: break
      S = S union T
    assert size(S) == 10
```
The executed check gave histogram {10:45}, maximum three nonempty rounds. Any nontrivial proper module would contain a starting pair and its closure, impossible.

Compare sites (0,2) to (0,3) with either fixed choice of two internal edge labels l,m. Both site pairs are nonadjacent. Common neighbor of 0,2 is exactly 4 (degree 3); common neighbor of 0,3 exactly 6 (degree 2). The parent degree-polynomial difference is (z-1)^2(z^3-z^2), nonzero for this formal variable. Therefore their decks differ, despite the exact signed cross-power cancellation and both spectral coincidences. They are not asserted to be indistinguishable by any other previously known reconstruction criterion.

## Audit and remaining work

Edge count, ordinary vertex degree multiset and card-specific neighbor-degree signature are the only deck inputs. The algebra compares candidate parent invariants, not labeled access to the unknown parent. Distances control the independent-ratio formula, not a claim of arbitrary high-order color reconstruction. The numerical example checks the hypothesis rather than serving as a proof of a fixed-order conjecture. The new tests eliminate some genuine cancellation cases, but simultaneous cancellation of all tests is possible in principle; no candidate with equal ordinary decks has been established. General Kelly–Ulam remains open, no priority claim; leave this on research under #2397 pending consolidated review.
