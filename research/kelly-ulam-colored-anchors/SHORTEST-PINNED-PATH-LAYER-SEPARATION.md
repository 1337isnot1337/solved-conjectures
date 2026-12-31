# Layer separation of shortest signed obstructions without signature balance

31 December 2026. Partial research for Kelly–Ulam [#1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The preceding [balanced signed-block result](BALANCED-SIGNED-BLOCK-PINNED-RECONSTRUCTION.md) excluded cancellation of aggregate bad paths by assuming the original F signature balanced. Here **no signature-balance or forest hypothesis is needed for the entire shortest-pinned-walk branch**. The key is that shortest sign-constrained paths shorter than the negative-cycle length have disjoint layers of vertices. The same lemma substantially reduces the cost of isolating individual shortest changed cycles. These are arbitrary-order structural partial results, not a resolution of general Kelly–Ulam. Credit to [Rutz's earlier Section 2 weighted-count lemma, pinned primary TeX](https://github.com/leandrerutz/math-preprints/blob/6db60eec11f34fa04acf1daf32763380b2d27808/kelly-ulam/paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.tex).

## 1. A signed shortest-path layer lemma

Let H have a sign ratio rho on its edges. Let L be the minimum length of a negative-ratio simple cycle, or infinity if none. Fix two distinct vertices i,j and a prescribed ratio sigma in {+1,−1}. Suppose h<L and h is the shortest length of any nonzero walk from i to j of ratio sigma. Unchanged nonzero diagonal steps may be admitted with ratio +1; they cannot occur in a shortest walk.

Every such shortest walk of length h is simple, since any closed segment has length <=h<L and therefore positive ratio (decompose closed walks into simple cycles, backtracks and unchanged diagonal steps). Removing a repeated-vertex segment would preserve the ratio and shorten the walk.

For two shortest paths of this length suppose an internal vertex v occurs at positions a and b. If their prefix ratios from i to v were opposite, concatenating the two prefixes (one reversed) would give a negative-ratio closed walk of length a+b. Since the full prescribed ratios are equal, the suffix ratios would be opposite as well, yielding a negative closed walk of length 2h−a−b. The smaller of these lengths is <=h<L, impossible. Thus the prefix ratios coincide. If a != b, concatenate the shorter prefix with the suffix of the path having the longer prefix. Its net ratio is sigma and its length is h−|a−b|<h, contradicting shortestness even if it repeats a vertex.

Consequently every internal vertex of the family belongs to a **unique layer** V_j0 of positions 1,...,h−1, and these layers are disjoint. This proves a sharper polynomial separation statement: to isolate one path with internal nodes v*_1,...,v*_(h−1), use

    P(y_1,...,y_(h−1))
      = product_(j0=1)^(h−1) product_(v in V_j0 except v*_j0)
                                  (y_j0−x_v).

The distinct response nodes x make the target evaluation nonzero, and another path differing at any position evaluates to zero. If u is the number of distinct internal vertices in all these paths, the total degree is exactly u−(h−1), not the product of the number of positions and all outside nodes. If h=1 the product is empty and degree zero.

## 2. General non-equitable first-obstruction framework

Let A,B be ordinary deck mates with common full response x and all response classes having size one or two. Assume their discrepancy annihilates the class-constant space S. The [rank-two transposition reduction](RANK-TWO-PAIR-TRANSPOSE-AND-PINNED-PATHS.md) guarantees this can be arranged for an actually aligned rank-two discrepancy with these class sizes, without assuming equitability. In the orthonormal class and paired-difference bases write

    A=[[C,M],[M^T,F]], B=[[C,M],[M^T,F']].

There are m paired and s singleton classes, n=2m+s, r=m+s. Signed blocks have the same diagonal, common off-diagonal support H and same absolute entries; rho=F'/F on H is a sign ratio. No balance assumption on either F or rho.

Pins are the k nonzero mixed columns M_i. Let ell_i be the least positive nonzero moment U_i(a)=f_a^T M_i where f_a(C0)=sqrt(|C0|)x_C0^a. We use the support bound ell_i<=r_i−1, r_i=|supp(M_i)|, from U_i(0)=0 and Vandermonde on distinct class nodes. Let h be the least length of a negative-ratio nonzero F walk from pin to pin, allowing equal endpoints and repetitions; infinity if none. Let L be as in §1. If both infinite, the exact pinned sign-gauge criterion gives ordinary graph isomorphism.

### 2.1 Universal shortest pinned branch, h+2<=L

Here h<L and h finite. Every shortest bad pinned walk is simple with distinct endpoints by §1, and no internal pin (splitting at one would give a shorter bad pinned walk). Fix one oriented such path from pins i to j. For these fixed endpoints all length-h bad paths have prescribed ratio −1, and h is shortest among all walks of that ratio. By §1 their internal layers are disjoint. Use the ordered layer selector P above, of degree e=u−h+1. Every internal node is unpinned, so

    h+e=u+1<=m−k+1.                                         (1)

Compare ordinary weighted homomorphisms on a path of h+2 edges. Exterior S endpoint powers are a,c, first and last D interior marks are t,u0, the other h−1 interior positions have unit weight multiplied by a monomial of P. The cost is a+c+t+u0+h−1+e<n, so the weighted-count lemma gives the signed difference zero for

    t+u0<=n−a−c−h−e.

As before, expand in the (S,D) block basis. Every changed excursion must use at least h F steps; at total h+2 edges it consumes the whole pattern. Thus only shortest bad pin-to-pin paths contribute, with the ordered mark polynomial evaluated on their ordered internal nodes. This comparison yields

    (x^t)^T T x^u0=0,

where T_ij for oriented endpoints is the sum of path-product differences times interior response products and P, multiplied by U_i(a)U_j(c). We do **not** symmetrize P or assume T symmetric. Select a=ell_i,c=ell_j for the originally chosen path. The layer selector eliminates every other shortest bad path between these ordered endpoints, and the selected entry is nonzero (both endpoint moments and the signed path difference nonzero). Thus T is a genuinely nonzero, possibly nonsymmetric matrix, with zero diagonal supported on pairs of pins. Let J be the undirected union of the support of T and its transpose, retaining q nonisolated vertices; its degeneracy is d. Then q<=k,d<=k−1.

The inverse-Vandermonde representation on q distinct paired nodes gives T_ij=w(i)w(j)R(x_i,x_j) with

    deg R <= 2q−n+a+c+h+e−1.

If

    q+d+a+c+h+e<=n,                                         (2)

then deg R<=q−d−1<q. The diagonal zeros imply R(z,z)=0 identically. We may factor (z−w) **once** without symmetry, leaving Z of degree <=q−d−2. Peel J by a degeneracy ordering as in [the ordered cycle support proof](EQUITABLE-PAIR-CYCLE-SUPPORT-PEELING.md): after j0 removed vertices the remaining polynomial loses two degrees per removed row-column node factor. A next vertex has >=q−j0−1−d remaining nonneighbor roots, more than the degree q−d−2−2j0. Because support J is undirected by definition, both row and column vanish at those roots even though T is nonsymmetric. Thus both new coordinate factors divide; iteration gives T=0. This contradicts the selected nonzero entry.

By (1), the left side of (2) is <=m+k+a+c. Therefore the whole pinned-first branch is excluded whenever

    ell_i+ell_j+k <= m+s                                    (3)

for every two distinct pins in the same component. A sharper sufficient condition uses q,d and the actual layer-union size u in (2). This bound is just one more unit than the earlier balanced-signature condition, now with **arbitrary unbalanced signatures, arbitrary support, and no uniqueness or nonvanishing assumption on unmarked aggregate path sums**.

In particular pairwise disjoint supports of all nonzero mixed columns suffice: for k>=2, each other pin consumes >=2 class coordinates (nonzero and zero zeroth moment), so ell_i+ell_j<=r−2k+2. Adding k gives <=r for k>=2. With fewer than two pins, this branch cannot occur because h<L forces distinct endpoint pins.

### 2.2 Cycle-first branch, L<h+2, no equitability assumption

Now L is finite, and consider ordinary weighted homomorphisms of an L-cycle. In the same block expansion any changed term visiting S would contain a changed excursion of total length at least h+2>L, impossible. Pure S terms unchanged. Pure D terms differ only on simple negative-ratio L-cycles by minimality of L. Such cycles are chordless in H, since any chord splits the ratio into two shorter cycle ratios whose product equals the original.

Thus **the entire preceding edge-local cycle moment and support-peeling apparatus remains valid for the non-equitable block A** in this cycle-first branch. It did not require F edge magnitudes all one: unchanged magnitudes ensure that a changed simple cycle has a nonzero constant difference of path-sign products, and all shorter closed-walk products still agree. In particular for J union of changed L-cycles, q=|V(J)|, d=degeneracy(J), b=n−2q, the conclusions of the earlier file are valid:
- reversal-invariant polynomials on the L−2 internal cycle positions of degree <=b+max(0,q−d−L+2) give every edge-local moment zero;
- ordered polynomials of degree <=b+max(−1,q−d−L+1) do also.

This uses the same ordinary exponent budget: q distinct *paired* nodes, not the total r response classes. Mixed block M need not vanish; it drops out at the first cycle length by the length comparison, not by a supposed equitable quotient.

## 3. Cheaper cycle isolation by layers

Fix the oriented edge i,j of a changed L-cycle K in the cycle-first branch. All changed L-cycles through that edge correspond to paths from j to i of length L−1 of prescribed ratio −rho_ij after removing the edge. Such a path is shortest among walks with that ratio: a shorter one, followed by edge ij, would be a negative closed walk of length <L, impossible. Its length L−1<L permits the layer lemma, with h in §1 replaced by L−1.

Let u be the count of distinct internal vertices of these paths (excluding i,j) over the whole family of changed L-cycles through the edge. Then the disjoint-layer selector isolates K at polynomial degree

    e=u−(L−2) <= q−L.                                      (4)

This is potentially much cheaper than the earlier product bound (L−2)(q−L) or the bound using local maximum degree. The ordered cycle moment theorem now rules out the discrepancy if

    u−L+2 <= b+max(−1,q−d−L+1).                           (5)

In particular the whole cycle-first branch is excluded whenever b>=d−1, since then q−L<=b+q−d−L+1. Any remaining cycle-first counterexample must be supported broadly enough that n−2q<d−1, and must violate (5) at **every** edge of every changed shortest cycle.

If the paired class response functions on one layer are linearly independent over Q (for example at full quotient walk rank in the equitable special case), leave that layer unselected and choose the other layers as above. The sum for the selected edge then factors a common nonzero response product/polynomial times a constant-coefficient linear combination of distinct last free layer responses. Because all other positions fixed, at most one path for each remaining node; its nonzero cycle-product difference is constant. Independence forces each to vanish. Thus the required degree falls further by |V_j0|−1 for any independent layer. This does not assume a class-constant invariant quotient in the general mixed case: independence if available is only used on those remaining response functions.

## 4. Resulting ordinary reconstruction criteria

Together §§2–3 prove a genuine non-equitable extension of earlier reconstruction classes. Suppose mixed pin columns have pairwise disjoint supports (or condition (3)). The pinned-first branch is impossible. In the only remaining cycle-first branch all the previous edge-local cycle sufficient conditions apply. In particular:
- if every nonempty family of same-length chordless cycles of H contains an edge private to one member, the unit edge moment at that edge is nonzero, contradiction;
- if H is chordal with degeneracy <=floor((m+s+2)/2), then L=3. The support-peeling triangle proof gives necessary 2 degeneracy(J)>n−q+2, because its first edge moment has a zeroth Laurent moment, and enough subsequent moments at a vertex of minimal degree isolate all third nodes. Since q<=m and degeneracy(J)<=degeneracy(H), the stated bound makes that inequality impossible. The proof works with constant signed product differences even when their magnitudes differ;
- more generally any candidate whose shortest changed cycle support satisfies b>=d−1, or the finer layer bound (5) on any changed edge, is excluded.

These conditions can be checked on H of the original graph, common off-diagonal support after class-balanced reduction, rather than on an assumed signed deck. The first two give unconditional isomorphism in the stipulated structural setting, with arbitrary signed F, no equitability or walk-corank/discrepancy-rank bound. The third is a necessary support obstruction on hypothetical mates. If both obstruction lengths infinite, vertex signs propagated on spanning trees realize all rho and can fix every pin; in the original coordinates this is exactly a product of pair transpositions, not merely a signed spectral equivalence.

## 5. Audit and prior art

The key layer argument uses both prefix and suffix closed walks: if signs differ, at least one length <=h, so even when 2h>=L the contradiction is valid. Equal prefix signs and different positions give a shorter walk of the required ratio, and shortestness was explicitly taken over walks. A selector depends only on the distinct full class responses and is allowed to have rational-function coefficients common to the compared graphs. In the pinned branch ordered selector moments are not silently symmetrized: only one diagonal factor is used and support includes the transpose to make row/column peeling legitimate. The extra unit in (3) comes from that exact degree loss. At h=1 no interior positions and e=0. In the cycle branch L>=3, the removed-edge path has prescribed sign and is shortest by the negative-closed-walk decomposition. The shorter-cycle obstruction is not assumed absent when h is chosen; the explicit L/h comparison is the reason all mixed terms vanish in the cycle branch.

Classical sign-gauge and signed-walk background cited in previous files. Fresh primary related source [Hameed, Shijin, Soorya, Germina and Zaslavsky, Signed distance in signed graphs](https://arxiv.org/abs/2005.06202v2), LAA 608 (2021) 236–247, DOI10.1016/j.laa.2020.08.024, addresses signed distance matrices and balance; the present costed ordinary-deck selector is a different object. Targeted shortest signed path/cycle searches and prior general Kelly–Ulam review in #156 did not verify an identical pinned-moment layer criterion. Rutz's exact primary Section 2 lemma and the previously documented all-distinct theorem overlap remain explicitly credited. No historical priority certification. No general resolution, independent review or formal verification. Remaining dense cycle-first support and mixed pins outside the moment budget, and response classes of larger size, are open. Retain on research pending the repository's independent review gate.