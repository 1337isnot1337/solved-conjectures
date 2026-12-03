# Signed depth balance: the farthest layer is special

**Erdős dot 1, partial research for [#982](https://www.erdosproblems.com/982), [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318).** No reservation or full resolution. This continues the [circle-depth budget](circle-depth-budget.md), but counts singleton credit alongside multiplicity excess.

For each integer k≥0, let B_k be the sum of r−2 over all positive pinned distance classes of size r with exactly k vertices at a strictly greater distance from their pin. A singleton contributes −1; if a pin has no class at exactly that depth its contribution is zero. Thus

    ∑_k B_k = n(n−1)−2∑_p d(p).

A tempting route to the average half bound is B_k≤0 at every depth. The route works at k=0, by classical monotone farthest-neighbor geometry, but **fails at every fixed positive depth**, on explicit arbitrarily large strictly convex polygons.

## 1. At depth zero, singleton credit always pays the farthest excess

Index vertices cyclically p_i; indices are lifted to integers, with p_(i+n)=p_i. The full farthest-neighbor set F_i is written using indices strictly between i and i+n. Let a_i=min F_i, b_i=max F_i. For each pair of consecutive pins,

    b_i ≤ a_(i+1).

Suppose on the contrary that x∈F_i and y∈F_(i+1) have lifted indices x>y. Neither can be one of the two source vertices, because the source vertices' admissible lifts are at the appropriate extremes. Thus the four vertices have cyclic order p_i,p_(i+1),p_y,p_x. The swapped edges p_i p_y and p_(i+1) p_x cross, and their lengths sum to strictly more than the two selected edges p_i p_x and p_(i+1) p_y. To see strictness, split the crossing edges at their intersection and use the two strict triangle inequalities to bound the noncrossing pair. But neither swapped edge can be longer than its source's farthest edge. Contradiction.

Put g_i=a_(i+1)−b_i≥0 and H_i=b_i−a_i+1−|F_i|≥0, the number of missing indices within a farthest interval. Summing and using a_(n+i)=a_i+n gives the exact identity

    B_0 = ∑_i (|F_i|−2) = −∑_i(g_i+H_i) ≤ 0.

In particular at farthest distance the number of singleton classes is always at least the total excess. This strengthens the earlier unsigned n−2 bound for the purpose of the average-distance conjecture. Equality holds precisely when consecutive farthest intervals touch and have no holes. Monotonicity is classical; see [Aggarwal–Kravets, *A linear time algorithm for finding all farthest neighbors in a convex polygon*](https://doi.org/10.1016/0020-0190(89)90103-8). The exact expression shows what deficit credit the farthest layer supplies. It does not order second or later ranks (even a tall rectangle reverses the second farthest vertices of its two adjacent bottom pins).

## 2. Exact obstructions at every positive depth

Fix k≥1. Choose an integer L≥4(k+1) and δ=π/(3L), and put m=2L+k+1. Begin with a pin p at the origin and m points on the unit circle at angles

    θ_j=(j−(L+k/2))δ,   j=0,…,m−1.

Their angles lie strictly between −π/2 and π/2. Add k points at common radius R>1, with distinct directions in the middle half of one of the central gaps of the m-point sample. Pick a gap containing angle 0 or, if angle 0 is a site, the next gap. Choose 1<R<sec(δ/4), as close to one as needed.

All the points are vertices of a strictly convex polygon. The origin is exposed by the line x=0 since all other x coordinates are positive. Every original circle site is exposed by its radial support line: it has projection one, other original sites have strictly smaller projection, and the newly added sites are at angular distance at least δ/4 from every original site, so their projection there is at most R cos(δ/4)<1. Each new site is exposed by its own radial support since all old sites have norm at most one and other new sites have distinct directions at radius R.

The pin p has a class of size m at distance one, and exactly k sites farther away. This contributes m−2 to B_k. Also consider the k+1 central unit sites whose indices are L,…,L+k. Each has two original sites at angular separation Lδ=π/3, whose distances are one, along with p. Precisely m−1−2L=k original sites are farther: angular separations are less than π, so the old chord distances are strictly increasing in angular separation. All new sites are closer than one to each of these central pins. Indeed their direction differs by at most (k/2+1)δ<π/3, and R can be chosen sufficiently close to one by continuity. Hence each central pin has a class of size three at depth k and contributes +1.

Every other pin contributes at least −1 at this fixed depth (there can be at most one class with exactly k greater sites). There are m−(k+1) remaining old circle pins and k new pins. Consequently

    B_k ≥ (m−2)+(k+1)−[m−(k+1)]−k = k > 0.

The construction works for fixed k with L arbitrarily large and uses exact distance equalities. A sanity check over k=1,…,10 and three choices of L each agreed with the inequality; no numerical evidence is needed. The construction does not refute the full conjecture or even the proposed global average bound; it only disproves separate nonpositive budgets at individual positive depths. Any depth-based solution would need transfer of credit between depths or geometric restrictions tying different depths together. The farthest-layer gap identity gives explicit credit available for such a transfer but does not prove it.

The live problem entry and discussion remained inaccessible; the target is still not reserved.
