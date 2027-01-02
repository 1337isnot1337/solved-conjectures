# Kelly–Ulam: active-star reconstruction across arbitrarily many degree bands

2 January 2027. Ordinary-deck structural sufficient condition, directly self-audited; no general solution, independent review, formal verification or priority claim. Extends the two-sided orbit-marginal method to simultaneous vertex-star erasures, and sharpens the support bound by extracting the incident bits already forced by orbit totals.

## 1. Recover a common multiband skeleton from the ordinary deck

Let G have n≥3 vertices. Partition its realized parent degree values into at least two nonempty named groups such that any values in different groups differ by at least two. The groups need not be intervals; their specification may be chosen using only the deck-visible full degree multiset. Let V_i be the vertex sets of these bands. Write F_i=G[V_i]. Assume the distinct degrees *internal to each F_i* also differ by at least two (thus an arbitrary regular internal graph is allowed). No restrictions on the unknown cross-band edges.

The ordinary deck determines the parent degree multiset and edge count by the usual incidence identity; the degree of the omitted vertex in any card is parent edge count minus card edge count. Each surviving vertex of original degree d has card degree d or d−1, and these possible values of different bands are disjoint by the separation hypothesis. Consequently the ordinary cards retain all band labels. In a card deleting from a different band, F_i appears intact. Such a card exists for every i. The same F_i and band sizes are thus forced for any ordinary-deck mate, not just one assumed to have the structure in advance.

Let S be the disjoint union of these internally known graphs on fixed named disjoint sets V_i, forgetting the cross-band edges. Each card restores its entire bare skeleton with a marked omitted vertex. Indeed, in its deficient band, the internal degree of each survivor identifies exactly one original internal degree: distinct allowed internal degrees differ by at least two, so their possible one-deletion degrees do not overlap. The omitted internal neighbor set consists exactly of survivors whose original internal degree exceeds their present internal degree by one. Add one vertex with that precise neighborhood. Other bands are already intact. This also works for singleton bands, with the empty neighborhood. The complete restored skeleton (with omitted vertex marked) is now a copy of S; aligning it to the fixed model is unique up to its band-preserving automorphism group

```math
\Gamma=\prod_i \operatorname{Aut}(F_i).
```

The only unknowns are the binary coordinates on E, all unordered potential cross-band pairs. Write x∈{0,1}^E for their array, and μ_x for the normalized uniform measure on Γx, equivalently average over all elements of Γ. An ordinary isomorphism must preserve the named degree groups, so the orbit Γx determines G up to ordinary isomorphism.

The same proof applies to an arbitrary deck-certified stable partition if its bands are internally recoverable in the stronger sense used here: every erased internal vertex can be restored on the fixed survivor set using the full bare band and its card, without assuming labels.

## 2. Lift all ordinary vertex cards to simultaneous labeled marginal laws

For any vertex v of S put M_v={e∈E: v∈e}. The restored skeletal alignment of a card omitting w gives a partial binary array on E outside M_w, up to Γ acting simultaneously on w and the coordinates. We claim the ordinary deck determines the marginal of μ_x on E outside M_v for **every fixed named vertex v** of S.

For each card occurrence use any one alignment of its completed marked skeleton to S. Sum the indicator for a desired partial pattern outside M_v over group elements sending the aligned omitted vertex to v. Sum this over all card occurrences and divide by |Γ|. A different initial alignment permutes the group elements summed in that term. In the actual parent coordinates the sum is exactly over pairs (w,g) with g(w)=v. For each g there is just one such w, and the pattern read is the projection of gx. This proves the formula without guessing a labeling across cards and handles repetitions in the ordinary deck.

Partition E into the coordinate orbits O of Γ. For each O let T_O be the number of present cross edges in O. It is determined from the same cards: in every partial aligned array count its visible edges in O. The count is independent of alignment, and summing over all n deletions counts each original edge n−2 times. Divide by n−2. These totals are constant on all supports of any same-deck orbit measures.

## 3. Eliminate forced bits from every omitted star

For fixed v and O, the deck supplies the marginal distribution of the entire partial array outside M_v. In any such realized pattern y, the missing O-bit count is

```math
b_{v,O}(y)=T_O-\sum_{e\in O\setminus M_v}y_e.
```

If this equals zero or |O∩M_v| then *every* missing bit in this block is forced. In particular a block of size one is always forced. Call (v,O) active if some pattern in the deck-derived law has b strictly between these two extremes. Define

```math
D_v=\bigcup_{O:\ (v,O)\ \mathrm{active}} (O\cap M_v).
```

These sets are determined by the ordinary deck using just the orbit totals and realized pattern support. In each card law we can fill all inactive blocks uniquely, since their missing counts are extreme for every realized pattern. Therefore the deck determines the projection of μ_x on E outside D_v, not merely outside M_v. No assertion of independence within different active blocks is needed. If even one D_v is empty, the orbit law itself is recovered and the graph is reconstructible.

When no D_v is empty, form the graph L on all n skeletal vertices with an edge uv exactly when the coordinate {u,v} lies in both D_u and D_v. It contains only allowed cross edges. Write ν(L) for maximum matching size. A coordinate that is active at one endpoint only counts as a possible one-vertex cover, not an L edge.

**Theorem.** The graph is reconstructible from its ordinary deck if either some D_v is empty, or

```math
|\Gamma|< 2^{n-\nu(L)-1}.
```

More precisely any two disjoint feasible orbit measures with identical deck must have combined orbit size at least 2^(n−ν(L)). Thus an independent certified upper bound on the sizes of the feasible orbits may replace 2|Γ|.

## 4. Proof of the support bound, including exact abstract threshold

For a family of nonempty coordinate sets D_v let τ be the minimum cardinality of a subset of E meeting every D_v. If two different Γ-orbits have equal marginal laws just established, let f be the signed difference of their probability measures on the binary cube. Its supports are disjoint, so it is nonzero, and all its D_v-erased marginals vanish.

Here is the elementary general support lemma. If f has N positive-or-negative support points, there is a coordinate pattern using at most floor(log₂ N) coordinates whose restriction to the support is a single point. Start with the whole support. While more than one point remains, choose a coordinate taking two values on it and keep the smaller nonempty fiber. Its size is at most half; previously fixed coordinates cannot be used again. The successive integer sizes imply termination by floor(log₂ N) steps, including N=1. The sum of f over this partial pattern is its one nonzero coefficient. Thus the selected coordinate set must meet every D_v: if it missed a D_v, summing that identically zero erased marginal over the selected pattern would give the contradictory zero. Hence N≥2^τ.

This abstract inequality is exact for arbitrary erasure families without the orbit and fixed-total conditions. Take a smallest hitting set T, fix all other coordinates, and place alternating signs on the full binary cube of the T coordinates. For each erased set D_v a toggled T coordinate lies in D_v, so the erased marginal cancels. There are exactly 2^τ support points. This is only a sharpness test for arbitrary signed arrays; it does not construct graph-deck mates with the required orbit totals.

Here τ=n−ν(L). Each coordinate belongs to at most two D_v, since a missing bit can occur only at an endpoint. For any hitting family, assign each vertex to one chosen coordinate hitting it. Coordinates assigned two vertices are a matching of mutually active edges, so their count is at most ν(L). The number of chosen coordinates is at least n−ν(L). Conversely choose a maximum matching in L and cover every unmatched vertex by any available coordinate in D_v. The number used is at most ν(L)+(n−2ν(L))=n−ν(L). This proves equality, irrespective of whether active sets at two endpoints are symmetric.

The support of f has size |Γx|+|Γx'|≤2|Γ|. Combining with the lower bound proves the theorem. In particular without the deactivation step the full star-erasure family gives τ=max(ceil(n/2), max_i |V_i|), since maximum matching in the complete multipartite graph has size min(floor(n/2),n−max_i|V_i|). The active graph can have strictly smaller matching size and hence a strictly stronger exponential threshold.

## 5. An explicit unbounded illustration of the stronger active bound

Take four bands of m vertices each, m≥64. Within band i, use the cyclic graph joining distances 1 through 3i−2 (internal degrees 2,8,14,20 respectively); rotations make each band transitive. In each choose a four-element subset S_i. For i cyclic modulo four connect every vertex of S_i to every vertex of band i+1, with no other edge between those two bands. Add exactly one edge between bands 1 and 3 and no edge between 2 and 4.

The potential degree values for band i are d_i+4 plus 0 or m, and for bands 1 and 3 possibly another 1. These are disjoint between bands with a gap at least two (base offsets 6,12,18,24, each possible increment ≤1, and m≥64). Hence the four degree groups are legitimate even if their realized values are not consecutive intervals. E has one Γ orbit per pair of bands by transitivity and independent actions.

For the interface i to i+1, the source vertices have either zero or m cross neighbors in the next band, so that interface is inactive at the source. Every target has exactly four neighbors in the source, so active at the target. Each band has an active incoming interface. The single added edge on 1–3 makes this pair active at both endpoints in the group-averaged law: the rotations can take the unique incident point to any named vertex, and one is a strictly intermediate count. The 2–4 interface is inactive at both. Thus L is one complete bipartite graph on bands 1 and 3 and isolated vertices on bands 2 and 4. Its matching number is m. The improved hitting exponent is 3m, compared with the raw exponent 2m. This example shows a strict gain in the combinatorial bound; it is not claimed to be outside every other reconstruction theorem.

The automorphism group of each internal band is dihedral for these m: for cyclic distance d between adjacent points (1≤d≤3i−2), their number of common neighbors is 2(3i−2)−d−1, since no wraparound occurs in this intersection when m>3(3i−2). Maximal common-neighbor count among its edges selects precisely the distance-one cycle edges. Every automorphism preserves that cycle, and all its rotations/reflections preserve the distance-power graph. Thus |Γ|=(2m)^4. The theorem is satisfied for all indicated m. The matching and degree claims in the example can also be checked without computing its automorphism group because transitivity and the orbit structure suffice for those claims.

## 6. Attribution and limitations

The underlying orbit-average and support methods are related to [Thatte's G-reconstruction](https://arxiv.org/abs/math/0608071) (which primarily studies edge-decks and end-vertex deletions), and to classical group-action reconstruction. The regular degree-deficit lift is a classical reconstruction argument. Within this campaign [two-sided skeleton margins](TWO-SIDED-SKELETON-MARGINS.md), [orbit-resolved interface weights](ORBIT-RESOLVED-INTERFACE-WEIGHTS.md), [row parity boundary](ROW-PARITY-BOUNDARY.md) and [noisy aligned projection distance](NOISY-ALIGNED-ROW-PROJECTION-DISTANCE.md) already use orbit margins and small separating patterns for row or column erasures. Their mechanisms are reused and credited. The contribution here is the ordinary-deck multiband simultaneous star extraction, the orbit-total deactivation step, and the resulting exact mutual-active matching formula for its exponential sufficient condition. Focused searches on degree-separated reconstruction, group-action reconstruction and support trades did not establish this precise theorem in a prior source; this is a bounded search, not a priority claim. The procedure recognizes its premises against arbitrary ordinary-deck mates; it does not claim all graphs admit such a stable partition, or that the automorphism group bound is necessary. The unrestricted Kelly–Ulam conjecture remains open.
