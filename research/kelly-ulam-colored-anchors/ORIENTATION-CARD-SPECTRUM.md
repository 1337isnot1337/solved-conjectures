# Kelly–Ulam: linear information of orientation cards and low-order motif blindness

**2026-12-15.** Restricted result about the [paired-component completion family](PAIR-ORIENTATION-CODES.md). Written proof and self-audit only. No resolution, independent review, formal verification, or priority claim.

## 1. Correction: two selector cards suffice for one graph

In the sign construction of the preceding note, write the syndrome of an orientation x as s=Mx in F_2^r. The v_l-deletion card is determined exactly by **all syndrome coordinates other than l**. Therefore one such card leaves a one-dimensional ambiguity, and any two distinct cards identify one syndrome when r>=2. For r=1 the single selector card is blind. The earlier claim that all r selector cards were needed to identify one graph was incorrect. It is now corrected in that note. The distinction below is that all r supply independent **linear information about mixtures**, not that all r are needed for an individual orientation.

## 2. Exact rank and a signed trade for the retained subdeck

With M of full row rank, choose one completion per syndrome; these are pairwise nonisomorphic in the ordinary realization. Regard a function w(s) as weights on this family. The aggregate single-card type counts for selector l are the pushforward of w under s -> s with coordinate l erased: equality of individual card types is exactly equality of that projection. For a set S of selected indices, the common signed kernel is therefore exactly

    w(s) = (-1)^(sum of s_l over l in S) g(s outside S),

where g is any weight function on the unselected coordinates.

Indeed, each erasure constraint says that the two weights differing only at l sum to zero. Applying those sign relations to all l in S gives the displayed form, and the form clearly implies those relations. For nonempty S this gives dimension 2^(r-|S|) and rank 2^r - 2^(r-|S|). The common erased a-card and the U-deletion strata are constant by syndrome. They add no linear rank when any selector is already present, since zero pushforward implies total weight zero.

When all r selectors are retained, this gives a one-dimensional kernel: the 2^(r-1) even syndromes and the 2^(r-1) odd syndromes have identical aggregate retained subdecks. For r>=2, not one graph on one side shares all those cards with one graph on the other. Thus the linear dependence does not imply a pair of graphs with the same recorded cards, even before considering the rest of the ordinary deck.

In general, if a stratum consists of one identifiable card whose type is exactly the coset x+C of a linear subspace C, the indicators of its card types span precisely the characters with frequencies in C-perp. Indeed those indicators are a basis of the functions constant on C-cosets, and the indicated characters are an orthogonal basis of the same space. Combining several such strata gives the union of their annihilator frequency sets for linear observations, while single-orientation identification uses their linear span: the annihilator of their intersection. One must not infer linear independence of raw multiset observations in a stratum with several cards just from its equivalence relation. Here the selector strata consist of one identifiable card, and the other retained strata are constant, so that issue does not arise.

## 3. A hitting bound for ordinary induced motif counts

Return to any paired-slot model with exterior E, variable endpoint choice x_i, and fixed rows R_i^0,R_i^1 into E-a. Write L for the subspace giving full graph isomorphism in this model. For any ordinary graph F on k vertices, let f_F(x) be its induced-copy count in G_x. Its Fourier frequencies lie in L-perp, because f_F is unchanged by translating x by any element of L. Here a frequency h means the character (-1)^(h dot x).

For a set T of slots define tau(T) as the minimum size of a set W outside a, in E, that hits every symmetric difference R_i^0 triangle R_i^1 for i in T. For the coefficient at h with nonempty support T to be nonzero it is necessary that

    k >= 1 + |T| + tau(T).

To prove this, partition the counted k-subsets by their exact exterior intersection and by the set J of slots they meet. Terms not containing a are constant. If the exterior intersection is {a} union W, the term for this class of subsets is independent of any bit i outside J. It is also independent of a bit i whose two rows agree on W: swapping the two endpoints in that slot gives a bijection of counted subsets, preserves the class, and preserves their induced graph types when a's endpoint choice flips. It preserves the internal slot edge as well. Thus only classes with T contained in J and W hitting every indicated difference can contribute to the coefficient. The class includes a, W and at least one vertex from each slot in T. This proves the bound. It is a necessary bound and not a promise that a motif at equality exists.

In the ordinary sign construction, a row difference for slot i consists exclusively of markers of slot i; the A tags added for ordinary recognition are the same for both endpoints. The differences of distinct slots are disjoint, so tau(T)=|T|. Hence:

- If the row code of M has minimum nonzero Hamming weight d, all induced motif counts through size 2d agree for every syndrome. For example one all-ones syndrome gives a pair of nonisomorphic ordinary graphs agreeing on motif counts through order 2m as well as the entire U-deletion subdeck and the a-card.
- For the even-versus-odd mixture above, only the frequency h=M^T 1 can detect the trade in an ordinary motif count. This follows by Fourier orthogonality on syndrome space and pullback along the surjective map M. So all motif totals of order at most 2 wt(M^T 1) agree between the two signed sides. Taking the columns of M from the standard basis and using each basis vector at least once makes this 2m, with r freely chosen between 1 and m.

These are equalities for small induced motifs and for selected card strata, not for the full deck. The result is at variable graph order and a variable number of independent signs; it is not a finite-order verification of the conjecture.

## Audit and source context

- Pushforwards compare multisets with multiplicity. The selector tags distinguish which stratum the card came from. The ordinary realization preserves those tags on every used selector card, which retains the rigid A.
- For linear rank, two pullbacks of characters with the same frequency do not add two dimensions. For the signed trade the common low-order motif count is an aggregate sum over the appropriate side, not a claim each pair across sides shares those motifs except in the stated distance case.
- The swap in the hitting proof is restricted to a class of subsets with the same exterior intersection and the same nonempty slot set. It requires neither a full-graph automorphism nor equality of row incidences outside W.
- Compare [Oliveira–Thatte's linear formulation](https://arxiv.org/abs/1301.4121), [Dufresne et al. on orbit sums](https://arxiv.org/html/2604.16567v1), and the [Cai–Fürer–Immerman sign-gadget precedent](https://doi.org/10.1007/BF01305232). The rank and hitting tests here are elementary calculations in this explicit reconstructed-card template, not a claim of novelty for character methods or graph trades in general.
- The full conjecture remains open in the primary research context described in the previous notes. Its unrestricted outcome does not follow from these identities.

**Next test.** Use a reachable exterior-deletion type whose type-count function has the missing syndrome frequency, or give an upper bound on the order of an ordinary motif detecting that frequency in the sign construction.
