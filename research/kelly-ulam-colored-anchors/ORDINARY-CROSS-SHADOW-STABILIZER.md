# Kelly–Ulam: cross-shadow stabilizers and a deck-visible multiplicity census

2 January 2027. Restricted reconstruction result, directly self-audited, not independently reviewed or formalized. No priority claim. The unrestricted Kelly–Ulam conjecture remains open. This is an extension of the [connected test argument](ORDINARY-DISJOINT-ORBIT-GLUING.md) and [partial-lift argument](ORDINARY-PARTIAL-LIFT-SMALL-BANDS.md), not a new resolution of the named target.

## 1. Setup and statements

Work with finite simple ordinary graphs of order n>=4. Use the deck-recognized stable degree bands and erased skeleton of the two linked notes: at least two nonempty groups of realized degrees, separated across groups by at least two. Every surviving vertex has a uniquely determined parent band, and every internal band graph is recovered from a card deleting outside that band. Fix the named skeleton. Its band-preserving group is assumed to be exactly the independent product of symmetric groups on atoms W_i contained individually in bands B_i. For the full-lift statements every card admits the certified unique fixed-survivor skeleton completion of the linked notes; e.g. each internal band graph has realized internal degrees separated by at least two. Only cross-band binary edge coordinates remain unknown. In the partial-lift statements the recognizable, liftable deletion sites form a nonempty union L of atoms as in the second linked note; put U=V minus L.

For each W_i in one actual parent x, partition its vertices by equality of their entire cross-band adjacency rows, that is, equality of their neighbors outside B_i. Let the positive multiplicities be m_(i,1),...,m_(i,k_i), summing to s_i=|W_i|, and define

    M_i = s_i! / product_j m_(i,j)!.

**Full-lift theorem.** Every such graph with product_i M_i < 2^(n-2) is reconstructible against arbitrary graphs with the same ordinary deck. In particular, every atom may have arbitrarily large size if each contains at most two distinct cross-band adjacency rows. This class condition alone, under the stated skeleton hypotheses, suffices at every order n>=3. The full deck actually determines all the multiplicity partitions (not the rows themselves), so it can certify the exact multinomial product without knowing the parent.

**Partial-lift theorem.** For a single actual parent, the sufficient condition becomes

    product_(W_i subset L) M_i *
    product_(W_i subset U) max(1, M_i/2) < 2^(|L|-2).

The condition is sufficient whether or not the proposed mate also has the same row multiplicity partitions. In a partial packet, all multiplicities for a nonliftable atom in a band containing a liftable vertex are recoverable. The other cases are described below.

## 2. Stabilizer bound and one-parent criterion

Within W_i, any permutation of a single cross-row class leaves every cross coordinate unchanged; internally it is already a skeleton automorphism. The independent product of all these within-class groups is therefore a subgroup K of the stabilizer of x. Its order is product_(i,j) m_(i,j)!. By orbit-stabilizer the orbit of the whole array has size at most product_i M_i. There can be additional simultaneous stabilizers, so equality is not assumed.

For convenience recall the exact lower bound of the connected-test argument. If two disjoint array orbits have an identical full-lift packet, their uniform laws have signed difference f, with moments m(T) for binary cross-coordinate subsets T. Star marginals force any nonzero test to cover all physical vertices. For a disconnected covering test, the product of its proper component orbit-count polynomials is common on both orbits. In its expansion, endpoint-overlapping tuples miss a vertex and contribute zero; endpoint-disjoint tuples glue by independent atom permutations to the original test and contribute the same m(T). The original tuple occurs, so a positive multiple of m(T) would equal zero. Thus a nonzero test must be physically connected and have >=n-1 edges. An inclusion-minimal such T has signed marginal on the T cube equal to m(T) times the alternating sign: expand indicators of zeros and use all proper moments zero. In particular EACH orbit must realize at least 2^(|T|-1) distinct patterns and have size at least 2^(n-2). This last parity step is the group-reconstruction argument of Alon, Caro, Krasikov and Roditty. A small orbit of just one actual parent rules out every distinct same-deck mate; no assumption is imposed on the mate's cross rows. Combining bounds proves the first assertion.

For k_i<=2, M_i is at most the central binomial coefficient of s_i. The ratio p_s=binom(s,floor(s/2))/2^s is <=1/2 for every s>=1 and strictly <1/2 for s>=3: p_1=p_2=1/2, p_(2k+1)=p_(2k)(2k+1)/(2k+2), and p_(2k+2)=p_(2k+1). There are at least two atoms. If there are at least three, the product M_i/2^n is at most 1/8. If there are exactly two and n>=5, one has size>=3, so the product is strictly below 1/4. The orders 3 and 4 already follow from the general small-order theorem (McKay 2022); no new case enumeration. This proves the two-row corollary. More generally the exact multinomial test allows some atoms with more rows if other atoms provide enough savings.

For an illustration of the difference between the previous raw group bound and this one, take a clique A of size 2m, an independent set B of size 2m, split both into equal halves and put cross edges only between matching halves, complete there. The degrees in A and B are 3m-1 and m with a gap >=2 for m>=2. Its erased atoms have size 2m each, but each has only two cross rows. The raw factorial product fails the threshold for m>=2 (already (4!)^2>2^6 and each increment multiplies the product faster than 16). The multinomial criterion succeeds at every m>=2. This illustrates strict improvement relative to that criterion, not novelty of reconstructing this particular split graph.

## 3. Recover all cross-row multiplicities in the full ordinary deck

Fix one named atom W of size s in band B of size b. For an r-subset S of W with 2<=r<=s define d(S) as the number of *vertices* outside B on which the adjacency bits of vertices of S are not all equal. It is zero exactly when all r cross rows agree. For every r write c_d for the number of such S with d(S)=d, with 0<=d<=n-b; put c_(n-b+1)=0.

Each card is completed and aligned only in the erased skeleton; no missing cross bit is filled. The group of alignments preserves W and B setwise. In each card count r-subsets S of the surviving W by the number d' of retained outside-B vertices on which their bits disagree; sum across every card occurrence and call the resulting histogram t_d. It is well-defined without canonical vertex-level labels.

For fixed S with d(S)=d, exactly n-r deletions retain S. Deleting one of its d outside disagreement positions reduces the disagreement count by one. Every other deletion retaining S leaves it unchanged. Consequently

    t_d = (n-r-d)c_d + (d+1)c_(d+1).

When r<b, the diagonal coefficient is >=b-r>0 throughout the possible range. Descending from d=n-b reconstructs all c_d, including c_0. In particular this works for r<s.

Let e_r denote the number of r-subsets whose full rows agree. We already know e_1=s. For s>=3 the recurrence recovers e_r for 2<=r<s, and e_s is 1 exactly when e_2=binom(s,2); otherwise it is 0. For s=2 and b>2 the recurrence recovers e_2. For s=b=2 the only pair occurs in n-2 deletion cards. If the true disagreement count is zero all these observed distances are zero. If it is one, n-3 of them equal one; if >=2 every observed distance is positive. Since n>=4, this distinguishes zero from nonzero even though the displayed recurrence can be singular. For s=1 the multiplicity partition is trivial. Thus no division by a potentially zero coefficient is used.

Finally if a_j is the number of cross-row classes of size j, then

    e_r = sum_(j>=r) binom(j,r) a_j,    1<=r<=s.

This triangular integer system, diagonal one, recovers every a_j by descending subtraction. The result is the complete multiset of class sizes for each named atom. It does not label individual vertices within classes or recover the actual adjacency rows. In particular the two-row hypothesis and the multinomial sufficient bound are ordinary-deck-visible. Counting distinct cards instead of their multiplicities would invalidate the recurrence.

## 4. Partial lift: contract unsupported atoms, but charge their true orbit cost

Use exactly the partial-lift setup of the linked note. Its moment argument shows that any inclusion-minimal nonzero T contains all liftable vertices L. The graph of selected coordinates, augmented by free internal cliques in every nonliftable atom it touches, is connected: proper packet orbit invariants glue components, as in the linked proof. Contract the q used nonliftable atoms; this gives |L|+q nodes in a connected graph with |T| selected edges, hence |T|>=|L|+q-1. The alternating minimal signed marginal gives each orbit at least 2^(|L|+q-2) patterns on T.

In computing the patterns from a single actual parent, permutations on unused U atoms can be taken to be the identity. Indeed, the endpoints of every selected coordinate lie in used atoms or L, and their inverse images remain in those atoms. On the remaining factors quotient by the product of within-shadow-class stabilizers; two group elements in the same coset gK of this product have equal full arrays (and thus equal selected patterns). Therefore the number of possible patterns is at most product_(W_i subset L) M_i times product_(used U atoms) M_i. Comparing with the preceding lower bound and dividing by 2^q gives

    2^(|L|-2) <= product_(W_i subset L) M_i *
                product_(used U atoms) (M_i/2)
              <= product_(W_i subset L) M_i *
                product_(W_i subset U) max(1,M_i/2).

Strict violation suffices to reconstruct. This improves the factorial criterion, particularly when very large nonliftable atoms consist of full twins. Unused atoms and factors below one are treated by the maximum; one cannot multiply by an extra factor <1 for an unused atom.

## 5. Partial packet census and its exact limitations

For S an r-subset in one atom W, define d_L(S) and d_U(S) by counting disagreement positions separately in L outside B and U outside B. In every selected card retaining S, the U count is unaltered and the L count drops by one iff the deleted vertex is an L disagreement position. Let r_L=r when W subset L, otherwise zero. In the selected packet the two-dimensional histograms satisfy

    t_(d,e) = (|L|-r_L-d)c_(d,e) + (d+1)c_(d+1,e).

The range of d is at most |L|-|B intersect L|. Accordingly, whenever r_L<|B intersect L|, all diagonal coefficients are positive and the same descending inversion works for every fixed e. It extracts c_(0,0). For every nonliftable W in a band with at least one liftable vertex, this works for every r and hence the full multinomial factor is recovered. For a liftable atom W of size s>=3, it works for r<s (since |B intersect L|>=s) and the same e_2 test handles r=s. For s=1 the partition is trivial. For a liftable size-two atom with |B intersect L|>2 the recurrence works. If |B intersect L|=2 and at least two liftable vertices are outside B, the only pair has all its U disagreement positions observed in every retained selected card, and the same pair test on the L observations works. The degenerate cases of too few outside liftable sites, or a wholly nonliftable band, are not claimed to be resolved by this census. The factorial upper bound always remains valid for any factor whose multiplicities have not been determined.

## 6. Prior art and audit

- Alon–Caro–Krasikov–Roditty, [Combinatorial reconstruction problems, 1989](https://doi.org/10.1016/0095-8956(89)90016-6), Thm 2.1/Remark 2.2, supplies parity pattern separation. Tutte/Kocay/Thatte supply the disconnected-motif product framework, as cited in the connected-test note; the skeleton/partial-packet hypotheses and results are inherited explicitly. Section 2 is an orbit-stabilizer refinement, not a claim of a new group theorem.
- Stacho, [1992 primary paper](https://emis.de/ft/15726), Thms 1–3, has earlier degree/deletion-signature reconstruction conditions. Farhadian, [2017 anchor paper](https://arxiv.org/abs/1704.01454), treats removal of an orbit when its complement is an anchor; this is a different hypothesis and may cover some examples here. [Interval Graphs are Reconstructible](https://arxiv.org/abs/2504.02353) proves a broad earlier class using interval structure, including twin handling. [Prime Graphs with Almost True Twin Vertices](https://www.mdpi.com/2227-7390/13/21/3466) proposes a related reconstruction direction for almost twins, not the same equal-row hypothesis. None is asserted to establish the exact multinomial sufficient condition with the census displayed here.
- Prior internal notes TWIN-BLOCK-ORBIT-MOMENTS, STABILIZED-TWIN-CLASS-SUBDECK and SHADOW-VALENCY-DECONVOLUTION recover interface invariants under different colored/anchor conditions. The new census counts equality multiplicities in the recognized ordinary skeleton, without fixing an asymmetric interface or labeling the deleted cross row.
- [McKay, arXiv:2102.01942v4](https://arxiv.org/abs/2102.01942v4), already verifies ordinary reconstruction through 13 vertices. Current restricted Rutz preprint [aiXiv:2612.12018](https://aixiv.online/abs/2612.12018) concerns distinct walk sequences and does not resolve the general conjecture. Within this search no universal resolution was found; priority of this specific refinement is not asserted.
- Every histogram is a count over actual card occurrences; restored skeletal structure is used only to identify named atoms and bands. No reconstruction of cross-coordinate values missing from a card is assumed. The class stabilizer is a subgroup, not asserted to be the whole stabilizer. The full result uses just one parent for the upper bound and is not uniqueness limited to a promised competitor class. Partial packet limits are explicit. No polynomial runtime is claimed; no independent review or Lean check performed. This remains a research checkpoint under #2397, not a main-publication candidate by itself.
