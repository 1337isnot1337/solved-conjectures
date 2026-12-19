# Size-adaptive separating tests for short-diameter tree decks

December 19, 2026. Supporting Kelly–Ulam research (#1643). Written proof and self-audit only. No independent review, formal verification, or priority claim.

**Theorem.** Let D be a diameter bound and h=floor(D/2)≥2. There is an absolute constant C such that every n-vertex tree of diameter at most D is reconstructed against arbitrary graphs from its ordinary k-deck whenever k is at least the smaller of n and

    ceil(D+2+C 4^h n^(1−2/(2h−1)) (log(2n))^(1/(2h−1))).

For h≤1 the earlier constant bound applies. In particular a single o(n) kept-card bound works uniformly for all trees of diameter at most sqrt(log n), where log is natural. For fixed h≥3 the power of n improves on the previous fixed-diameter bound. We make no claim for arbitrary diameter.

## Rooted separation

Use anchored counts of connected induced rooted types containing the root, as in [the previous note](BOUNDED-DIAMETER-SUBLINEAR-DECK.md). Let F_h(N) be an integer sufficient test order for rooted trees of height ≤h and order ≤N, possibly comparing two trees of different orders. Counts beyond the order are zero. Write U_h(N)=N^(1−2/(2h−1)) (log(2N))^(1/(2h−1)). We prove F_h(N)≤A_h U_h(N). The h=2 case is the preceding rooted-star argument and clique-union threshold estimate; an absolute A_2 absorbs the integer cutoff and small N.

For h≥3, compare two rooted trees of height at most h and order at most N. Let Δ(A) be their multiplicity difference on rooted branch isomorphism types, and s(A) the order of A. The sum of s(A) over distinct types with Δ(A)≠0 is at most 2N. Each such type appears at least once in one of the two trees, and their combined branch orders sum to at most 2N.

Fix b≥1. If all differences have size at most b and there is a difference, choose a largest differing rooted type A. The test consisting of a new parent root attached to the root of A detects Δ(A) at order at most b+1: smaller and same-size other types give zero, while larger types cancel. Otherwise choose A0 of minimum size among differing types above b. For each other differing type A above b, apply the induction at N'=s(A)≥s(A0). There is a rooted count coordinate X_A of order at most F_(h−1)(s(A)) on which A differs from A0. Form a function of branch type T:

    Z(T)= prod_(i=1)^b (s(T)−i)
          · prod_(A≠A0, s(A)>b, Δ(A)≠0) (X_A(T)−X_A(A)).

It vanishes on all differing types except A0, where it is nonzero, so sum_T Δ(T)Z(T)≠0. Factors need not be nonnegative, since only one differing type contributes.

A branch size is a sum of rooted endpoint-path counts of orders 1 through h: each branch vertex gives the unique path to its hub. Every summand in the expansion of Z is a product of count coordinates. To sum such a product over branches, choose the hub and one rooted branch subset per factor, then add the parent root. The union is connected and rooted, with its selected vertices in one branch. Group by its exact rooted type; on each type the spanning configurations can be counted without labels. Tests may repeat and overlap; constants omit the corresponding test. Total test order for the separating function is at most

    2+hb+sum_(A≠A0, s(A)>b, Δ(A)≠0) F_(h−1)(s(A)).

Thus agreement of all anchored counts through a uniform upper bound on this order yields a contradiction. The functional may be chosen for the pair being compared: in a uniqueness proof, all rooted count types up to the uniform order were already specified.

## Bound the test cost

Put δ=2/(2h−3) and β=1/(2h−3). For b<s≤N, U_(h−1)(s)=s^(1−δ)(log(2s))^β≤s b^(−δ)(log(2N))^β. By the combined size budget, a uniform test order is

    ceil(2+hb+2 A_(h−1) N b^(−δ) (log(2N))^β).

Take b=ceil(U_h(N)); then U_h(N)^(1+δ)=N(log(2N))^β, so the last term is at most 2 A_(h−1) U_h(N). For N≥2 we have U_h(N)≥1 and b≤2U_h(N), giving test order at most (2h+3+2A_(h−1))U_h(N), including the ceiling. This also dominates b+1 for the all-small case. N=1 is trivial. Taking A_h=C0 4^h for a sufficiently large absolute C0 proves the claimed rooted bound. Any cutoff above N can be clipped to N because the largest nonzero rooted type is the full tree.

This improves on the midpoint recurrence by charging each separator coordinate at the order of its own competing branch, not at N. Choosing the smallest differing large type is what permits those smaller induction bounds.

## Ordinary cards and growing diameter

Use the [longest-path center extraction](BOUNDED-DIAMETER-SUBLINEAR-DECK.md): D+2 cards recognize the promised tree and its actual diameter against arbitrary mates (by the shortest induced cycle obstruction and the edge count). A longest path identifies either the center vertex or the center edge. Rooting at the vertex, or at each endpoint of the split edge, gives height ≤h. Use counts of anchored tests on the oriented paths, including products of two tests in the edge case, to recover the rooted signature or unordered pair of signatures. Every union has at most D+1+2F_h(n) vertices. The rooted bounds then identify all parts and hence the tree.

For D≤sqrt(log n) and h≥2, the logarithm of the nonconstant term divided by n is

    h log 4 − (2 log n−log log(2n))/(2h−1)+O(1).

The first term is at most (log 4)/2 times sqrt(log n) and the subtraction is at least (2−o(1))sqrt(log n). The ratio therefore tends to zero uniformly; the additive D+2 and constant-diameter cases are also sublinear.

## Audit and attribution

Checked the signed-support size budget, charging the induction at each competitor's own order, the size-coordinate reduction, the all-small exception, overlapping selections, integer cutoffs and the uniform diameter estimate. All checks were written, without formal or computational validation. [Groenland–Johnston–Scott–Tan, §5.4](https://doi.org/10.1007/s11856-025-2858-3) use the center anchor and give a linear kept-card condition for low diameter. [Kostochka–Nahvi–West–Zirlin](https://dwest.web.illinois.edu/pubs/root3rec.pdf) study rooted reconstruction with small deletion budgets. Focused prior-art queries on growing diameter, sublinear kept-card sizes and rooted separating tests did not find the same bound; priority is not established. No main PR pending independent review of a consolidated package. General Kelly–Ulam remains open.
