# Bermond–Thomassen: packing the unmatched return paths

**Scope:** exact all-target threshold for one feedback rectangle with one-sided omissions and a large target side. No full solution, independent review, formal verification, or priority claim. The asymptotic refinement uses a result of Bang-Jensen, Wang and Wang; the elementary refinement does not.

## Statement

Let D be a nonempty finite simple loopless digraph of minimum out-degree at least d, with d positive. Let A and B be disjoint vertex sets such that removing every present A-to-B arc leaves a DAG. Each vertex of A may miss up to t vertices of B, with t positive. There is no restriction on how many rows omit any one target.

The exact conclusion of ceil(d/2) disjoint cycles follows if B has size at least d+tm, where one can take either of the following integers m and use the smaller:

* The elementary bound m = max(t, 2t−3).
* The ceiling of t + 14 t^(3/4) sqrt(log(4t)), using [Bang-Jensen–Wang–Wang, Theorem 5.6, v1](https://arxiv.org/html/2610.11517v1).

In particular the asymptotic sufficient number of spare targets is t² + O(t^(7/4) sqrt(log t)). This is a sufficient bound, not an asymptotic lower bound. The weighted version holds for integer vertex capacities with every cardinality, omission count and degree in the hypothesis interpreted as a sum of capacities.

## Proof

Use the flow preliminaries from the [feedback-rectangle proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bermond-thomassen-digons/FEEDBACK-RECTANGLES.md). In the DAG after deleting the rectangle, any d prescribed starts in B extend to a maximum linkage of p disjoint paths to A: a cut of fewer than d vertices leaves one of the prescribed starts and every remaining vertex outside A has a successor. Integrality and augmentation give the maximum linkage extending these starts. The start set of one maximum linkage and the terminal set of another can be combined by the residual circulation exchange proved there. In particular p is at least d.

For any such linkage, close the l paths whose terminal has an arc to its own start. On the other paths, put an undirected edge on two indices when both cross closing arcs exist. Take a maximum matching and close each pair. Let s be the number of unmatched paths. Among these paths keep an arc i→j whenever terminal i reaches start j. Their resulting digraph is oriented: unmatched vertices are independent in the mutual-edge graph. The missing diagonal has already consumed one of each row's t omissions; hence every index in the remaining digraph reaches at least s−t other indices. Also s(s−1)/2 is at most s(t−1), since each unordered pair needs at least one off-diagonal omission. Thus s≤2t−1, including s=0.

If this oriented digraph has h disjoint directed cycles, use their closing arcs to concatenate the corresponding disjoint return paths into h disjoint directed cycles of D. Counting these cycles, the individually closed paths, and the matched pairs gives exactly (p+l−s)/2+h. There is a choice with effective loss s−2h at most m. For the elementary bound, if s≤t take h=0, and if s>t use positive out-degree to take at least one cycle, so s−2h≤2t−3. For the second bound, s≤t is again immediate. Otherwise the actual minimum out-degree r in the oriented graph is at least s−t and at most (s−1)/2≤t−1 by the degree sum. By Theorem 5.6 of the cited version and s≤2t−1,
h is at least r/2 − 7 r^(3/4) sqrt(log(2s)). Consequently its effective loss is at most t + 14 t^(3/4) sqrt(log(4t)). This use of the order-dependent estimate is valid because the unmatched digraph has at most 2t−1 vertices even if D is much larger.

Fix a maximum linkage's terminals and mark min(p,m) of them. Their union of omitted target sets has size at most tm. Choose d starts outside this union, extend to a maximum linkage, and recombine with the fixed terminal set. There are at most p−d starts in the union in this linkage. If p<m all terminals were marked, so at least d paths close individually. Otherwise l≥ m−(p−d), and hence p+l≥d+m. The previous effective loss bound gives at least d/2 cycles; the number of cycles is an integer, which gives the claimed ceiling. For integer capacities, independently blow up positive-capacity vertices as in the preceding feedback result and project each packed cycle to a closed walk, then shorten it to a simple directed cycle. The capacity constraints are preserved because disjoint blow-up cycles use distinct copies.

## Audit

The sources are the [original conjecture](https://doi.org/10.1002/jgt.3190050102), the exact version of the cited asymptotic preprint, and the existing return-linkage proof. Targeted searches for rectangle-feedback cycle packing and min-max theorems found no matching formulation; this is not a priority claim. The direct written audit checked s=0, the degree-sum upper bound on r, the explicit theorem hypotheses on the small residual order, and the case p<m. The gain is to bound residual loss rather than to leave unmatched paths unused. The specialized two-omission bound of three spare targets is stronger than the generic bound at t=2. No computations or independent mathematical review are claimed.
