# Kelly–Ulam: exact distance tradeoff for noisy aligned row projections

**2026-12-15.** Restricted incidence-table result, written proof and self-audit only. No resolution of general Kelly–Ulam, no independent review, and no priority claim.

## Model and exact distance

A full table is a multiset of N point words on m named finite row alphabets, each with at least two symbols. A listed view is indexed by a deleted row block D and gives the exact point-word counts on the complement of D. Positions of the views are named; the list F may contain repetitions. These are the aligned incidence tables of the [symmetric point scaffold](ALTERNATING-SET-ROW-DECKS.md), not arbitrary unlabelled graph cards.

For two tables n,n' with the same N, write M(n,n') for the sum of positive entries of n-n', equivalently half the L1 distance. For 0<=k<=m define

    g(k) = min over row sets T with size at most k
           of the number of listed D disjoint from T.

Take any point distance budget B>=1, and replace B by min(B,N) if necessary. Put k=min(m,1+floor(log2 B)). Then the minimum possible number of differing listed projections among distinct tables with M(n,n')<=B is **exactly g(k)**. In particular the optimal examples simultaneously achieve the projection-distance bound and a point distance no larger than B, at the given N.

### Lower bound: find one small row test

The signed difference f has positive and negative mass M, and hence at most 2M nonzero entries. There is a coordinate pattern on at most floor(log2(2M)) rows with nonzero signed marginal. To see this, while the support under consideration has more than one point, pick a row taking two or more values and keep the smallest nonempty value fiber. Each step reduces the number of retained support points by at least a factor of two, and after at most floor(log2 of the initial support size) steps a single support point remains. The prescribed row pattern then has marginal equal to its nonzero coefficient. The chosen rows cannot repeat; if m is smaller it bounds the number of steps as well.

Let T be these test rows. Any listed deletion disjoint from T retains the test pattern and therefore must show a different projection. There are at least g(k) such views. This works without an assumption that the differing views were themselves known.

### Upper bound: an alternating cube attains it

Take a minimizing T with 1<=|T|<=k. A minimizer can be chosen nonempty when k>=1 since enlarging T cannot increase the number of disjoint listed blocks. Choose two symbols in every row of T and fix every other row. Add the even half of this cube to a common background table for n and the odd half for n'. Their point distance is 2^(|T|-1)<=B, so the common background can fill their masses up to N. A listed projection differs exactly when D avoids T: if D hits T the two signs cancel in pairs, and if D avoids T the projected support remains injective. This gives precisely g(k) differing projections.

## Simultaneous errors in the views and in the survivor multiset

Assume N is known. Each candidate's full-word multiset can lose at most r points and acquire at most s stray points before the observed multiset is formed. Among the listed aligned projection positions there can be at most e arbitrarily incorrect values and z erasures, with erasure positions visible. Thus the incorrect views keep their labels and are not mistaken for a different deletion block. No independence or distribution of errors is assumed.

Set B=min(N,r+s). If B=0 the observed multiset is already the parent. Otherwise the parent is uniquely determined for every admissible combined observation **if and only if**

    g(min(m,1+floor(log2 B))) > 2e+z.

For a fixed known erasure set, remove those positions from F before computing g and use z=0.

**Necessity on the two channels.** If n,n' can both yield the observed multiset y, then the positive mass of n-n' is at most the positive mass of n-y plus that of y-n', at most r+s. Any position at which their correct projections differ must be erased or incorrect for at least one of them. At most z+2e positions can do that. The distance theorem therefore gives uniqueness under the displayed strict inequality.

**Joint sharpness.** If the inequality fails, choose the alternating-cube pair from the upper bound, with M<=r+s and at most z+2e differing positions. Erase up to z of the differences, and distribute the remaining positions between the two parents so that each parent disagrees with the received value at no more than e positions. Use the common value in every other position. Independently, write the two parent tables as their common part C plus disjoint positive and negative differences of size M. From each difference remove min(r,M) points. Use as received multiset C together with both retained differences. Each parent then requires at most r deletions and at most M-min(r,M)<=s insertions. Thus the two parents yield exactly the same pair of noisy observations with the required budgets. This also covers pure corruption, pure erasure, or pure point-loss cases by setting the other budgets to zero.

For comparison, if F consists of all b-element deleted blocks, g(k) is the binomial coefficient choosing b from m-k (zero if m-k<b). For the usual list of m single-row deletions, g(k)=m-k. For B>=1 the criterion in this case is equivalently B < 2^(m-2e-z-1); if the exponent is nonpositive no positive integer budget passes. The noiseless point-loss threshold in [the block-deletion note](BLOCK-DELETION-POINT-LOSS-THRESHOLD.md) is the special case e=z=s=0.

## Equality at a strict distance step

Suppose 1<=k<=m, g(k-1)>g(k), and a pair at point distance at most 2^(k-1) has exactly g(k) different views. Then the pair has distance exactly 2^(k-1), and its signed difference must be a minimum parity cube of k independently varying row blocks, in the sense of the previous note.

Indeed, for any row set of size at most k-1, more than g(k) listed deletions avoid it. At least one therefore gives the same projection for the pair. Every such low-order marginal of the signed difference is zero. The minimum trade bound and equality classification give the claim. On this cube a view agrees precisely when its deleted block contains an entire varying row block. Thus the equality schedules are specified by the list of such containments, even if a varying block is not a singleton. No classification is asserted when g stays constant between the two consecutive budgets.

## Audit and source context

- The bound isolates a point of the **signed support**, not necessarily a point appearing only once in either full multiset. An individual nonzero coefficient suffices for unequal projected counts.
- The point channel compares tables of a common known mass; the received multiset is allowed to have a different mass. All budgets are upper bounds. The sharp pair works for a fixed N because the background table is unconstrained and can add exactly N-M common points.
- The row labels are trusted and errors are substitutions at fixed listed positions, not arbitrary reorderings or deletions of unknown labels. The theorem is about table recovery, not recovery of an alternating orientation bit or robustness of the graph alignment itself.
- [Kovačević and Tan](https://arxiv.org/abs/1612.08837) provide the multiset coding context for insertion and deletion distance. [Radcliffe and Scott](https://ora.ox.ac.uk/objects/uuid%3A8555d213-8675-47bb-b0e1-b8de5977c903) give relevant group-action reconstruction background, and [Ghorbani et al.](https://arxiv.org/abs/1810.02296) give the minimum binary trade classification used in the equality step. The exact deletion-family distance curve and its simultaneous sharpness for the two observation channels are the specific checkpoint; no priority determination is made.
