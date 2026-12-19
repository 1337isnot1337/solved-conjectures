# Signed grids for mixed underfull and overfull BEC pieces

**Scope:** Structured exact-product BEC packing with mixed piece sizes. Zero cells absorb underfull pieces; oriented double cells absorb overfull pieces. The result gives a degree-sequence certificate and a weighted exterior condition, not an unrestricted packing theorem. Direct written self-audit, no independent mathematical review, formal verification, or priority claim.

## The signed-grid certificate

Partition the two inputs into P source parts and Q target parts of orders α_i,β_j. Start with one position in each of the PQ cells. Choose nonnegative row and column deletion counts r_i^−,c_j^− with the same total. Set

~~~math
r_i^+=\alpha_i-Q+r_i^-,\qquad
c_j^+=\beta_j-P+c_j^-.
~~~

Require these counts to be nonnegative. They have the same total since the two graphs have the same order. Choose nonnegative r_i^H≤r_i^+ and c_j^F≤c_j^+ so that the sum of r_i^H equals the sum of c_j^+−c_j^F. Also require a complement matching of size at least r_i^H in source piece i and one of size at least c_j^F in target piece j.

Suppose the following three simple grid graphs have edge-disjoint realizations:
- deletion graph with degrees (r^−,c^−);
- source-oriented double graph with degrees (r^H,c^+−c^F);
- target-oriented double graph with degrees (r^+−r^H,c^F).

The [asymmetric double-grid max-flow test](bec-asymmetric-double-slot-grids.md) gives an explicit sufficient condition to realize them in sequence. At each step use the already occupied cells as forbidden entries. If the current row and column maximum demands are D_X,D_Y, the previous forbidden degrees are at most P_X,P_Y, and the current total demand is R, it suffices that

~~~math
R\ge D_X(P_Y+D_Y)+D_Y(P_X+D_X).
~~~

One can instead supply the three graphs directly, for example on disjoint rectangular supports.

Delete the cells of the first graph and double the cells of the latter two. The row and column position counts are exactly the required piece sizes. On each oriented side use the designated number of complement pairs, independently permuted into their double slots. The remaining singleton labels are independently permuted into their singleton positions, including both places of any opposite-oriented double. No internal-to-internal conflict is possible, since every cell of capacity two uses a nonedge on at least one side.

## Weighted packing test

For each vertex u let m_u be the size of its permutation pool, counting objects for a pair pool and counting labels for a singleton pool. Suppose on **both sides** every vertex has exterior-neighbor weight

~~~math
\sum_{v\text{ adjacent outside the part of }u}\frac1{m_v}\le\delta
~~~

for sufficiently small absolute δ. Then the two graphs pack. Indeed, the within-part weighted degree is at most three, and the external weighted degree at most δ. A canonical possible edge conflict specifies two source endpoint placements and two target endpoint placements, with probability at most four times the product of the four weights. If two endpoints use the same permutation, the factorial correction is at most a factor two on that side; if two endpoints are one selected pair there is no such input edge. Position-wise the weight of all possible labels is one, also at a fixed endpoint index of a pair. For a fixed vertex, summing over its possible positions cancels its own weight, the weighted choices at the paired positions sum to one, and the remaining edge endpoints contribute O(1) on one side and O(δ) on the side of an exterior edge. The same bound holds at a specified slot, by first summing the two endpoint weights at that position. A pair object or pair slot accounts for at most two such terms. Thus the sum of conflicting-event probabilities per shared permutation coordinate is O(δ). The [canonical injection local lemma](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63) applies with twice the elementary event probabilities. The calculation is insensitive to deleted cells because feasible positions were counted from the actual slots of each pool.

## Mixed-size equality witness with unequal deficit masses

Take even a=b, B=b+1 and n=B²−1, using B parts per side. Choose integers p,s growing with B, with s≤p and 4p+1≤B. On the H side choose p overfull parts of size B+s, p underfull parts of size B−s, one part of size B−1, and all other parts of size B. Reserve p of its neutral parts for padding deletions. On the F side choose 2p overfull parts of size B+s, 2p underfull parts of size B−s, one of size B−1, and all others neutral. Both sums are n, but the total underfull deficit on F is 2ps+1, versus ps+1 on H.

Delete an s-regular bipartite pattern between the 2p source rows of underfull or padded-neutral parts and the 2p underfull target columns, plus the one cell of the two one-deficit parts. Double one s-regular pattern between the p overfull source rows and the first p overfull target columns, oriented toward H. Double another s-regular pattern from the padded-neutral source rows to the other p overfull target columns, oriented toward F. The three supports are disjoint. Their positions give exactly the required orders, including compensation of every padded-neutral row. Complement matchings of s edges exist in the overfull parts under the cap b, by the same minimum-degree matching argument as in the [overfull theorem](bec-oriented-double-slot-grid.md).

For a graph family realizing the weighted condition, in overfull pieces start with the complete graph minus an s-regular spanning complement, using parity-compatible circulants, and optionally delete a further 2u-regular circulant for u a tiny fixed multiple of s. Link suitable consecutive equal-order pieces by u edge-disjoint perfect matchings per pair. This restores degrees lost in the extra deletion and keeps exterior degree O(u), so its exterior weight is a small constant since every used pair pool has size s and singleton pools have order Θ(b). In neutral and underfull pieces one can simply take cliques, leaving their outside degree zero. The orientations use s disjoint complement pairs per occupied overfull piece. Both actual caps b are attained, and (b+1)²=n+1. Neither a complete one-entry grid nor the all-overfull double-grid construction accounts for this displayed partition.

**Audit and limits.** The flow criterion supplies disjoint edge sets, not just three separate degree realizations. Pair credits are checked on the oriented side only, and changing a deletion count on one side is paid for by the corresponding double count. The theorem is a checkable conditional certificate and does not prove that arbitrary large near-clique partitions satisfy it. It is based on the classical degree criterion and canonical injection lemma and makes no unrestricted BEC or priority claim.
