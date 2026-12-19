# Kelly–Ulam: regular long-voltage cores are rigid at equality and locally stable

**2026-12-15.** Extends the [sharp cubic long-voltage core](SHARP-CUBIC-LONG-VOLTAGE-CORE.md) used in the paired-lift obstruction. This is a statement about standalone signed cores, not a lower bound on all possible delayed switches or a general graph reconstruction theorem. Direct written proof and audit; no independent review, formal verification or priority claim.

## Sharp bound and exact normal form

Let X be a finite simple d-regular graph, d≥3, with a binary edge signing whose shortest odd-parity cycle has length k≥9. Then

    |V(X)| ≥ (d+1)k/3.

In the equality case the signed graph, up to vertex switching, has the following normal form. Start with a cycle D=C_k, with positions indexed mod k. In column i add a group H_i of t_i vertices, each attached to the three cycle vertices i−1,i,i+1. Outside D put every edge within H_i and between consecutive groups, and no other edge. The nonnegative integers t_i satisfy

    t_(i−1) + t_i + t_(i+1) = d−2.

Equivalently, they are 3-periodic with three consecutive terms summing to d−2; if 3 does not divide k they are constant. Assign each vertex in H_i to position i, yielding a projection to D taking edges to a step or collapse. The signing is the pullback of a single seam of D, up to switching. Conversely, all graphs of this form realize equality and have shortest odd-parity cycle exactly k for that signing. In particular, equality is possible when 3 divides k or 3 divides d−2, and impossible otherwise.

**Proof of the bound.** Fix a shortest odd cycle D. It has no chord, since a chord splits it into two shorter cycles whose sign parities add to one. If an outside vertex meets D at positions of cyclic distance at least three, the two routes on D joined to the two-edge path via that outside vertex are both shorter than k and again one is odd. Thus its neighbors on D are pairwise at cyclic distance at most two. Any set of at least three such positions must be contained in a consecutive triple: place one at zero and express the others in [−2,2]; for k≥9 a difference of three or four in that interval also has *cyclic* distance greater than two. In particular each outside vertex consumes at most three of the (d−2)k edges leaving D. This proves the bound. At equality all outside vertices have exactly three neighbors on D, forming a consecutive triple and determining their hub group H_i uniquely.

**Proof of the adjacency normal form.** If two hub vertices are adjacent, all cross-pairs of their cycle neighbors have cyclic distance at most three. Indeed when that distance is at least four, the three-edge path through both hubs and the two arcs of the cycle yield two shorter cycles of opposite parity. A hub centered at zero has cycle neighbors −1 and 1 among others. An adjacent hub must have all three of its cycle neighbors within distance three of both −1 and 1. For k≥9 this intersection is exactly the five-position interval [−2,2] modulo k. Any consecutive triple contained in it has center −1, zero or 1. Thus the only permitted adjacency between hubs is inside a group or between consecutive groups. Counting the edges at cycle vertex i gives the displayed t-recurrence. A hub centered at i has d−3 neighbors outside D and there are at most t_(i−1)+t_i+t_(i+1)−1=d−3 permitted other hubs. Hence all the permitted edges are forced. Subtract consecutive equations to obtain t_(i+3)=t_i. This proves the graph shape and divisibility condition.

**Proof of the signing normal form.** Let c be the pullback of the seam by the column projection. It has parity one on D, and every closed walk shorter than k has c-parity zero: its projection has fewer than k steps and cannot wind oddly on the cycle. By switching at cycle vertices, first make the actual signing agree with c on D, possible since the parities on D agree. Their difference has parity zero on every shorter simple cycle. At a hub, compare any two incident edges to D using the short arc between their endpoints: the resulting triangle or four-cycle makes those two edge differences equal. One switch at the hub then makes all three agree with c. Every allowed hub-hub edge has a common neighbor on D because its centers differ by at most one. The triangle through that common neighbor forces the last edge difference to be zero. Conversely the normal-form graph is d-regular by the displayed recurrence; its signing is odd on D and no shorter closed walk can wind oddly. Its size is k+∑t_i=(d+1)k/3.

## Explicit stability with a vertex surplus

Set ε=3|V(X)|−(d+1)k, a nonnegative integer (three times the surplus above the bound). Call an outside vertex good if it has three neighbors on D, bad otherwise. Then:

- At most ε vertices are bad, and the sum B of edges from the bad vertices to D is at most 2ε. Indeed ε is exactly the sum of the deficits 3−|N(x)∩D| over all outside vertices, and a bad vertex has at most two such neighbors.
- Assign each good vertex to its hub group. Let b_i count bad neighbors of cycle vertex i, so ∑b_i=B. At every column,
  
      t_(i−1)+t_i+t_(i+1)=d−2−b_i,
      t_(i+2)−t_(i−1)=b_i−b_(i+1).

  Thus the local 3-periodic recurrence breaks only at the at most 2B indices adjacent to a nonzero b_i.
- Good-good edges are allowed only within or between consecutive groups, by the same shortcut argument. If w is good in column i and z(w) is its number of bad neighbors, the number of missing allowed good-good edges incident to w is exactly z(w)−b_i. This is nonnegative: w has d−3 exterior neighbors, of which z(w) are bad; the allowed good pool has size d−3−b_i. Summing over good vertices counts missing edges twice, so their total is at most dε/2. In particular deleting the ≤ε bad vertices and adding at most dε/2 allowed edges produces the complete permitted hub adjacency relative to the surviving groups (whose sizes can still have the displayed local defects).
- On the induced subgraph of D and the good hubs the original signing is switch-equivalent to the seam pullback, even with missing hub edges. Every present hub-hub edge still forms the required triangle, and the projection on that subgraph is well-defined.

This stability statement gives no assumption about edges or signing among the bad vertices. In particular it does not say the full graph is a small edit of a unique extremizer when divisibility or group sizes prevent it.

## Attribution and audit

Classical sign switching and parity background: [Zaslavsky, Signed analogs of bipartite graphs](https://people.math.binghamton.edu/zaslav/Tpapers/sabg.dm-online.pdf) and [Bilu and Linial's two-lifts](https://arxiv.org/abs/math/0312022). The bound reuses the elementary two-edge shortcut of the cubic case; the new step is the three-edge shortcut, which forces exact local adjacency and a normalized signing. The k≥9 hypothesis handles wraparound in the five-position intersection; it is not being claimed for smaller cycles. The stability deficit identity counts only edges leaving D, and the missing-edge estimate counts unordered edges twice. The theorem constrains the proposed sparse long-voltage cores used in the Kelly–Ulam research family, and leaves the general conjecture open. Next: analyze whether the bad vertices can be assigned to columns compatibly with the signing under a bounded surplus, or whether a bounded number of defects causes a genuinely different long projection.
