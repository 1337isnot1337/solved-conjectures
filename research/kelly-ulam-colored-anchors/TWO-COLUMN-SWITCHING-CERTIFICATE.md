# Kelly–Ulam: two-column switching certificate

**2026-12-14 | Status:** Partial reconstruction result, self-audited only. No independent review, priority claim, or solution of unrestricted Kelly–Ulam.

## Result

Keep the two-sided aligned skeleton setup and its deck-visible invariant weight tables W from [ORBIT-RESOLVED-INTERFACE-WEIGHTS.md](ORBIT-RESOLVED-INTERFACE-WEIGHTS.md). Choose two distinct liftable columns c,d. Form the possible table-confusion graphs J_c,J_d as there: a column change affects only the mask of that column's position in each row, by at most one.

If J_c union J_d is bipartite with a partition W=L union M for which a real linear functional on the weight tables satisfies

    max over w in L of ell(w) < min over w in M of ell(w),

then the colored deck reconstructs the graph. In particular **at most two different labelled weight tables suffice**, regardless of the skeleton group size and even if neither column has an isolated table. More generally an affinely independent table set with bipartite union confusion graph meets this hypothesis (one may prescribe two distinct constant values on the parts by an affine functional).

The criterion is about the whole labelled table, not single degrees within rows. It transfers to the ordinary deck using named shadows on a unique asymmetric anchor.

## Proof by conditioning the two column marginals

Suppose two distinct candidate orbits have equal deck. Let f be the nonzero difference of their uniform orbit measures on the full labelled arrays. Equal decks give zero complete marginal of f after deleting c, and likewise after deleting d. For any fixed array outside both columns, restrict f to that outside pattern. This restriction has zero marginals in the two remaining column variables: fixing the outside pattern is a restriction of either single-column projection, since both projections retain the outside pattern. Choose an outside slice where f is nonzero.

Build a bipartite graph with left vertices the possible whole binary c-columns and right vertices the possible whole d-columns. A nonzero value of f for a pair gives an edge, oriented left to right for positive f and right to left for negative f, with weight |f|. At every node the incoming and outgoing masses agree by the zero marginal. Therefore the nonzero oriented support contains a directed cycle: follow outgoing positive-weight edges, which exist at every vertex entered, and use finiteness. The arrays represented by successive edges of the cycle differ alternately in the c-column and the d-column. Each change is nontrivial because the two edges have different endpoint on one side. The table changes too: within a single table and fixed other columns, an omitted column is determined bit by bit from the known mask counts. Thus each step follows an edge of the appropriate J, and the successive tables have alternating parts L,M.

The total change in w over the c-changing steps alone is the zero vector. To see this, decompose w into the contribution of the fixed outside columns, the contribution of column c, and that of column d. Each c-changing step changes only the c contribution; d-changing steps leave this contribution unchanged. Along a closed cycle it telescopes to zero. But since c-changing steps occur every other step and the table parts alternate, all c-changing steps go from L to M, or all go in the reverse direction. The linear functional ell changes strictly in the same direction every time, contradicting zero total c-change.

If |W|=1, any single column projection is already injective on its table slice. If |W|=2 use one table per part and a functional separating the two distinct vectors. Both conclusions hold even when the earlier single-column isolated-table certificate fails.

## A simple family not covered by group size or single-column table isolation

Take H a monochromatic cycle of even length m>=6 and B=H. Take R an independent set of k>=m vertices, all of another color. A is the product of the dihedral cycle group and the full symmetric group on R, acting faithfully on the coordinates. All columns lift: after erasing the interface the R vertices are isolated, so any permutation of the surviving monochromatic vertices can extend. All H row cards lift because a cycle-minus-vertex is a path, whose endpoints specify the edges to restore.

For arbitrary attachments with labelled row sums alternating 1,2 around the cycle, the single invariant mask is B by R, and W contains precisely the two alternating patterns (rotations can exchange them). For every column the two tables are adjacent in the possible confusion graph, since their difference in every row is ±1 and all rows use the same mask. Neither weight table is isolated. The scalar row-degree gap condition also fails, and |A|=2m k! is above the previous global group bound. The new two-column certificate reconstructs the graph without imposing any restrictions on which individual columns supply the 1 or 2 neighbors per row.

## A more general finite certificate

For fixed c,d and a fixed pattern outside them, one may build the bipartite graph of all c,d-column pairs compatible with the common table set W and any verified additional deck constraints. If these graphs are forests in every feasible outside pattern, the zero-marginal argument proves uniqueness directly by absence of a cycle. More generally any actual ambiguity forces an alternating closed walk in the table graphs such that the vector sum of increments on the c-steps is zero, and likewise on the d-steps. Such a walk is only necessary: it need not lift to binary column swaps, much less to equality of the full decks.

## Audit and attribution

- The possible confusion graphs can overestimate collisions; this only makes the sufficient criterion harder to satisfy. The proof never restricts a column marginal by an event involving a column absent from that marginal.
- Zero divergence is applied in the bipartite graph of **whole column vectors** after conditioning, not to an arbitrary signed table graph. The table graph is used after a cycle is found, which preserves the alternating step order and the two distinct telescoping identities.
- Affine interpolation in the affinely independent case is harmless: the affine constant cancels in strict comparisons and in increments.
- [Hajdu and Tijdeman, Algebraic aspects of discrete tomography](https://math.unideb.hu/sites/default/files/inline-files/disctom8.pdf) is primary prior art for switching components from zero marginals. [Radcliffe and Scott](https://ora.ox.ac.uk/objects/uuid%3A8555d213-8675-47bb-b0e1-b8de5977c903) give group-action reconstruction context, and [Farhadian](https://arxiv.org/pdf/1704.01454) gives the anchor mechanism used for ordinary-deck transfer. The two-column conditioning and table-separation criterion is the specific checkpoint here. The switching/circulation mechanism itself is classical; exact priority for the graph criterion is unverified.
