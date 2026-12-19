# Kelly–Ulam: orbit-resolved weights and column confusion

**2026-12-14 | Status:** Partial reconstruction criterion. Written self-audit, no independent review or priority claim. Unrestricted Kelly–Ulam remains open.

## Recoverable weight labels

Use the two-sided extraction in [TWO-SIDED-SKELETON-MARGINS.md](TWO-SIDED-SKELETON-MARGINS.md). There are aligned one-row records for every row in B and a nonempty set C of liftable columns, so the deck gives the orbit-averaged marginal deleting each c in C. Let A act on B x R through the erased skeleton. Partition B x R into masks D, each individually preserved by A. The finest such partition is the partition into A-orbits of pairs. For a binary cross array x define its labelled table

    w_(b,D)(x) = sum of x_(b,u) over u such that (b,u) is in D.

These labels refine cross-row degrees, which use one mask. From the row records the full total T_D in every mask is known: sum its surviving counts and divide by |B|-1. Counts on the records are valid despite their A-orbit ambiguity because D is invariant. Given the labelled array outside any one row, the complete table is recovered by filling the missing row's entry in mask D with T_D minus the visible total in D. Thus the orbit distribution of w(x), and in particular its support W, is deck-visible using the proper-row marginals. The rows are labelled in a fixed model of the skeleton, not in the unknown reconstruction. W is a single A-orbit of tables.

## Column-confusion criterion

For c in C and row b write D(b,c) for the mask of the omitted position. Form a graph J_c on W: join distinct w,w' if for every b their differences vanish outside D(b,c), and the remaining difference belongs to {-1,0,1}. This can include infeasible collisions, but includes **every possible** collision of tables under deletion of column c. The omitted entry in each row affects exactly that one component and is a bit.

**If some J_c has even one isolated table, the graph is reconstructible.** In particular this holds if restricting tables to masks not meeting column c uniquely identifies one table in W. It is not necessary for every table to be isolated.

Proof: suppose two distinct candidate array orbits on the same skeleton give the same deck. Let f be the difference of the uniform measures on their labelled arrays. Their supports are disjoint and each has weight-table support W, so f has a nonzero point over every w in W. The opposite-side packet gives zero c-marginal of f. If w is isolated in J_c, no projected point from a different table can agree with one from its slice. Within that slice, deletion of c is injective: the known mask value w_(b,D(b,c)) minus its observed residual value is the missing bit in that row. Thus every nonzero point over the isolated table survives with its nonzero weight in the projection, a contradiction.

The test only needs a single isolated table. Splitting into components of one J_c preserves that column's marginal constraints, but may destroy another column's, so no unrestricted refinement by intersecting the component partitions is assumed.

## Independent row-only consequence

Every slice of f with fixed table w has zero one-row marginals. Fixing the other rows in such a marginal forces the missing component for each mask by its common total T_D; a fiber cannot contain differing tables. A nonzero slice therefore has support at least 2^m, where m=|B|, by the zero-marginal lemma of [ROW-PARITY-BOUNDARY.md](ROW-PARITY-BOUNDARY.md). All |W| slices are nonzero for distinct orbits, and the total support is at most 2|A|. Consequently **|A| < |W| 2^(m-1)** already certifies reconstruction without the opposite packet. Here W is the refined table orbit, which can be larger than the scalar row-sum orbit.

## An all-orders separation from the scalar-gap test

Let H be a monochromatic cycle of even length m>=6 and let B=H. Let R be independent with m red vertices and a singleton blue vertex c, using two colors disjoint from H. On the successive cycle rows assign red neighbor counts alternating 0 and 2, choosing the red neighbors arbitrarily subject to those counts. Add blue edges to every red-zero row and to no other row. The erased skeleton has effective group order 2m times m!, above both preceding global symmetry thresholds. The H cards lift because a path's endpoints identify the deleted cycle neighbors; deleting the singleton blue column also lifts in S.

The scalar row totals alternate 1 and 2. A one-step rotation yields a distinct scalar weight table differing by one in every position, so the older coordinate-gap criterion does not apply. With the invariant masks B by red and B by blue, the red coordinates alternate 0 and 2; the red table identifies the whole table in W, as the blue component is determined by the corresponding red component. Since deleting the blue column cannot change the red weights, every weight table is isolated in J_c. This certifies the graph even with repeated red neighborhoods. It only compares these certificates; other reconstruction methods may of course apply.

## Audit and attribution

- The masks need not be products of row and column classes; each can meet a fixed column in some rows and not others. The possible change is checked using the mask of each individual omitted position.
- The row-only bound uses no assumption of uniform point masses *between* competing orbits. It uses nonzero slices, equal mask totals, and the support size bound. The column criterion uses exact array marginals and not just their weight histograms.
- [Farhadian's anchor method](https://arxiv.org/pdf/1704.01454) provides the usual ordinary-deck transfer by taking the named colors from a unique asymmetric anchor. [Automorphism groups of a graph and a vertex-deleted subgraph](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v17i1r134/pdf) concerns the general relation between card and parent symmetries. [Tsoukalas et al.](https://arxiv.org/html/2605.22763v2) consider a distinct bipartite incidence-deletion setting with distinguished types. Invariant counting and support arguments have classical precedents; exact priority for this mask criterion is unverified.
