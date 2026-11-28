# Transversal switches in high-girth quotients

The [reserve-cycle obstruction](RESERVE-CYCLE-OBSTRUCTION.md) forbids bounded-block switches in some matching-colored quotients. For a designated initial color pair, an arbitrarily strong obstruction can coexist with one reserve switch that merges **all** the blocks. The construction below also gives an exact density transfer from any cycle in a smaller graph.

## Fiber construction with a preserved transversal

Let $`F`$ be a finite connected simple $`r`$-regular bipartite graph of girth at least $`g\ge4`$ with a perfect matching coloring. Build a connected simple bipartite $`(r+2)`$-regular graph $`K`$ partitioned into blocks $`B_v`$ indexed by $`v\in V(F)`$. For a sufficiently large integer $`t`$, the following can hold simultaneously:

- Each block is an induced cycle of length $`2t`$ with two new alternating colors, the initial pair.
- For each edge $`vw`$ of $`F`$, its reserve color joins the two blocks by a perfect matching between their $`2t`$ vertices, reversing the local bipartitions. These are all inter-block edges.
- Chosen representatives $`b_v\in B_v`$ induce a copy of $`F`$ which respects the reserve colors, and $`K`$ has girth at least $`g`$.

Start with the disjoint rims and choose $`b_v`$ on the local shore indexed by the shore of $`v`$ in $`F`$. Plant every edge $`b_vb_w`$ for $`vw\in E(F)`$. The planted graph has girth at least $`g`$: the transversal copy of $`F`$ meets each otherwise disjoint rim at just one vertex, so every simple cycle stays in one of the rims or in the transversal.

Complete the matchings separately for each interface and each direction of local shore reversal. In one submatching the eligible endpoint sets are the $`t`$ vertices on a fixed shore of $`B_v`$ and the $`t`$ on the opposite shore of $`B_w`$. The current maximum degree in the whole graph never exceeds $`r+2`$. Let $`T`$ bound a radius-$`g`$ ball at that degree, and take $`t>3T+1`$. Add a distant unmatched pair when one exists. If there is no such pair and unmatched vertices remain, each endpoint set has at most $`T`$ unmatched vertices, so there are more than $`2T+1`$ matching edges in the current submatching. For any unmatched opposite pair $`a,b`$, find an edge $`a'b'`$ avoiding both radius-$`g`$ balls and the at most one protected representative edge. Replace it by $`ab',a'b`$. This respects the interface and the required shores.

A cycle of length less than $`g`$ containing one new edge would need a long old path between its distant ends. A cycle containing both would either need an old path crossing between the distant regions, or an old path from $`a'`$ to $`b'`$ after their edge was deleted. The latter path has length at least $`g-1`$ by the previous girth bound. So each augmentation preserves girth and increases the submatching size. The protected edges survive. At the end the two rim colors and each original color of $`F`$ are perfect matchings of $`K`$, giving all claims. This is a fiber-prescribed version of the elementary matching augmentation in [quotient chord transfer](QUOTIENT-CHORD-TRANSFER.md).

Dropping the two rim colors, the projection $`B_v\mapsto v`$ is a graph covering: at every vertex there is exactly one reserve edge over each incident edge of $`F`$. A simple reserve cycle projects to a non-backtracking closed walk and therefore visits at least $`g`$ blocks. In fact, the minimum number of blocks met by any reserve cycle is exactly the girth of $`F`$, since the preserved transversal realizes its shortest cycle. This asserts the obstruction for the designated initial pair; it does not require the same obstruction for other pairs.

## A single large switch and its exact density

Take a bipartite seed $`H`$ with a spanning rim on $`h`$ vertices and $`k_H=e(H)-h`$ chords. Assign the two initial colors of $`K`$ to the ends of one rim edge. If a cycle $`W`$ of $`F`$ alternates between two matching colors, assign those two colors to the ends of a disjoint rim edge of $`H`$. Let $`U=V(W)`$.

First lift the initial two-color rim of each $`B_v`$ with $`v\in U`$ through the seed, obtaining a full-support cycle on that block. Then take the switch along the representative cycle over $`W`$. It visits each of these block cycles exactly once, so the [switch return map](INTERLACED-SWITCH-BRIDGES.md) is one circuit. It spans all seed vertices in the blocks indexed by $`U`$. The support has $`2t|U|`$ copies of $`H`$ and its quotient edge count is exactly $`2t(|U|+e(F[U]))`$: the rims contribute $`2t`$ edges per block, and each macro edge contributes a whole $`2t`$-edge matching. Hence the resulting chord fraction is
```math
\frac{k_H+1+e(F[U])/|U|}{h}.
```
Each individual block's chord fraction is only $`(k_H+1)/h`$. The improvement comes from retaining the entire inter-block matching for every edge of $`F[U]`$, not just the representative edges used for routing.

## Arbitrary girth and a spanning witness in the same family

For a chordless even seed rim, choose $`h\ge\max\{4,g\}`$ and $`d\ge4`$. Take $`r=h(d-2)-2`$. There exists a bipartite $`r`$-regular graph $`F`$ of arbitrary girth with a Hamilton cycle whose alternating halves are two matching colors. For example, start from a long even Hamilton rim and apply the [matching augmentation](QUOTIENT-CHORD-TRANSFER.md) to add $`r-2`$ disjoint perfect matchings; closely related existence results appear in [Graphs and hypergraphs of prescribed girth and degrees](https://www.sciencedirect.com/science/article/pii/S0012365X2500487X). Assign in total $`d-2`$ quotient colors to each seed vertex, honoring the two disjoint prescribed port pairs. Then the completed host is $`d`$-regular and of girth at least $`g`$ by the [copy construction](REGULAR-NO-SHORT-EARS.md).

Use the Hamilton cycle of $`F`$ as $`W`$. The large switch spans every block, yielding a Hamilton cycle with chord fraction $`d/2-1\ge1`$. No reserve cycle visits fewer than $`g`$ blocks, and all initial block cycles have chord fraction $`1/h`$. In particular one can make the local density as small and the minimum reserve block count as large as desired while still having a spanning witness.

This is a constructive separation of the bounded-block obstruction from the existence of a chord-dense cycle. It does not prove such a transversal exists in an arbitrary quotient, nor does it resolve [Erdős #642](https://www.erdosproblems.com/642).
