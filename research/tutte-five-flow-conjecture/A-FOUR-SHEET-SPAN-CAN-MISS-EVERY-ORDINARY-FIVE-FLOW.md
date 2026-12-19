# A four-sheet span can miss every ordinary five-flow

There is a simple 240-vertex cubic graph of cyclic edge-connectivity five with two decompositions of the same current into four integer sheets. Both use the same factor circuits, marked matching edges, phases and oriented even subgraph. For the first decomposition, **every linear combination over $`\mathbb F_5`$ has a zero, even after adding an independent circulation constant on each factor circuit**. The second decomposition supplies an explicit nowhere-zero five-flow by those operations. The marks form a forest in the factor quotient and their deletion leaves the graph connected.

## The sheets and the cover

Use the Petersen graph. In order, the first five columns are the outgoing edges of its outer pentagon oriented around $`0,1,2,3,4`$. The next five are outgoing edges around the inner pentagon in index order $`0,2,4,1,3`$. The last five are the spokes, oriented from outer to inner in index order $`0,1,2,3,4`$. Mark spoke zero. The four sheet rows, the oriented even current $`g`$, and the common centers on the factor are as follows.

| Row | Outer | Inner | Spokes |
| --- | --- | --- | --- |
| $`f_0`$ | 3,4,3,4,3 | 1,2,3,2,1 | 0,−1,1,−1,1 |
| $`f_1`$ | 3,2,3,2,3 | 3,2,1,2,3 | 0,1,−1,1,−1 |
| $`f_2`$ | 3,2,3,2,3 | 3,2,1,2,3 | 0,1,−1,1,−1 |
| $`f_3`$ | 3,2,1,2,1 | 1,2,3,4,3 | −2,1,1,−1,1 |
| $`g`$ | 1,0,0,0,0 | −1,−1,−1,0,0 | −1,1,0,0,0 |
| Centers | 2,3,2,3,2 | 2,3,2,3,2 | |

The rows conserve as integers. Every factor value is its center plus or minus one. All unmarked spokes carry units, and precisely one sheet is active on the mark. The column totals are $`10+2g`$ on the factor and $`2g`$ on the matching, as required by the four-sheet decomposition. [Four compatible sections and their matching-safe sums](FOUR-COMPATIBLE-SECTIONS-AND-THEIR-MATCHING-SAFE-SUMS.md).

Index 24 copies by permutations $`\pi`$ of the sheet labels $`0,1,2,3`$. Keep each pentagon intact. Spoke $`i`$ runs from the outer site in copy $`\pi`$ to the inner site in copy $`\pi\gamma_i`$, where

```math
 (\gamma_0,\gamma_1,\gamma_2,\gamma_3,\gamma_4)
       = (1,(1\;3),(0\;3),(1\;2),1).
```

In copy $`\pi`$ send base row $`j`$ to global sheet $`\pi(j)`$. Every $`\gamma_i`$ fixes the current vector on its own spoke. Hence these locally permuted rows agree across all five types of spokes, preserving conservation, the one-active-sheet rule and the edge totals. The graph is an ordinary covering of the Petersen graph. On deleting the marks, spoke four still joins the pentagons of each copy and spokes one through three generate all permutations. The 24 marks form a perfect matching on the 48 factor circuits. In fact the quotient has two edge-disjoint spanning trees, with the marks as the unique odd-circuit join of the first. Take any spanning tree on the 24 permutation labels using the three transpositions above. Each of its edges gives two distinct spokes between those copies. Use one such spoke per tree edge together with all marks for the first quotient tree, and the other spokes together with the identity spokes of type four for the second.

## The linear obstruction

Let $`\lambda_0,\ldots,\lambda_3`$ be coefficients and write $`s=\sum_i\lambda_i`$. Every sheet appears alone on a marked spoke, so all coefficients must be nonzero. Across the copies, spoke one realizes every position of the unique negative in a column with three plus signs. Spoke two realizes every pair of negative positions. Nonvanishing on these edges says that no singleton or pair of coefficients sums to $`s/2`$. Taking complements gives the same prohibition on triples. The subset sums of four nonzero elements cover $`\mathbb F_5`$. Starting with $`\{0\}`$, adjoining its translate by the next coefficient increases the size at each step until the whole group is reached. If $`s\ne0`$, the required sum $`s/2`$ would have to occur on a nonempty proper subset. Consequently $`s=0`$, and no pair has opposite values.

There are at most two distinct coefficient values because the four nonzero residues form two opposite pairs. A constant coefficient vector cannot have sum zero. Multiplicities two and two would force the two values to be opposites. Thus three values equal some $`a`$ and the fourth is $`2a`$. Choose a copy where the doubled coefficient occurs on base sheet one. On that inner pentagon the combination equals $`a(2g+f_1)`$, giving $`a(1,0,4,2,3)`$. All five residues occur, so every additive constant on that ring leaves a zero. This eliminates the entire span. Four marked spokes, seven light spokes (four singleton and three complementary pair tests), and one inner pentagon for each of the four remaining projective choices already certify the failure.

For a different decomposition lift each base row without permuting it. Every prescribed datum and every integer column total is identical. Use $`2f_0+f_1+f_2+f_3`$, adding three around each outer ring and two around each inner ring. The resulting base currents are

```math
 (3,2,1,2,1)\qquad(1,2,3,4,3)\qquad(3,1,1,4,1) \pmod 5.
```

Their ordinary lift is nonzero throughout the 360 physical edges.

## Cyclic edge-connectivity and persistence

Contract the 48 pentagons to obtain a 5-regular bipartite multigraph $`Q`$. Its minimum cut has width five, and deleting any two vertices leaves it connected. These finite assertions have an [exact standalone verifier](verify_four_sheet_span_obstruction.py). It constructs the 120 edges by permutation multiplication, sends five integral units from a fixed source to each of the other 47 vertices by residual paths, and checks reachability after all 1,128 two-vertex deletions. The degree gives the matching cut upper bound. Moreover deleting one vertex leaves a graph with minimum cut at least three. A remaining cut of width at most two would give two nonempty shores whose original widths sum to at most $`2\cdot2+5=9`$, contrary to the minimum width five.

A physical cut of width at most four must split a pentagon by the quotient minimum cut. If just one pentagon splits, at most two spokes cross, so all intact rings are on the same side by the one-vertex deletion bound. The opposite shore is acyclic within a proper subset of that pentagon. If two pentagons split, each uses exactly two factor edges. No spoke crosses, and the intact quotient remains connected. A cycle opposite the intact rings must use two spokes joining the two partial pentagon intervals. The only parallel spokes in $`Q`$ are zero and four, between the pentagons of a single copy. Only those two sites can appear in each interval, since every other site has a spoke to an intact ring. On the inner pentagon sites zero and four are nonadjacent, so they cannot form that interval. This rules out every cyclic cut of width at most four. An individual pentagon gives a cyclic cut of width five. The verifier also directly evaluates all 156 projective coefficient vectors on the physical cover. Exactly 152 fail on the matching and the other four fail on a pentagon.

Both the failure for the permuted sheets and the success for the constant sheets persist in every connected finite cover with these data pulled back. A matching zero lifts to matching zeros. Each component above a factor circuit covers that entire circuit, so any five distinct values witnessing failure still occur on each such component even when each gets its own additive constant. The explicit successful flow pulls back edge by edge.
