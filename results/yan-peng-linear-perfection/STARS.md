# Completing the reserved pairs and stars

[Spanning lemma and notation](NEAR.md) · [Local estimates](PLACEMENT.md) · [Core](CORE.md)

We describe two uses of the weighted estimate in [Section 1 of the local estimates](PLACEMENT.md). In each use there are $`o(t)`$ independent variables, each specifying a block of at most $`r`$ new assignments. We prohibit collisions and new fully placed forbidden edges. For each still free position we bound its load $`D_v`$. We give details since the two uses randomize opposite sides of the map.

## 1. Reserved edges

Condition on a core placement satisfying [the core conclusions](CORE.md), with its bound $`a`$ still to be chosen. The reserved pattern edges are $`o(t)`$ in number because each core color has only boundedly many difficult partners. Their remaining positions are disjoint. Each edge has at least $`\kappa t^{r-2}`$ ordered host completions, by the pair hypothesis, since both placed colors are nonleaves. Avoid all core colors and all leaves. This costs $`o(t^{r-2})`$ completions per pair. Independently for each reserved edge take a uniform remaining legal completion. The probability of any prescribed $`j\ge1`$ colors at specified positions of one block is at most $`(K_4/t)^j`$, where $`K_4=\max(1,2/\kappa)`$.

Forbid collisions between blocks, at cost $`o(1)`$ per variable. Ignore the reserved edges themselves from the following tests. Every other edge contains at most one position from each block by linearity. For an edge $`e`$ with old colors $`T_e`$ and $`j\ge1`$ newly placed positions, the expected value of $`p(T_e,\text{new colors})`$ is at most

```math
K_4^j p(T_e)
```

by the completion identity. On newly completed edges forbid positive value, a zero-one test. For every remaining position $`v`$ on a changed but unfinished edge use the same value as a weighted record in its bin, one event per possible tuple of new colors with positive value. Each record uses only the corresponding blocks. The expected weight at $`v`$ is at most $`K_4^r a`$. The expected weight through a variable, including the newly completed tests counted with unit weight, is at most $`r^2 K_4^r a`$, by summing the old $`D_u`$ at the at most $`r`$ positions of the block, with at most $`r`$ bins per edge. In any bin a given variable can occur in at most $`r`$ realized records since each block position occurs on at most one edge with the bin position.

For any prescribed $`b>0`$, take $`a<b/2`$ sufficiently small in terms of $`b,r,\kappa`$. The first regime of the weighted estimate bounds all changed loads by $`b/2`$ while avoiding the hard exclusions, whose cost includes at most a factor $`2^r`$ on the unit tests. Unchanged edges contribute at most $`a`$. Thus $`D_v\le b`$ at all remaining positions.

Now take the random core and, given its outcome, these random completions conditioned on avoidance. The probability of $`j`$ prescribed assignments for the combined map is at most $`(K/t)^j`$ with $`K=\max(K_1,2K_4)`$. Indeed core colors and other colors distinguish the two kinds of assignments. The conditional probability bound for the second kind is uniform given the first map, including the locations of all reserved positions. A specification using $`i`$ new assignments mentions at most $`i`$ independent blocks, even if some are in the same reserved edge.

By [Section 2 of the moment estimates](PLACEMENT.md), fix such a map $`f`$ satisfying its bound (2) for the chosen $`\lambda`$. In particular $`B_y(f)\le H\lambda`$ for every remaining color, including every leaf.

## 2. Planting the stars

Each star center has its position of degree at least $`\rho t`$. For each designated edge, choose independently and uniformly a pattern edge through its center position whose other positions are all free. There are at least $`\rho t/2`$ choices by linearity. Place its leaves on the other positions using a uniform bijection. This block variable gives any particular leaf any particular position with probability at most $`K'/t`$ for $`K'=2/\rho`$. Forbid collisions between blocks at cost $`o(1)`$ per variable.

In the absence of collisions all planted edges are valid. Any other pattern edge contains at most one leaf from each block. For an edge $`e`$ choose a nonempty subset of its free positions and an assignment to these of $`j`$ leaves from different blocks. The record event is that the specified assignments occur. Give it weight $`p(T_e,\text{these leaves})`$, omitting zero weight. If the subset fills the edge and the weight is positive, forbid the event outright. Otherwise enter it in the bin of each free position of the edge **outside** the subset. We count partial specifications even when further leaves might occur on the same edge.

For each edge, summing over assignments and subsets gives expected weight at most $`(1+K')^r p(T_e)`$ per bin. Thus the expected weight per bin is at most $`(1+K')^r b`$. To count through a given block, mark one of its leaves $`y`$ in the assignment and fix its place in the subset. The remaining sums give at most

```math
\frac{K'}{t}(1+K')^r p(T_e,y)
```

per choice of that place before multiplying by the number of bins. Hence total expected weight through the block including hard tests is at most $`r^3 K'(1+K')^r H\lambda`$. After avoiding collisions, any variable occurs in at most $`r2^r`$ realized records per bin. Indeed each of its placements in a recorded subset determines an edge with the bin position, and the subset can be chosen in at most $`2^r`$ ways on that edge.

Take $`b<\epsilon/2`$ sufficiently small in terms of $`r,\rho,\epsilon`$, then take $`\lambda`$ sufficiently small after $`H`$ is fixed. The first regime of the weighted estimate gives avoidance with total weight at most $`\epsilon/2`$ in each bin. New fully placed edges outside the planted ones are therefore valid and every remaining $`D_v`$ is at most $`\epsilon`$, counting unchanged edges as well.

For the remaining colors use [Section 3 of the moment estimates](PLACEMENT.md). Its restriction to edges meeting each new group at most once covers all unfinished edges, by linearity. We obtain $`B_y\le H'\lambda`$ simultaneously with positive probability. We chose $`\lambda`$ also to have $`H'\lambda\le\epsilon`$. The constants $`H,H'`$ depend only on the preceding parameters. [The permutation step](NEAR.md#construction) now applies, proving the spanning lemma. $`\square`$
