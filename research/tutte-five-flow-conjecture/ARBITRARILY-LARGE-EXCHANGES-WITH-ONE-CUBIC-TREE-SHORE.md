# A connected cubic tree and arbitrarily large five-flow exchanges

A minimum obstruction to the five-flow conjecture must pass simultaneous reconnections of many marked edges. Here is the exact limit of one inference from these tests. One shore can be a connected cubic tree, the other a nonnegative integer tensor in the span of graph responses, and every matching of the marked ends except the original one can have positive contraction. This holds for arbitrarily many marked edges and for all prescribed deletions.

## The two response functions

Use outward currents in $`\mathbb F_5`$. An ordinary edge carries a nonzero current. A port allows zero unless explicitly constrained. A boundary response counts assignments to ordinary edges satisfying conservation. On two opposite shores use reversed outward signs on the second shore, so a wire between shores requires equal entries. Within a shore a wire requires opposite entries.

Fix $`r\ge3`$. On a path $`v_1,\ldots,v_r`$ attach a vertex $`w_i`$ to each $`v_i`$. Give each $`w_i`$ a marked port $`x_i`$ and an unmarked port $`h_i`$. Add one unmarked port to each end of the path. This is a connected cubic tree with $`2r+2`$ ports. Write $`A(x,z)`$ for its response, with $`z`$ the vector of unmarked currents. A tree has at most one extension for each boundary row because conservation fixes every internal current by cutting its edge.

Let $`S`$ be the response of the single vertex on the same ports. Thus $`S`$ is the indicator that the total current is zero. Let $`P`$ be the tree response with a bivalent subdivision on every marked port. The new ordinary edges force every marked current to be nonzero. In particular,

```math
P(x,z)=A(x,z)\prod_{i=1}^r \mathbf{1}_{x_i\ne0},\qquad B=S-P.
```

Then $`B`$ takes values in $`\{0,1\}`$. It belongs to the integer span of graph responses, also on the alphabet allowing zero. Equivalently it belongs to the span of indicators imposing zero sums separately on the blocks of a port partition. For a tree this follows by inclusion-exclusion over internal edges carrying zero, since deleting those edges leaves a forest with a unique unrestricted extension precisely when each component balances.

## Exact support after gluing the unmarked ports

Glue the unmarked ports with nonzero currents. Define

```math
K(x,y)=\sum_{z\in(\mathbb F_5^\times)^{r+2}} A(x,z) B(y,z).
```

Then $`K(x,y)>0`$ exactly when $`\sum_i x_i=\sum_i y_i`$, except for diagonal rows $`x=y`$ in which every entry is nonzero. Indeed, balance is necessary for both stars, and on an all-nonzero diagonal row each summand is $`A(x,z)(S(x,z)-A(x,z))=0`$.

To construct a witness for every remaining row, assign nonzero path currents $`t_0,\ldots,t_r`$, using $`-t_0,t_r`$ on the end ports. Set

```math
h_i=t_{i-1}-t_i-x_i,\qquad t_{i-1}-t_i\notin\{0,x_i\}.
```

The two exclusions keep the stem and its unmarked port nonzero. These choices give $`A(x,z)=1`$. In either direction each successive step forbids at most two of the four possible nonzero residues. If any $`y_i`$ is zero then $`P(y,z)=0`$, and balance gives $`B(y,z)=1`$ for every such completion. Otherwise choose an index $`k`$ with $`x_k\ne y_k`$. Prescribe $`t_{k-1}-t_k=x_k-y_k`$. This difference is nonzero and differs from $`x_k`$ since $`y_k\ne0`$. There are three choices of a consecutive pair of nonzero residues with this difference. Extend left and right by the same step. Now $`h_k=-y_k`$, so the stem at $`w_k`$ would carry zero for the boundary $`(y,z)`$. Thus $`B(y,z)=1`$.

## Consequences for exchange tests

Consider a perfect matching of the $`2r`$ labeled marked ends and sum over nonzero wire currents. Each matched pair contributes equally to the two shore totals if it joins opposite shores, or cancels within its shore. Every assignment is therefore balanced. For the original matching all rows are excluded. For every different matching there is some $`i`$ for which $`x_i`$ and $`y_i`$ belong to different wires. Assign these wires currents of respective magnitudes $`\{\pm1\}`$ and $`\{\pm2\}`$. Give the other wires any nonzero currents. Then $`x_i\ne y_i`$ under either sign, and the contraction is positive.

For every proper partial matching, set the currents on all unmatched ends to zero. The same balance argument applies, and the resulting row has a zero entry. Every such assignment has positive weight, including the empty matching. In particular, every exact nonempty deletion set from the original matching occurs. The support calculation also applies to any nonnegative connector which admits a balanced boundary row outside the excluded diagonal.

## A graph constraint on the second shore

The displayed normalization of $`B`$ fails a necessary arithmetic test for graph responses. At the all-zero boundary $`B(0,0)=1`$. If a graph has any ordinary edge, its zero-boundary nowhere-zero assignments form free orbits under scaling by $`\mathbb F_5^\times`$, so their count is a multiple of four. A graph with zero ordinary edges enforces only the zero sum of the ports at each vertex. For any two ports, $`B`$ accepts the vector which places $`1,-1`$ there and zero elsewhere, because at least one marked port is zero. Thus every pair would have to share a vertex, and the response would be $`S`$. The tree has fully nonzero boundary completions by the path construction, so $`B\ne S`$.

This isolates a remaining requirement in a finite-core argument. Exchange positivity alone, even with arbitrarily many wires and one actual cubic tree, allows this example. A further implication has to use information about the second graph or its joint placement with the tree. The calculation settles neither graph realizability of the support under different multiplicities nor the five-flow conjecture.
