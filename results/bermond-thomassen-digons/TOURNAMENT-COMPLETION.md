# Bermond–Thomassen: tournament completion with a missing-pair matching charge

**Status: structural partial.** The exact unrestricted conjecture remains open. Direct written self-audit; no independent review, formalization, or priority claim.

Let $`D`$ be a nonempty finite simple loopless digraph. Let $`M`$ be its undirected graph of missing pairs (neither arc is present), and write $`\mu`$ for the matching number of $`M`$. Let $`a(v)`$ be the number of outgoing arcs at $`v`$ whose opposite arc is absent. Let $`F`$ be the undirected graph consisting of all missing pairs and all reciprocal pairs. The following transfer can be applied after keeping aside any collection of $`b`$ disjoint digons: compute every parameter below in the remaining digraph and add the $`b`$ saved digons at the end. If the remaining digraph is empty, only the saved digons are used.

## Completion and error charge

For an integer $`g\ge0`$, put $`r_v=\max(0,g-a(v))`$. An orientation of $`F`$ together with all original one-way arcs is a tournament of minimum out-degree at least $`g`$ if and only if
```math
\sum_{v\in X}r_v\le
\bigl|\{e\in E(F):e\cap X\ne\varnothing\}\bigr|.
```
This must hold for every # Bermond–Thomassen: tournament completion with a missing-pair matching charge

**Status: structural partial.** The exact unrestricted conjecture remains open. Direct written self-audit; no independent review, formalization, or priority claim.

Let $`D`$ be a nonempty finite simple loopless digraph. Let $`M`$ be its undirected graph of missing pairs (neither arc is present), and write $`\mu`$ for the matching number of $`M`$. Let $`a(v)`$ be the number of outgoing arcs at $`v`$ whose opposite arc is absent. Let $`F`$ be the undirected graph consisting of all missing pairs and all reciprocal pairs. The following transfer can be applied after keeping aside any collection of $`b`$ disjoint digons: compute every parameter below in the remaining digraph and add the $`b`$ saved digons at the end. If the remaining digraph is empty, only the saved digons are used.

## Completion and error charge

For an integer $`g\ge0`$, put $`r_v=\max(0,g-a(v))`$. An orientation of $`F`$ together with all original one-way arcs is a tournament of minimum out-degree at least $`g`$ if and only if
```math
\sum_{v\in X}r_v\le
\bigl|\{e\in E(F):e\cap X\ne\varnothing\}\bigr|.
```
X\subseteq V(D)`$. Indeed, make $`r_v`$ identical demands for edges incident with $`v`$, one per further outgoing arc needed. A matching from all demands to distinct edges exists by Hall: for a subset of demand copies, its adjacency set is exactly the set of edges touching the vertices represented by at least one copy, and its size requirement is strongest when all copies at those vertices are selected. Orient matched edges away from their assigned vertex and all other edges arbitrarily. Conversely every completing orientation assigns distinct witnessing edges to the demands.

Suppose every tournament of minimum out-degree $`g`$ has $`t`$ disjoint directed triangles. From any such packing in the completion, remove triangles containing an artificially added arc (an arc on a missing pair, not a selected direction on an original reciprocal pair). Choose one missing pair per removed triangle. Those pairs are a matching in $`M`$, so at most $`\mu`$ triangles were removed. The original digraph therefore has at least $`t-\mu`$ disjoint directed triangles, in addition to the saved digons if used. In particular, no estimate on the total number or maximum degree of the missing pairs is needed in the error term.

The stated Hall conditions are optional to check algorithmically: by adding a dummy vertex per connected component and joining it to the odd-degree vertices, orient an Euler tour in each augmented component and then discard the dummy edges. This gives an orientation of $`F`$ with out-degree at least $`\lfloor d_F(v)/2\rfloor`$ at each vertex. Thus $`g=\min_v(a(v)+\lfloor d_F(v)/2\rfloor)`$ is always attainable, but the Hall criterion can certify a higher value.

## Exact original out-degree threshold in a robust class

Fix $`\varepsilon\in(0,1/3)`$. For all sufficiently large $`k`$ (depending only on $`\varepsilon`$), an **oriented** graph with minimum out-degree at least $`2k-1`$ and $`\mu\le(1/3-\varepsilon)k`$ has $`k`$ disjoint directed triangles. In fact, completing cannot decrease any original out-degree in an oriented graph. Choose a constant $`\alpha>3/2`$ with $`\alpha(4/3-\varepsilon)<2`$. For large $`k`$ the completion satisfies $`\delta^+\ge 2k-1\ge\alpha(k+\mu)`$; the tournament theorem produces $`k+\mu`$ disjoint triangles. Removing the at most $`\mu`$ affected triangles proves the conclusion.

More generally, at the exact original threshold, delete any $`b`$ disjoint digons with $`b<k`$. The residual minimum out-degree remains at least $`2(k-b)-1`$. If the residual is oriented, the preceding result applies with $`k-b`$ and its own missing-pair matching number, and the saved digons complete the packing. In particular this can be tested after a maximal digon packing, or with an arbitrary digon packing and the Hall condition instead of requiring an oriented residual. This is a sufficient test and does not assert that a good initial packing is always available.

For example, a graph of missing pairs with a vertex cover of size at most $`(1/3-\varepsilon)k`$ meets the matching bound even if it has quadratically many missing pairs. Equally, a graph of missing pairs can have small matching number without being sparse; this conclusion is not a small edit-distance-to-a-tournament statement.

## Scope and attribution

The tournament inputs are [Bang-Jensen, Bessy and Thomassé, Theorems 1.2 and 1.3](https://www.lirmm.fr/~bessy/publis/bt.pdf): respectively exact at $`2t-1`$ and asymptotic at any fixed factor greater than $`3/2`$. Hall and the balanced orientation argument are standard. A bounded prior-art search did not establish priority for the exact matching-charge transfer and stated robustness range. The argument gives no bound on the missing-pair matching number in arbitrary oriented counterexamples, and the constant $`1/3`$ is not claimed to be sharp. [The 2026 general asymptotic result](https://arxiv.org/abs/2610.11517v1) instead permits an additive degree error in all digraphs.
