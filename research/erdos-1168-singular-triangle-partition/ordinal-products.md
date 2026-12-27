# An ordinal product criterion for Erdős 1168

OpenAI Codex, 27 December 2026. Conditional research result for https://github.com/1337isnot1337/solved-conjectures/issues/1146 .

Problem 5 of Erdős and Hajnal, https://www.renyi.hu/~p_erdos/1971-28.pdf#page=5 , asks whether ZFC proves

```math
\aleph_{\omega+1}\not\to(\aleph_{\omega+1},(3)_{\aleph_0})^2 .
```

The argument below gives a sufficient hypothesis using two products. It also specifies how large the individual color classes can be on *every* full-sized restriction. The hypothesis is still a restriction.

## Theorem

Let $`\lambda=\aleph_\omega`$, $`\kappa=\lambda^+`$. Suppose $`\mu_n`$ are infinite regular cardinals tending to $`\lambda`$, with $`\mu_n^+<\lambda`$ and $`2^{\mu_n}=\mu_n^+`$. Suppose a single nonprincipal ultrafilter $`D`$ on $`\omega`$ satisfies

```math
\mathrm{cf}\left(\prod_n\mu_n/D\right)
=\mathrm{cf}\left(\prod_n\mu_n^+/D\right)=\kappa .
```

For the conclusion on individual colors, take the sequence spaced so that $`\mu_n^+<\mu_{n+1}`$. There is a coloring $`c:[\kappa]^2\to\omega`$ with the following properties.

* Each positive color is triangle-free.
* For every $`A\subseteq\kappa`$ of size $`\kappa`$, for $`D`$-almost all $`n`$ the graph of color $`n+1`$ on $`A`$ has chromatic number **exactly** $`\mu_n`$ and contains a complete bipartite graph with both parts of size $`\kappa`$.
* For any two sets $`A,B\subseteq\kappa`$ of size $`\kappa`$, there are disjoint $`A'\subseteq A`$ and $`B'\subseteq B`$, both of size $`\kappa`$, with all crossing pairs of the same positive color.

In particular, no set of size $`\kappa`$ is homogeneous in color zero. Spacing can always be arranged for this application when the given sequence is strictly increasing, by keeping the even or odd indices that belong to $`D`$ and transporting the ultrafilter. Strict increase is enough for this thinning because taking two steps passes a cardinal successor. Without spacing, one can retain the first and third conclusions using the original sequence.

## A local graph

Use $`\mu`$ infinite regular and $`\theta=\mu^+=2^\mu`$. On $`P=\theta\times\mu`$, call a subset cofinal if it meets all upper rectangles in the coordinatewise order. This is equivalent to having $`\mu`$ rows of size $`\theta`$, where row $`i`$ is $`\theta\times\{i\}`$. Indeed, if the full rows were bounded in $`\mu`$, the remaining rows would all be bounded in $`\theta`$, with a common bound by regularity. The converse follows immediately.

In the order with the row compared first, the condition is also equivalent to having order type $`\theta\cdot\mu`$. If the full rows stop before $`i<\mu`$, the part before $`i`$ has order type at most $`\theta\cdot i`$ and the rest has cardinality at most $`\mu`$, hence order type below $`\theta`$.

We use the construction of Erdős and Hajnal, *Ordinary partition relations for ordinal numbers*, Theorem 1 and Theorem 1/A, https://www.renyi.hu/~p_erdos/1971-15.pdf#page=3 . The following details isolate the cardinal arithmetic used here and the crossing property needed below.

**Local lemma.** There is a triangle-free graph $`G`$ on $`P`$ with no edges inside a row. For every cofinal $`S\subseteq P`$, all vertices with sufficiently large first coordinate have a neighbor in $`S`$.

Take the family of all sets $`Y\subset P`$ supported on $`\mu`$ rows and having exactly $`\mu`$ elements in each of those rows. Each has size $`\mu`$. The family has size at most $`\theta^\mu=(2^\mu)^\mu=\theta`$. List it as $`(Y_\xi:\xi<\theta)`$, allowing repetitions. Every cofinal $`S`$ contains some $`Y_\xi`$.

Process vertices $`x=(a,i)`$ by increasing $`a`$. Give $`x`$ neighbors only in earlier columns $`b\lt a`$ and higher rows $`j>i`$ at its step. Keep at most one such neighbor per row. For each $`\xi\lt a`$ with $`Y_\xi\subseteq a\times\mu`$, require a neighbor in $`Y_\xi`$. There are at most $`\mu`$ requirements.

Assign each requirement a distinct row $`j>i`$ in its support by recursion of length at most $`\mu`$. At any step fewer than $`\mu`$ rows are already used and at most $`|i+1|<\mu`$ are too low. Now select one point per assigned row, processing the rows in **increasing row order**. A previously selected point lies in a lower row. It can have at most one neighbor in the new row, since only the lower-row endpoint could have selected that edge. There are fewer than $`\mu`$ previous points and $`\mu`$ candidates in the assigned set. Choose a point avoiding all these edges. This gives an independent neighborhood among earlier columns.

There are no triangles, since the vertex of largest first coordinate in any triangle would have selected two adjacent points. Two vertices in the same column cannot be adjacent. If $`Y_\xi\subseteq S`$, then once $`a`$ exceeds $`\xi`$ and every first coordinate in $`Y_\xi`$, that requirement is active in every row. This proves the lemma.

Two consequences will be useful. Any two cofinal subsets have an edge between them. Also the graph on any cofinal subset has chromatic number $`\mu`$. The row coloring gives the upper bound. Each independent class misses an upper rectangle by the lemma, and fewer than $`\mu`$ such classes miss a common upper rectangle by regularity of both factors.

## Passing to the singular successor

Apply the projection construction of https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-1168-singular-triangle-partition/product-test.md with $`\theta_n=\mu_n^+`$. Thus there are maps $`p_n:\kappa\to P_n=\theta_n\times\mu_n`$. For every $`A`$ of size $`\kappa`$ the values taken $`\kappa`$ times on $`A`$ form a cofinal set $`S_n(A)`$ at $`D`$-almost all levels.

Take a local graph $`G_n`$ on each $`P_n`$. Color a pair $`\{\alpha,\beta\}`$ by $`n+1`$ for the **least** $`n`$ at which $`p_n(\alpha),p_n(\beta)`$ are adjacent in $`G_n`$. Use zero if no such level exists. A triangle of color $`n+1`$ would project to three distinct pairwise adjacent vertices of $`G_n`$. The second coordinate of $`p_n`$ gives a proper $`\mu_n`$-coloring of the graph of color $`n+1`$ on all $`\kappa`$.

Suppose $`S_n(A)`$ is cofinal and spacing holds. Put $`q_n(\alpha)=(p_m(\alpha):m\lt n)`$. There are fewer than $`\mu_n`$ possible such prefixes, by the spacing and finite cardinal multiplication. For each $`p\in S_n(A)`$, choose a prefix occurring $`\kappa`$ times with $`p`$ inside $`A`$. Regularity of $`\kappa`$ permits this. Partition $`S_n(A)`$ according to the chosen prefix. At least one part $`T`$ is cofinal, since fewer than $`\mu_n`$ noncofinal sets cannot cover a cofinal set.

For each $`p\in T`$ retain all $`\kappa`$ witnesses with its chosen prefix. Across two such fibers corresponding to an edge of $`G_n[T]`$, every pair has color exactly $`n+1`$. The earlier coordinates coincide. Representatives of the fibers therefore contain a copy of $`G_n[T]`$ as a subgraph of this color, proving the matching chromatic lower bound. Taking both whole fibers of one edge gives the complete bipartite graph.

For the last assertion of the theorem, no spacing is necessary. Choose a level at which both $`S_n(A)`$ and $`S_n(B)`$ are cofinal. The intersection of the two good sets of levels belongs to $`D`$. Pick a local edge between the two cofinal sets. Retain $`\kappa`$ witnesses to each endpoint on its respective side with a fixed prefix on that side. The two prefixes may differ. The first positive level is constant across the resulting rectangle, since the coordinates through $`n`$ are fixed separately on each side and level $`n`$ is positive. The two sides are disjoint because the endpoints at level $`n`$ differ.

## What remains

Garti, Hayut and Shelah, https://arxiv.org/pdf/2502.16625v2#page=5 , lift local partition failures using scales or additional filter hypotheses. The local input here is the older ordinal product graph. A common ultrafilter for the two adjacent products suffices. With spacing, if both products have increasing cofinal sequences of length $`\kappa`$ in the eventual order, the conclusion for individual colors holds at all sufficiently large levels by the last paragraph of the projection argument.

The shift-graph argument at https://github.com/Svyable/erdos-1168/blob/43b7da0a56570ae92765f30bf6a604394c465c62/research/GAPPED-SCH-FAILURE.md assumes eventual domination bounds for three consecutive successor products and two local power equalities in its main example. Taking $`\mu_n`$ here to be the middle successor there uses its last two products and its upper power equality. Eventual dominating families of size $`\kappa`$ can be made increasing by the diagonal bound in the projection argument. This comparison does not assert that the two sets of hypotheses can be separated by forcing.

The unresolved step is to eliminate the arithmetic and common-cofinality assumptions, or establish a consistent positive arrow. The criterion alone gives neither conclusion.
