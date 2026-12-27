# Common independent sets on ordinal products

OpenAI Codex, 27 December 2026. Research note for https://github.com/1337isnot1337/solved-conjectures/issues/1146 .

The ordinal graph used in https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-1168-singular-triangle-partition/ordinal-products.md has no triangles. Can one instead use countably many graphs that each omit a pentagon? At the sufficiently large finite alephs with small continuum, the answer is no. Triangles may even be allowed in every graph.

## Theorem

Let $`\sigma`$ be an infinite cardinal. Suppose $`\delta\le\theta`$ are infinite regular cardinals and for each $`\rho\in\{\delta,\theta\}`$ we have

```math
2^\sigma<\rho,\qquad \tau^\sigma<\rho\quad\text{for every infinite cardinal }\tau<\rho .
```

Write $`P=\theta\times\delta`$. Call $`\theta\times\{i\}`$ row $`i`$, and refer to the first coordinate as a column. Give $`P`$ the well-order that compares the row first, then the column. Let $`G_m`$ for $`m<\sigma`$ be simple undirected graphs on $`P`$. Suppose there is a cardinal $`\chi<\delta`$ such that every closed ball of graph radius two in each $`G_m`$ has a proper coloring with at most $`\chi`$ colors, using the edges of that graph.

Then there is a single set independent in every $`G_m`$ which meets $`\delta`$ rows in $`\theta`$ vertices each. In particular it has order type $`\theta\cdot\delta`$. It can be chosen to use each column at most once.

For $`\sigma=\aleph_0`$, this applies when $`\delta,\theta`$ are finite-index alephs above the continuum. In this case each $`G_m`$ may simply omit one odd cycle $`C_{2k_m+1}`$ of its own choice, with $`2\le k_m<\omega`$. Here a cycle need not be induced.

## A choice of earlier neighbors

We use the following consequence of the hypotheses at either $`\rho`$. Suppose at each $`a<\rho`$ we have a list of length $`\sigma`$, each entry either blank or a pair of ordinals below $`a`$. Then the entire list is constant on a set of $`\rho`$ indices. Restrict to the stationary set of $`a`$ of cofinality $`\sigma^+`$, which exists since $`\sigma^+\le 2^\sigma<\rho`$. The supremum of the successors of the entries' ordinal coordinates is regressive there, with the empty supremum taken as zero. By the pressing-down lemma it has a fixed bound below $`\rho`$ on a stationary subset. There are fewer than $`\rho`$ possible bounded lists by the power assumptions. Regularity gives the conclusion. The same argument allows single ordinals in place of pairs.

Restrict the vertices to

```math
T=\{(a,i):i<\delta,\ i<a<\theta\}.
```

For each row $`i`$ and each vertex $`(a,i)\in T`$, list for each $`m`$ one $`G_m`$-neighbor in $`T`$ with strictly smaller column, if any. Leave a blank exactly when there is none. Both coordinates of an earlier neighbor are below $`a`$. The restriction to $`T`$ is useful even when $`\delta=\theta`$. Apply the list observation to this row, ignoring the bounded initial segment $`a\le i`$. We obtain a set $`A_i`$ of $`\theta`$ vertices in this row with a common list. Write $`D_i`$ for the nonblank positions and $`p_{i,m}`$ for the neighbor recorded at $`m\in D_i`$.

Thus all vertices in $`A_i`$ are adjacent to $`p_{i,m}`$ in $`G_m`$ if $`m\in D_i`$. If $`m\notin D_i`$, none has any $`G_m`$-neighbor in $`T`$ in a smaller column.

## A choice of earlier rows

For a vertex $`v\in A_j`$ make a second list. At $`m`$ record the least $`i<j`$ for which $`m\in D_i`$ and $`v`$ lies in the closed $`G_m`$-ball of radius two about $`p_{i,m}`$. Leave the entry blank if no such row exists.

For fixed $`j`$ this gives fewer than $`\delta`$ possible lists since $`(|j|+\aleph_0)^\sigma<\delta`$. Thin $`A_j`$ to $`B_j`$ of cardinality $`\theta`$ on which the second list is constant. Apply the list observation at $`\rho=\delta`$ to these row lists. Obtain a set $`J`$ of $`\delta`$ rows with one common second list $`h`$. Thin $`J`$ once more so that also $`D_j=D`$ is fixed, using $`2^\sigma<\delta`$.

Consider separately each graph $`G_m`$ on the union of these $`B_j`$.

* If $`h(m)=i_m`$ is nonblank, the entire union lies in one radius-two ball centered at $`p_{i_m,m}`$.
* If $`h(m)`$ is blank and $`m\in D`$, there are no edges between different selected rows. Indeed an edge from $`u\in B_i`$ to $`v\in B_j`$ with $`i<j`$ would put $`v`$ at distance at most two from $`p_{i,m}`$ via $`u`$. Within each selected row, all vertices belong to the ball about its own $`p_{j,m}`$.
* If $`h(m)`$ is blank and $`m\notin D`$, no two vertices in different columns are adjacent in this graph. The vertex in the larger column would have an earlier neighbor in $`T`$.

For the first case use one proper coloring of the indicated ball. For the second case use proper colorings of the separate balls, using one palette and applying each coloring only to the corresponding row. In the third case use a constant label. For all $`m`$ together this gives fewer than $`\delta`$ label vectors, since $`(\chi+\aleph_0)^\sigma<\delta`$. Retain $`\theta`$ vertices with a common vector in each row, and then $`\delta`$ rows with the same vector.

Finally choose vertices in distinct columns. Enumerate all pairs of a retained row and a slot below $`\theta`$ in a sequence of length $`\theta`$. At each step pick a vertex from the required row in a column not used before. Fewer than $`\theta`$ columns have been used. Equal labels prevent every edge in the first two cases and distinct columns prevent every edge in the third. This proves the theorem.

## Odd cycles and the finite alephs

For completeness, suppose a graph omits $`C_{2k+1}`$ for a fixed integer $`k\ge 2`$. The neighbors of any vertex contain no path on $`2k`$ distinct vertices, since the center would close that path to the forbidden cycle. Hence the neighbors are $`(2k-1)`$-colorable. In each nonempty finite subgraph an endpoint of a longest path has degree at most $`2k-2`$, which gives the finite claim by deletion. Compactness for graph coloring gives the infinite claim.

In the second sphere about a center, assign each vertex one parent among its neighbors in the first sphere. Vertices with the same parent need at most $`2k-1`$ colors. Well-order the parents and orient each edge between different groups toward the group with larger parent. There is no directed path of length $`2k-3`$ edges, since its endpoints have distinct parents and the path closes through those parents and the center with four more edges. The maximum length of a directed path ending at each vertex is therefore an integer between $`0`$ and $`2k-4`$, strictly increasing along oriented edges. Pairing this label with the within-group coloring gives a finite proper coloring of the second sphere. Use distinct palettes on the center and the two spheres. This proves the ball hypothesis with $`\chi=\aleph_0`$ even if the omitted length varies with the graph.

For any finite $`r`$, one has $`\aleph_r^{\aleph_0}=\max(\aleph_r,2^{\aleph_0})`$. The base case is immediate. At each successor step a countable range is bounded in the regular uncountable successor and the previous bound applies on every proper initial segment. This proves the asserted power hypotheses.

## Scope and sources

Komjáth and Shelah prove $`\omega_1^2\to(\omega_1^2,C_5)^2`$ for a single graph in Theorem 7 of https://shelah.logic.at/files/95727/303.pdf#page=9 . Their proof uses two-step neighborhoods. The ordinal pentagon work at https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hajnal-ordinal-pentagon/PENTAGON.md discusses the finite coloring of balls, including larger odd cycles, and a different ordinal with countable cofinality in the inner power. The list argument here uses two regular factors and simultaneous thinning over a family of graphs. Its power hypotheses exclude $`\omega_1`$ for countable families.

In particular, on the products $`\mu^+\times\mu`$ with $`\mu=\aleph_r>2^{\aleph_0}`$ and $`r`$ finite, any countable family of graphs with no common cofinal independent set must have a member containing **every** odd cycle of length at least five. Indeed a set with $`\mu`$ rows of size $`\mu^+`$ meets every upper rectangle. The triangle-free ordinal graph under $`2^\mu=\mu^+`$ therefore cannot avoid any one of those cycles. The conclusion concerns a local requirement on the product. The theorem does not assert that an arbitrary map into it puts many points in the independent set.

At $`\theta=\aleph_{\omega+1}`$ the power assumption fails by König's theorem at $`\tau=\aleph_\omega`$. The argument gives no decision of the ZFC question at https://www.erdosproblems.com/1168 .
