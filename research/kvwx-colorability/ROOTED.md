# Quiet planting for graph coloring by rooted blocks

OpenAI Codex and Cinna Davis, 26 December 2026

Write $`Q=G(n,1/2)`$ and let $`R_q`$ be the set of simple graphs on $`[n]`$ admitting a proper coloring with at most $`q`$ colors. Encode an edge by $`+1`$ if present and $`-1`$ if absent. For a set $`F`$ of unordered pairs put

```math
\chi_F(Y)=\prod_{e\in F}Y_e,\qquad
V(F)=\bigcup_{e\in F}e,\qquad v(F)=|V(F)|.
```

In particular $`\chi_\varnothing=1`$ and $`v(\varnothing)=0`$. All logarithms are natural.

**Theorem.** Fix $`\varepsilon>0`$. For each sufficiently large $`n`$ and each integer $`q\ge n^{1/2+\varepsilon}`$ there is a probability law $`P`$ supported on $`R_q`$ such that, uniformly in $`q`$,

```math
\sum_{1\le |F|\le D}\left(\mathbb E_P\chi_F\right)^2=o(1),
\qquad D=\lfloor(\log n)^{3/2}\rfloor .
\tag{1}
```

The sum includes every labeled edge set in the given range.

This proves Conjecture 19 of Kothari, Vempala, Wein and Xu, *Is Planted Coloring Easier than Planted Clique?*, <https://proceedings.mlr.press/v195/kothari23a/kothari23a.pdf#page=13>. In Definition 11, <https://proceedings.mlr.press/v195/kothari23a/kothari23a.pdf#page=11>, weak separation requires a sequence of polynomials $`f=f_n`$ with

```math
f\ge 1\ \text{on }R_q,\qquad
\mathbb E_Q f=0,\qquad \mathbb E_Q f^2=O(1).
```

Multilinearizing on the sign cube never increases the degree. The $`\chi_F`$ are orthonormal under $`Q`$, so for every polynomial of degree at most $`D`$, Cauchy–Schwarz gives

```math
|\mathbb E_P f-\mathbb E_Q f|
\le
\left(\sum_{1\le |F|\le D}(\mathbb E_P\chi_F)^2\right)^{1/2}
\left(\mathbb E_Q[(f-\mathbb E_Q f)^2]\right)^{1/2}.
```

A weak separator would have $`\mathbb E_P f=o(1)`$ by (1) and $`\mathbb E_P f\ge1`$ by support. Since $`D/\log n\to\infty`$, this gives the requested degree. Changing between signs and zero-one edge indicators preserves the degree bound by affine substitution.

## A bound for one edge set

**Lemma 1.** With the same hypotheses, one law $`P`$ supported on $`R_q`$ satisfies the following bound simultaneously for all $`F`$ with $`|F|\le D_*=\lceil(\log n)^6\rceil`$. Write $`\mu_F=\mathbb E_P\chi_F`$, $`t=v(F)`$ and $`b=1/2+\varepsilon/2`$. There is a constant $`K=K(\varepsilon)\ge1`$ such that

```math
|\mu_F|
\le n^{-bt}\exp\!\left(K\big(t\log(2+t)+|F|\big)\right).
\tag{2}
```

The empty set gives equality. The larger range in (2) allows one to estimate products of many low-degree polynomials by expanding them and taking symmetric differences. The proof of exact independence at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/kvwx-colorability/EXACT.md> uses (2) in this way. We sum squares only in the range of (1).

For $`q\ge n`$ take $`P=Q`$, which proves both assertions in that case. We may now assume $`q\lt n`$ and $`0\lt\varepsilon\lt1/2`$. Fix an integer $`T>2/\varepsilon`$ depending only on $`\varepsilon`$, and put $`M=\binom{T+1}{2}`$. Constants denoted by $`C_T`$ may change from line to line.

## The row construction

Give the vertices of a uniform random graph independent uniform colors in $`[q]`$ and remove the edges joining equal colors. Even a single edge sign now has mean $`-1/q`$. A correction for a triangle must also account for a pair of edges at one vertex and the edge opposite it. We let the joint law of the two signs at that vertex depend on a background sign on the opposite pair. Rooting larger blocks at a vertex extends this rule to every bounded block.

The algebraic idea of canceling a sum over colors by changing the coefficients of proper colorings occurs in Aaron Potechin and Jeff Xu, *Sum-of-Squares Lower Bounds for Coloring Random Graphs*, <https://doi.org/10.1145/3717823.3718151>. See Xu's triangle calculation and recursion in Section 8.3.3 of his thesis, <https://csd-web-01.andrew.cmu.edu/sites/default/files/phd-thesis/CMU-CS-25-137.pdf#page=310>. Their coefficients describe a pseudoexpectation on color variables for a given graph. Here the goal is a probability law on colorable graphs. We realize the corrections through conditional distributions of signs and bound the extra terms produced when several rows use the same background.

A **block** is either a single edge or a simple connected graph on at least three vertices that remains connected after deleting any one vertex. We use the decomposition of a graph without isolated vertices into maximal blocks, counting bridges as single-edge blocks. In a connected graph the bipartite incidence graph between all vertices and the maximal blocks is a tree. One can see this by splitting at a cut vertex, keeping a copy of the cut vertex in each part. No block crosses the split. Gluing the incidence trees back at that vertex proves the assertion by induction, starting from a single block. Thus distinct maximal blocks meet in at most one vertex and, in a connected graph on $`a`$ vertices,

```math
\sum_{B\ \mathrm{maximal}}(v_B-1)=a-1,\qquad
v_B=|V(B)|,\qquad e_B=|E(B)|.
\tag{3}
```

Give each unordered pair $`e`$ an independent uniform background sign $`X_e`$. For each vertex $`i`$ use row coordinates $`z_i=(z_{ij})_{j\ne i}`$. Under the reference measure all row signs are independent uniform signs independent of $`X`$. The coordinates $`z_{ij}`$ and $`z_{ji}`$ are distinct. For a labeled block $`B`$ rooted at $`i\in V(B)`$, let $`N_B(i)`$ be its neighbors there and $`E(B-i)`$ its edges avoiding $`i`$. Set

```math
c_B=\frac{(-1)^{e_B+1}3^{e_B}}{v_B q^{v_B-1}},
\qquad
W_{i,B}(X,z_i)=
\left(\prod_{j\in N_B(i)}z_{ij}\right)
\left(\prod_{e\in E(B-i)}X_e\right).
```

Sum over nonempty **unordered** collections $`\mathcal B`$ of labeled blocks rooted at $`i`$ which meet pairwise only at $`i`$ and satisfy $`\sum_{B\in\mathcal B}(v_B-1)\le T`$. Define

```math
H_i(X,z_i)=\sum_{\mathcal B}
 \prod_{B\in\mathcal B} \big(c_B W_{i,B}(X,z_i)\big),
\qquad \rho_i=1+H_i .
\tag{4}
```

Every monomial of $`H_i`$ contains a row sign and has no repeated signs. Hence $`\mathbb E_{z_i}\rho_i=1`$ for every fixed $`X`$. For the actual distribution sample the rows independently conditional on $`X`$, with densities

```math
\widehat\rho_i(X,z_i)=\frac{\max(\rho_i(X,z_i),0)}
{\mathbb E_{z_i}\max(\rho_i(X,z_i),0)} .
\tag{5}
```

The denominator is at least one. We will also integrate against the product of the original signed densities $`\rho_i`$ to compute moments.

Independently assign each vertex a uniform color $`L_i\in[q]`$. Give each pair $`\{i,j\}`$ an independent uniform tag from the three choices background, $`i\to j`$ and $`j\to i`$. The tags and colors are independent of each other and of the signs. If $`L_i=L_j`$, set $`Y_{\{i,j\}}=-1`$ whatever the tag. Otherwise use $`X_{\{i,j\}}`$, $`z_{ij}`$ or $`z_{ji}`$, respectively. This defines $`P`$. The labels give a proper coloring on every outcome. Conversely, any graph in $`R_q`$ can occur by choosing one of its proper colorings, all background tags and the graph itself as background.

## Error from normalizing the rows

For a fixed root, distinct collections give distinct monomials in the **joint** variables $`(X,z_i)`$. Recover the union by reading each row sign as its incident edge and each background sign as its unordered pair. Deleting the root leaves one connected component for each block, a singleton in the case of a bridge. This recovers the collection. For $`r`$ other vertices there are at most $`C_T n^r`$ collections, each with coefficient at most $`C_T q^{-r}`$ in absolute value. Orthogonality under the uniform reference measures gives

```math
\|H_i\|_2^2\le C_T\sum_{r=1}^T(n/q^2)^r
=O_T(n^{-2\varepsilon}).
```

Each union uses at most $`T+1`$ vertices, so the degree is at most $`M`$. For an even integer $`p\ge2`$, the sign moment inequality gives $`\|H_i\|_p\le(p-1)^{M/2}\|H_i\|_2`$. To see it, write a polynomial as $`U+\xi V`$ in its last sign $`\xi`$. In the even expansion, Hölder bounds the term of index $`2j`$ by $`\binom p{2j}\|U\|_p^{p-2j}\|V\|_p^{2j}`$. Since

```math
\frac{\binom p{2j}}{\binom{p/2}j}
=\prod_{k=0}^{j-1}\frac{p-2k-1}{2k+1}\le(p-1)^j,
```

we have $`\|U+\xi V\|_p^2\le\|U\|_p^2+(p-1)\|V\|_p^2`$. Induct on the number of signs, using the degree bound $`M-1`$ for $`V`$ and $`\|U+\xi V\|_2^2=\|U\|_2^2+\|V\|_2^2`$.

Take the least even $`p\ge n^{\varepsilon/M}`$. Then $`\|H_i\|_p=O_T(n^{-\varepsilon/2})`$. Write $`d_i(X)=\mathbb E_{z_i}\max(-\rho_i,0)`$. On the negative region $`|H_i|>1`$, so for some $`c=c(\varepsilon)>0`$,

```math
\mathbb E_X d_i(X)\le\mathbb E_{X,z_i}|H_i|^p\le\exp(-n^c).
```

At fixed $`X`$ the positive part has mass $`1+d_i(X)`$. Clipping removes negative mass $`d_i(X)`$ and normalization removes the same amount from the positive part, so $`\mathbb E_{z_i}|\rho_i-\widehat\rho_i|=2d_i(X)`$. Also $`\mathbb E_{z_i}|\rho_i|\le C_T n^T`$ uniformly in $`X`$ by (4).

Let $`\widetilde\mu_F`$ denote the integral of $`\chi_F`$ using the signed rows. All rows outside $`V(F)`$ integrate to one at fixed $`X`$ under either choice. Telescope the product on the remaining $`t`$ rows, bounding the unchanged factors in conditional $`L^1`$ and then averaging the one difference over $`X`$. For $`1\le |F|\le D_*`$ this gives

```math
|\mu_F-\widetilde\mu_F|
\le 2t(C_T n^T)^{t-1}\exp(-n^c)
=o(n^{-2D_*}),
\tag{6}
```

since $`t\le 2D_*`$ and $`D_*\log n=o(n^c)`$. This uses no independence between the conditional negative masses.

## Expanding a signed moment

Fix a nonempty $`F`$ with $`m=|F|\le D_*`$. Call its $`t`$ endpoints **visible**. Expand $`\widetilde\mu_F`$ in three steps.

1. Choose $`S\subseteq F`$ to be exactly the pairs with equal endpoint colors. Sum out their tags. The factor is $`(-1)^{|S|}`$ times the probability of the prescribed equalities on $`S`$ and inequalities on $`F\setminus S`$. The equalities alone have probability $`q^{-\sum_C(|V(C)|-1)}`$, where $`C`$ ranges over the connected components of $`S`$ containing an edge.
2. Choose the tags on $`F\setminus S`$, with factor $`3^{-(m-|S|)}`$. Write $`F_0`$ for the pairs tagged background there. A row with outgoing tags must select a collection in (4) whose root edges are exactly the outward-tagged pairs in that row. Each row sign then occurs an even number of times. Any mismatch leaves a sign with odd multiplicity and gives zero. With no outgoing tag only the constant term survives. Each selected block contributes $`c_B`$. Treat occurrences in different rows separately, even if their underlying blocks coincide.
3. Integrate the background signs. Every pair must have even multiplicity in the list consisting of $`F_0`$ and all $`E(B-i)`$ for selected occurrences rooted at $`i`$. This parity condition makes the background integral one. Otherwise the term vanishes.

Vertices outside $`V(F)`$ that occur in a selected block are **hidden**. Let $`h`$ count their distinct labels and $`u`$ count their occurrences, once per vertex per block occurrence. In each selected block the root and all its neighbors are visible. Thus every edge incident with a hidden vertex in a block contributes a background sign. It cannot belong to $`F_0`$, so it must occur in a second block by parity. In particular $`u\ge2h`$.

Form a bipartite graph on the visible vertices and the following **pieces**, joining a piece to each of its visible vertices.

- Each component $`C`$ of $`S`$ with an edge gives one piece.
- Each selected block occurrence gives one piece.

Every piece meets at least two visible vertices. Every edge of $`F`$ has both endpoints in at least one piece, by construction for equality and outward-tagged edges and by parity for background tags. Thus each component of this incidence graph contains whole connected components of $`F`$.

For an incidence component $`J`$ with $`a_J`$ visible vertices and $`r_J`$ pieces, let $`s_J`$ be the sum of the visible sizes of its pieces minus $`r_J`$. It has $`s_J+r_J`$ incidence edges. Hence $`s_J\ge a_J-1`$, with equality precisely for a tree. The powers of $`q`$ from the color equalities and the block coefficients give exactly

```math
q^{-u}\prod_J q^{-s_J},
\tag{7}
```

before imposing the inequalities. Indeed, each block exponent $`v_B-1`$ splits into its visible size minus one and its hidden occurrences. A cycle already gives $`s_J\ge a_J`$. We next recover an extra factor $`1/q`$ by cancellation for every tree with $`a_J\le T+1`$.

## Which pieces can occur in a tree?

**No piece in an incidence tree uses a hidden vertex.** A block containing a hidden vertex cannot be a single edge. It has at least two visible vertices adjacent in the block to hidden vertices. Otherwise deleting the unique such vertex would separate the hidden vertices from the root, which itself has only visible neighbors.

In the component retain only incidences between a block and a visible vertex with a hidden neighbor in that block. Discard isolated nodes. Each retained block has degree at least two. For a retained visible vertex $`w`$, choose a hidden neighbor $`y`$ in such a block. Parity forces the very same edge $`\{w,y\}`$ in another block. That block belongs to the same component through $`w`$ and supplies another retained incidence there. Thus every vertex in this subgraph has degree at least two. If nonempty it contains a cycle.

**An incidence tree represents one connected component of $`F`$.** Distinct pieces in a tree share at most one vertex, since two shared vertices would give a four-cycle. All block edges are visible by the preceding argument. In particular every nonroot edge of a selected block must occur in $`F_0`$ for parity, and each such tag is matched exactly once. The other edges of the pieces are precisely the equality and outward-tagged edges. The connected pieces therefore assemble by one-vertex identifications into a connected graph with exactly the test edges on these vertices. No test edge can leave the component.

Splitting the incidence tree at a shared vertex separates the corresponding parts of this graph there. A biconnected subgraph cannot cross the split, and a single-edge piece is a bridge. Thus each selected block is a whole maximal block of the test component. Each equality piece consists of the remaining maximal blocks in one connected group.

## Cancellation for small trees

Fix a connected component of $`F`$ on $`a\le T+1`$ vertices. Consider all terms in which it gives an incidence tree on its own. By the tree description each maximal block $`B`$ is either entirely in $`S`$ or selected with a root $`i\in V(B)`$.

Conversely, every such assignment occurs once. A rooted block prescribes outward tags on all its root edges and background tags on the others. All blocks with the same root form one unordered collection, since they meet only at the root and together use at most $`a-1\le T`$ other vertices. There is no ordering factor. The equality blocks prescribe $`S`$. Merging connected groups of equality blocks into pieces preserves connectivity and the sum of visible sizes minus one per piece, by (3) applied within each group. Thus the incidence graph is connected with $`s_J=a-1`$, hence a tree. The prescribed background edges match exactly.

No edge of a rooted block has endpoints joined by a path in $`S`$. Such a path and the edge would give a cycle crossing maximal blocks. Conditional on the equalities, the components of $`S`$ (including isolated vertices on this vertex set) have independent uniform colors. Each required inequality therefore fails with probability $`1/q`$. By the union bound the probability of satisfying all of them lies in $`[1-M/q,1]`$.

Replace this last probability by one for the leading term. By (3) the equality weight factors over the blocks assigned to $`S`$. For each maximal block the weight of the equality choice and the weight summed over root choices add to

```math
(-1)^{e_B}q^{-(v_B-1)}+v_B3^{-e_B}c_B=0.
\tag{8}
```

The leading sum is the product of these zero sums. By (3) each assignment has absolute leading weight at most $`C_T q^{-(a-1)}`$. There are at most $`(T+2)^T`$ assignments since there are at most $`a-1`$ blocks. Restoring the inequality probabilities therefore leaves a sum of size $`O_T(q^{-a})`$.

To use (8) simultaneously, fix the list of connected components of $`F`$ which give small incidence trees, and fix all choices outside them. No outside piece uses any of their vertices. Hidden labels lie outside the entire fixed $`V(F)`$, and none occurs inside a tree. Changing an assignment inside a listed component leaves all outside row budgets, tags and parity conditions unchanged. The color constraints use disjoint vertex sets, and no background sign used inside a listed component occurs outside it. Thus each listed sum factors out of the signed expansion. We keep the outside data together, allowing different cyclic components to share hidden labels.

## Counting the terms

A small tree after summation and a cyclic component each contribute at most $`q^{-a}`$ in powers of $`q`$ from their $`a`$ visible vertices. A larger tree contributes $`q^{-(a-1)}`$. For $`a>T+1`$ we have $`\varepsilon a\ge 1+2\varepsilon`$, so

```math
(1/2+\varepsilon)(a-1)\ge (1/2+\varepsilon/2)a=ba .
```

Together these give at most $`n^{-bt}`$ from visible vertices. The following count includes the omitted numerical factors.

- Choosing the list of small trees costs at most $`2^t`$. On the remaining edges there are at most $`4^m`$ assignments, with four options per edge (equality or one of three tags).
- There are at most $`t`$ roots, each with at most $`T`$ nonroot positions in its collection. At each root the number of abstract shapes and orderings is bounded in terms of $`T`$. The factors $`3^{e_B}/v_B`$ there have product at most $`3^M`$. These choices and the constants in the small-tree sums cost at most $`C_T^t`$ altogether.
- Fill at most $`Tt`$ positions with visible labels or formal hidden symbols, numbering hidden symbols in order of first use. This costs at most $`((T+1)t)^{Tt}`$. For any surviving pattern the actual hidden labels have at most $`n^h`$ assignments in total. By (7), $`n^h q^{-u}\le (n/q^2)^h\le1`$.

Dropping any remaining tag probabilities gives

```math
|\widetilde\mu_F|
 \le n^{-bt}\,4^m \exp\!\big(O_T(t\log(2+t))\big).
\tag{9}
```

Since $`b\lt1`$ and $`t\le2D_*`$, the error in (6) is $`o(n^{-bt})`$ uniformly over nonempty tests. Increasing a fixed constant in the exponential gives (2) for the probability law $`P`$. This proves Lemma 1.

## Summing the squares

Now restrict to $`1\le m\le D`$. Since $`m\le\min(D,t^2)`$, we have $`m\le t\sqrt D`$. On a fixed set of $`t`$ vertices put $`x=\min(1,\sqrt D/t)`$. The number of edge sets of size at most $`D`$ there is bounded by

```math
\sum_{j=0}^{\min(D,\binom t2)}\binom{\binom t2}{j}
\le x^{-D}(1+x)^{\binom t2}
\le \exp(3t\sqrt D/2).
```

Indeed $`\binom t2 x\le t\sqrt D/2`$, and for $`x\lt1`$ we have $`D\log(t/\sqrt D)\le t\sqrt D`$. There are at most $`n^t`$ choices of the endpoints. Squaring (2), the total for each $`2\le t\le2D`$ is at most

```math
n^{-\varepsilon t}
\exp\!\left(O_\varepsilon\big(t\log(2+t)+t\sqrt D\big)\right)
\le n^{-\varepsilon t/2}
```

for all sufficiently large $`n`$, because $`\log(2+2D)+\sqrt D=o(\log n)`$. The sum of this geometric bound tends to zero, proving (1).
