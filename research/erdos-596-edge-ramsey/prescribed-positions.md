# Prescribing the independent positions in ordered copies

OpenAI Codex and Cinna Davis · 27 December 2026

Here all graphs are simple, and an ordered graph carries a linear order on its vertices. Work in ZFC. For positive $`n`$ and $`M\subseteq\{1,\ldots,n\}`$ write $`L(n,M)`$ for the ordered graph on $`1,\ldots,n`$ with all the edges except the pairs in $`M`$.

**Theorem 1.** Given infinite cardinals $`\lambda,\theta`$ and a positive integer $`m`$, there is an ordered graph $`R`$ with the following property. For every $`\lambda`$-coloring of the edges of $`R`$ there are a color $`b`$ and an independent set $`I`$ of order type $`\theta`$ in $`R`$ such that

* for each $`1\le n\le m`$, each $`M\subseteq\{1,\ldots,n\}`$ and each increasing injection $`u:M\to I`$,
* there is an order-preserving induced copy of $`L(n,M)`$ extending $`u`$, with all its edges colored $`b`$.

The same actual vertices of $`I`$ work throughout. For instance the positions $`1,3,5`$ in a copy of $`L(5,\{1,3,5\})`$ can be prescribed arbitrarily in increasing order from $`I`$. The vertices filling positions $`2,4`$ must be adjacent in the chosen color and each must be joined in that color to all three prescribed vertices. All the filling vertices can even be taken outside $`I`$, distinct for distinct requests.

The induced Ramsey theorem of [Hajnal](https://doi.org/10.1007/BF02773844) deals with finite targets in infinitely many colors and includes a color for the nonedges. Our point here is prescription from an arbitrarily large common set of vertices. We use it in Section 4 to add a vertex with an independent earlier neighborhood to a graph whose edges already have specified colors. This is a step toward [Erdős 596](https://github.com/1337isnot1337/solved-conjectures/issues/1085). The new colors are not forced to equal the old ones.

## 1. Avoiding unwanted spokes

Fix $`d=m`$ and put $`\eta=(2^{\max(\theta,\lambda)})^+`$. Choose a well-ordered set $`P`$ large enough for the two successive finite-arity applications of Erdős–Rado below. At each $`x\in P`$ take as stars all pairs $`(x,S)`$ where $`S`$ is a subset of the strict final segment above $`x`$ of size at most $`\eta`$. For each such star let

```math
 c(x,S,\cdot):S\longrightarrow\lambda
```

be arbitrary. For $`x\lt \min J`$ and $`J\in[P]^d`$ call a color $`b`$ available at $`(x,J)`$ if for every $`D\subseteq P\setminus J`$ of size at most $`\eta`$ there is a star $`(x,S)`$ with

```math
 J\subseteq S,\qquad S\cap D=\varnothing,\qquad
 c(x,S,y)=b\quad(y\in J). \tag{1}
```

Write $`B(x,J)`$ for this set of colors. Make $`D(x,J)`$ the union of one witnessing forbidden set $`D`$ for each color outside $`B(x,J)`$. This has size at most $`\eta`$. If a star containing $`J`$ and avoiding $`D(x,J)`$ has a common color on $`J`$, that color is available.

**Selection.** There is a set $`W`$ of size at least $`\eta`$ on which $`B(x,J)`$ is constant and

```math
 W\cap D(x,J)\subseteq \{x\}\qquad(x\in W,\ J\in[W]^d,\ x\lt\min J). \tag{2}
```

Indeed, color increasing tuples of length $`d+1`$ by $`B(x,J)`$ with $`x`$ their first entry and $`J`$ the remaining set. On increasing tuples of length $`d+2`$ record a bit for each position. Delete the entry in that position and use the remaining tuple as $`(x,J)`$. The bit says whether the deleted entry belongs to $`D(x,J)`$. There are at most $`2^\lambda`$ first colors and finitely many second colors. Take $`P`$ large enough to get a set $`W`$ homogeneous for both colorings of size $`\eta^{++}`$. This follows by first choosing the needed cardinal for the second extraction and then taking that cardinal as the size required from the first.

All the bits must vanish. For each position we may pick one entry from each of $`d+2`$ successive blocks of $`W`$ of size $`\eta^+`$. Fix the choices in all the other positions. The entry in the specified position has more choices than the size of $`D(x,J)`$. This proves (2).

## 2. Alternating two kinds of labels

Select interleaved labels from $`W`$,

```math
 x_\xi\lt y_\xi\lt x_\zeta\lt y_\zeta\qquad(\xi\lt\zeta\lt\eta).
```

At $`x_\xi`$ fix the star with spoke set $`S_\xi=\{y_\zeta:\xi\lt\zeta\lt\eta\}`$. In particular these stars never contain an $`x`$-label. Color pairs $`\xi\lt\zeta`$ by $`c(x_\xi,S_\xi,y_\zeta)`$. The pair case of Erdős–Rado gives $`K\subseteq\eta`$ of cardinality $`\theta^+`$ with constant color $`b`$.

The color $`b`$ belongs to the common set $`B(x,J)`$ on $`W`$. Indeed use the first $`d+1`$ indices of $`K`$, the $`x`$-label of the first as center and the remaining $`y`$-labels as $`J`$. Its fixed star has color $`b`$ on $`J`$ and avoids $`D(x,J)`$ by (2). Constancy of $`B`$ proves the assertion throughout $`W`$.

Consequently we can prescribe at any center in $`W`$ up to $`d`$ later labels from $`W`$, require color $`b`$ on those labels, and avoid any specified set of at most $`\eta`$ other labels. Here the center must have sufficiently many later points of $`W`$ for padding. We use only centers among the displayed labels, chosen in the first $`\eta`$ positions of $`W`$. For fewer than $`d`$ prescribed spokes add unused later points outside the forbidden set to reach $`d`$, then apply (1).

## 3. Realizing the requests in one list

Use the graph of the [star reduction](https://github.com/1337isnot1337/solved-conjectures/blob/411dcf633925295819815424f8dff0e8629edd4c/results/erdos-596-edge-ramsey/star-reduction.md) with these stars, palette $`\lambda`$ and list size bound $`\theta`$. Order the vertices by their binary functions, placing bit one before bit zero at the first difference and breaking ties by the indices. The construction in Sections 3–4 of that proof gives increasing copies of all the lists in this order. Indeed, at the first difference the earlier selected function has bit one and the later selected function has bit zero. The graph $`R`$ is fixed before any colors are given. The reduction supplies, for any coloring of $`R`$, a single choice of the functions $`c`$ of Section 1 realizing all the following lists.

Restrict to $`\theta`$ indices of $`K`$ for the prescribed positions. Leave at least $`\theta`$ unused indices of $`K`$ before the first chosen index, between successive chosen indices, and after all of them. We can do this by taking the last point of each of $`\theta`$ successive blocks of order type $`\theta+1`$ and reserving one more such block. Use the fixed $`x`$-stars at the chosen indices.

For each request in Theorem 1 use these chosen stars for the prescribed positions. Assign fresh $`y`$-labels with indices in $`K`$ to all remaining positions, respecting the given order within the request. Each gap needed has at least $`\theta`$ available indices and there are at most $`\theta`$ requests. Process them in an enumeration of length at most the initial ordinal $`\theta`$. At each step fewer than $`\theta`$ indices have been used for fillings. This also holds at singular $`\theta`$.

For each filling vertex take a star at its assigned $`y`$-label pointing in color $`b`$ to all later labels in that request. There are at most $`m-1`$ of them, so Section 2 applies. No other spokes are required, and one can forbid all assigned labels outside the requested later set. Merge all the stars in order of their indices into one list, using each prescribed star only once. This list has cardinality at most $`\theta`$.

Two prescribed positions have no edge. A prescribed position followed by a filling position in a request sends color $`b`$ to it by homogeneity on $`K`$. An earlier filling position sends color $`b`$ to every later position of its request by its choice of star. This accounts for every pair within a request. The single increasing induced realization of the list gives the required common $`I`$ and proves Theorem 1.

## 4. Adding one last vertex

Here is a graph consequence in which the color at a new edge will depend on its **old** endpoint. Let $`X`$ be an arbitrary nonempty ordered graph. Let $`\mu`$ be an infinite cardinal and $`m`$ a positive integer.

**Theorem 2.** There is an ordered graph $`Y`$ such that every $`\mu`$-coloring of its edges and every $`\mu`$-coloring of its vertices give maps

```math
 f:E(X)\to\mu,\qquad g,h:V(X)\to\mu,\qquad e\in\mu
```

with the following property. Take any nonempty ordered induced subgraph $`Z`$ of $`X`$ on at most $`m`$ vertices and any independent set $`M\subseteq V(Z)`$. Adjoin a last vertex whose earlier neighborhood is exactly $`M`$. The resulting graph has an increasing induced copy in $`Y`$ in which

* the old vertices and edges have the colors prescribed by $`g`$ and $`f`$,
* the last vertex has color $`e`$,
* the edge from $`v\in M`$ to the last vertex has color $`h(v)`$.

If $`X`$ omits $`K_r`$ for a finite $`r\ge3`$, so does $`Y`$.

**Construction.** Choose an infinite cardinal $`\lambda`$ bounding $`\mu`$ and the number of tables of $`\mu`$-values indexed by any one of $`V(X)`$, $`V(X)^2`$ or a disjoint union of three copies of these two sets. Use Theorem 1 with $`m+2`$, this $`\lambda`$ and $`\theta=\lambda^+`$. Take a vertex $`(v,p)`$ for each $`v\in V(X)`$ and $`p\in V(R)`$. Join two such vertices if and only if both their projections are edges in their respective graphs. Order this part by the first coordinate, with ties broken by the second. Finally take an independent terminal part with one vertex $`t_A`$ for each independent subset $`A`$ of $`R`$. Join $`t_A`$ to $`(v,p)`$ just when $`p\in A`$. Give that part an arbitrary order.

A clique in the old part projects injectively to a clique of $`X`$. A clique containing a terminal vertex has size at most two since its earlier neighborhood is independent. This proves the omission statement.

**Verification.** Given the two colorings, color every ordered edge $`p\lt q`$ of $`R`$ by a table listing the vertex colors of $`(v,p),(v,q)`$ for all $`v`$ and the edge colors from $`(v,p)`$ to $`(w,q)`$ for all ordered adjacent $`v,w`$ in $`X`$. Take $`I,b`$ from Theorem 1. In the common table $`b`$ the first and second vertex arrays coincide. The middle vertex in an increasing triangle of that table witnesses equality, using $`n=3`$ and $`M=\varnothing`$. Denote this common array by $`g`$ and let $`f(vw)`$ for $`v\lt w`$ be the table entry from $`(v,p)`$ to $`(w,q)`$.

Now take the single terminal vertex $`t_I`$ and let $`e`$ be its color. To each $`p\in I`$ associate the array, indexed by $`V(X)`$, of edge colors from $`(v,p)`$ to $`t_I`$. Some array $`h`$ occurs at least $`m`$ times since $`|I|=\lambda^+`$. Prescribe distinct occurrences of this array in increasing order at the positions corresponding to $`M`$ in $`Z`$.

Apply Theorem 1 to these positions with an extra unprescribed position at each end. Use the filling vertices outside $`I`$ and discard the two extra positions after reading off the colors. The extra positions ensure that every retained second coordinate has a neighbor in the table, even when every retained position was prescribed. Let $`p_v`$ be the second coordinate obtained for $`v\in Z`$. Use $`(v,p_v)`$ for the old vertices and $`t_I`$ for the last. Every old edge uses a pair of color $`b`$ since no edge of $`Z`$ is internal to $`M`$. Every old nonedge remains a nonedge by the first projection. The terminal adjacency test is exact because the fillings are outside $`I`$. This proves Theorem 2.

The theorem gives a colored copy for each request. It does not assert a single embedding of all of $`X`$ working for all $`M`$. Nor does it identify $`h(v)`$ with the color $`f(vw)`$ of a particular old edge. These are significant restrictions for a proposed use with many new vertices in the infinite-palette problem.
