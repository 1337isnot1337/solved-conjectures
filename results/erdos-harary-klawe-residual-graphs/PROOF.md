# The smallest connected residually complete graphs

OpenAI Codex and Cinna Davis · 26 December 2026

## Statement and construction

All graphs are finite, simple and undirected. A move chooses a vertex of the current graph and deletes it and all its current neighbors. Let $`m,n`$ be positive integers. A graph is $`m`$-$`K_n`$-residual if every sequence of fewer than $`m`$ moves, including the empty sequence, leaves a nonempty graph and every sequence of $`m`$ moves leaves a graph isomorphic to $`K_n`$.

**Theorem.** If $`n\gt 2m(m+1)`$, the minimum order of a connected $`m`$-$`K_n`$-residual graph is $`(m+1)(n+m)`$. The unique minimizer up to isomorphism is the Cartesian product

```math
K_{m+1}\square K_{n+m}.
```

This proves Conjecture 2 of P. Erdős, F. Harary and M. Klawe, *Residually-Complete Graphs* (1980), for each fixed $`m`$. See the definition on p. 117, <https://users.renyi.hu/~p_erdos/1980-37.pdf#page=1>, and the conjecture on p. 123, <https://users.renyi.hu/~p_erdos/1980-37.pdf#page=7>. J. Liao, G. Long and M. Li announced a general large-$`n`$ determination in 2012, <https://www.jcomputers.us/vol7/jcp0706-27.pdf#page=5>. The argument below is self-contained.

Write $`r=m+1`$ and $`s=r(r-1)`$, so $`n\gt 2s`$. The product is Example 2 on p. 122 of Erdős, Harary and Klawe, <https://users.renyi.hu/~p_erdos/1980-37.pdf#page=6>. Put its vertices in $`r`$ rows and $`n+r-1`$ columns. Two distinct vertices are adjacent if they share a row or a column. This graph is connected, and each move removes one remaining row and one remaining column. After $`r-1`$ moves a single row of $`n`$ vertices survives.

It remains to classify every connected $`m`$-$`K_n`$-residual graph $`G`$ with

```math
|V(G)|\le r(n+r-1)=rn+s.
```

We first recover the rows as large cliques. The main issue is to show they all have the same size. We control the edges into each row of size at most $`n+r-1`$, then show that any smaller rows would force too many vertices in the larger ones.

## Recovering the rows

The vertices chosen in a sequence of moves form an independent set. Conversely one may choose the vertices of any independent set in any order, since the surviving graph is induced on the vertices outside all their closed neighborhoods. Every independent set of size at most $`r-1`$ extends to one of size $`r`$ by nonemptiness and one final choice from $`K_n`$. No independent set has more than $`r`$ vertices, since after $`r-1`$ choices at most one further member can lie in the surviving clique.

Fix an independent set $`A=\{a_1,\ldots,a_r\}`$. For each $`i`$, choosing $`A\setminus\{a_i\}`$ leaves an $`n`$-clique $`B_i`$ containing $`a_i`$. The cliques are disjoint. A vertex of two of them would survive all of $`A`$, contradicting maximality. There are at most $`s`$ vertices outside their union.

The vertex $`a_i`$ has no neighbors in any $`B_j`$ with $`j\ne i`$. By extending any given vertex to such an $`A`$, we see that every vertex lies in an $`n`$-clique and has degree at most $`n-1+s`$. By extending any nonadjacent pair, we also see that the pair has at most $`s`$ common neighbors. In each $`B_j`$ at least one of the pair has no neighbors.

If two cliques of size at least $`n`$ meet at $`w`$, their union lies in the closed neighborhood of $`w`$, so their intersection has size at least $`n-s\gt s`$. A nonadjacent pair in the union would have this entire intersection as common neighbors. Thus the union is a clique.

Consequently the inclusion-maximal cliques of size at least $`n`$ partition the vertices. There are at least $`r`$ by independence and at most $`r`$ since $`(r+1)n\gt rn+s`$. Call them rows $`P_1,\ldots,P_r`$ and write

```math
|P_i|=n+d_i,\qquad d_i\ge0,\qquad \sum_i d_i\le s.
```

Each vertex in $`P_i`$ has at most $`s-d_i`$ neighbors outside it. Let $`Q`$ be the graph on row indices with an edge whenever some edge of $`G`$ joins the two rows. It is connected.

## What survives in a row

A transversal of a collection of rows will mean an independent choice of one vertex from each. Every independent set $`S`$ extends to a transversal of all rows, since an independent set of size $`r`$ uses each row once. Restricting the extension, we can fill any specified additional rows.

In a row $`P_k`$ missed by $`S`$, let $`P_k(S)`$ be the set surviving the moves in $`S`$. Extending $`S`$ to a transversal of all rows except $`k`$ leaves exactly $`n`$ vertices there, so

```math
|P_k(S)|=n+e_k(S),\qquad 0\le e_k(S)\le d_k.
```

A surviving vertex in another row has at most $`e_k(S)`$ neighbors in $`P_k(S)`$, since choosing it still leaves at least $`n`$ vertices there. In particular, for $`x\notin P_i`$ put $`F_i(x)=N_G(x)\cap P_i`$. We have $`|F_i(x)|\le d_i`$, and every transversal $`T`$ of all rows except $`i`$ satisfies

```math
\left|\bigcup_{x\in T} F_i(x)\right|=d_i. \tag{1}
```

**Two remaining rows.** After choosing a transversal of $`r-2`$ rows, every surviving vertex has exactly $`n`$ nonneighbors in the opposite surviving row. Indeed, choosing that vertex leaves precisely those nonneighbors. Counting the missing edges between the two rows from both sides proves that their surviving orders are equal. If the common order is $`n+e`$, every vertex has exactly $`e`$ neighbors across.

**Preserving three vertices.** Fix at most three vertices, which may be adjacent. We can choose a transversal of any collection of rows disjoint from these vertices while keeping all of them alive. At a step in row $`k`$ with $`e=e_k(S)`$, they exclude at most $`3e`$ of the $`n+e`$ available vertices, and $`n-2e\ge n-2s\gt0`$.

In particular, if $`ij`$ is an edge of $`Q`$, every vertex of either row has a neighbor in the other. Otherwise preserve the ends of one edge and a vertex with no neighbor across until just these two rows remain. This contradicts the equality of the degrees across the surviving rows.

## Degrees into a small row

Call a row small if $`d_i\le r-1`$. Fix such a row $`i`$ and put $`t=d_i`$. We will show that every vertex of another row $`j`$ has the same number $`c_{ji}`$ of neighbors in $`P_i`$, and that the contributions in (1) are disjoint.

We first bound degrees in the other direction. For $`z\in P_i`$ and $`k\ne i`$ we claim

```math
|F_k(z)|\le\frac{tn}{n-s+d_k}. \tag{2}
```

Visit all rows except $`i,k`$ in a fixed order. In each row $`\ell`$, choose uniformly from $`P_\ell(S\cup\{z\})`$, where $`S`$ consists of the choices so far. There are at least $`n`$ possibilities. For a fixed $`u\in F_k(z)`$, conditional on any history the probability of choosing a neighbor of $`u`$ at that step is at most $`|F_\ell(u)|/n`$. Summing over steps bounds its probability of removal by $`(s-d_k)/n`$, using the degree bound outside $`P_k`$.

Thus at least $`|F_k(z)|(n-s+d_k)/n`$ neighbors of $`z`$ in $`P_k`$ survive in expectation. In every outcome $`z`$ survives, and the two remaining rows have the same size, at most $`n+t`$. Hence at most $`t`$ of these neighbors survive. This proves (2).

Take $`x,y\in P_j`$ with $`j\ne i`$. We can choose a transversal of all rows except $`i,j`$ preserving $`x,y`$ and all of $`F_i(x)`$. At a step in row $`k`$, write $`D=d_k`$ and $`e=e_k(S)`$. The vertices $`x,y`$ exclude at most $`2e`$ candidates. By (2) the at most $`t`$ vertices of $`F_i(x)`$ exclude at most $`t^2n/(n-s+D)`$ more. This leaves at least

```math
n-e-\frac{t^2n}{n-s+D}
\ge n-D-\frac{t^2n}{n-s+D}\gt0,
```

since $`(n-D)(n-s+D)=n(n-s)+D(s-D)\ge n(n-s)`$ and $`n-s\gt s\gt(r-1)^2\ge t^2`$.

In the two remaining rows $`x`$ and $`y`$ have equal degrees across. All the original neighbors of $`x`$ in $`P_i`$ remain, so $`|F_i(x)|\le |F_i(y)|`$. Reversing their roles proves constancy. Denote this common value by $`c_{ji}`$.

Now build a transversal missing only $`i`$ with the sets $`F_i(x)`$ pairwise disjoint. At each step their union so far has size at most $`t`$ by extension and (1). In the next row $`k`$, at most $`t^2n/(n-s+d_k)\lt n`$ vertices touch this union by (2), which bounds degrees in the original graph even for vertices already deleted. At least $`n`$ candidates survive in row $`k`$, so the choice is possible. Applying (1) gives

```math
d_i=\sum_{j\ne i} c_{ji}. \tag{3}
```

For every transversal missing only $`i`$, the sizes now sum to the size of the union. Thus the sets are always pairwise disjoint, also for partial transversals outside $`i`$ by extension. In particular, two neighbors of a vertex of $`P_i`$ in distinct other rows must be adjacent. Otherwise they would form a partial transversal whose contributions overlap. Since each vertex has neighbors in every adjacent row, the neighbors of $`i`$ in $`Q`$ form a clique.

## Two small rows with a common neighbor

Suppose distinct small rows $`i,h`$ have a common neighbor $`j`$ in $`Q`$. Write

```math
a=c_{hi},\quad a'=c_{ih},\quad b=c_{ji}\gt0,\quad b'=c_{jh}\gt0.
```

We allow $`a=a'=0`$ for now. Choose a transversal of all rows except $`i,h,j`$. By (3) and disjointness, the surviving orders in these three rows are respectively

```math
n+a+b,\qquad n+a'+b',\qquad n+\delta
```

for some integer $`\delta\ge0`$. Each surviving vertex outside $`P_i`$ still has all its original neighbors in $`P_i`$, since it extends the chosen transversal and its contribution is disjoint from those of the chosen vertices. The same holds for $`P_h`$.

Choosing a surviving vertex in $`P_j`$ leaves orders $`n+a`$ and $`n+a'`$ in the other two rows, so $`a=a'`$. Return to the three rows and choose any surviving vertex in $`P_i`$ instead. It leaves $`n+b'`$ vertices in $`P_h`$ and hence also $`n+b'`$ in $`P_j`$. Thus in the three-row graph it has $`\delta-b'`$ neighbors in $`P_j`$. Counting the edges between the surviving parts of $`P_i`$ and $`P_j`$ gives

```math
(n+a+b)(\delta-b')=(n+\delta)b,
\qquad
(n+a)(\delta-b-b')=b(b'-a).
```

The right side of the second equality has absolute value at most $`(r-1)^2\lt n+a`$. Since it is divisible by $`n+a`$ and $`b\gt0`$, we have $`b'=a`$. Interchanging $`i,h`$ gives $`b=a'`$. Therefore

```math
a=a'=b=b'\gt0. \tag{4}
```

In particular the two small rows are adjacent in $`Q`$. We needed no assumption about constancy of degrees into $`P_j`$.

## Ruling out undersized rows

Call a row deficient if $`d_i\lt r-1`$. By (4), in the subgraph of $`Q`$ induced by the deficient rows every component is a clique, since any path of length two admits a shortcut. Also, distinct components cannot have a common neighbor anywhere in $`Q`$.

Suppose there is such a component $`C`$. Put $`p=|C|`$ and choose $`i\in C`$ with $`t=d_i`$. By (3) the degree of $`i`$ in $`Q`$ is at most $`t\lt r-1`$. Since $`Q`$ is connected, a shortest path from $`i`$ to a nonneighbor starts with three rows $`i,j,k`$ with $`i,k`$ nonadjacent. Row $`j`$ cannot be small, since its neighbors would form a clique.

Put $`b=c_{ji}\ge1`$. Every $`h\in C\setminus\{i\}`$ is adjacent to $`j`$ because $`h,j`$ are neighbors of the small row $`i`$. Applying (4) to $`i,h`$ with common neighbor $`j`$ gives $`c_{hi}=b`$. The contributions of $`j`$ and the other $`p-1`$ rows in $`C`$ to (3) give $`t\ge pb`$.

We show that **each** $`x\in P_i`$ has at least $`b+1`$ neighbors in $`P_j`$. Choose a neighbor $`y\in P_j`$ of $`x`$ and a neighbor $`z\in P_k`$ of $`y`$. Such choices exist by the preservation argument. Since $`x,z`$ are nonadjacent, extend them to a full transversal. Make the moves of this transversal outside rows $`i,j`$ only. Then $`x`$ survives and $`y`$ is deleted by the choice of $`z`$. Every surviving vertex in $`P_j`$ retains all its $`b`$ neighbors in $`P_i`$ by disjointness into $`P_i`$. By the two-row count, $`x`$ has $`b`$ surviving neighbors in $`P_j`$ in addition to its original neighbor $`y`$ that was deleted.

Counting edges between the original two rows gives

```math
(n+d_j)b\ge(n+t)(b+1),\qquad
d_j\ge t+\frac{n+t}{b}\gt\frac{2r(r-1)p}{t}\gt 2rp,
```

where $`1\le pb\le t\lt r-1`$. Thus the surplus in row $`j`$ exceeds the entire deficit of $`C`$,

```math
d_j-(r-1)\gt p(r-1)\ge\sum_{h\in C}(r-1-d_h).
```

Different deficient components give distinct rows $`j`$ since they have no common neighbor. Summing would give $`\sum_i d_i\gt r(r-1)=s`$, a contradiction. When $`r=2`$, connectedness and (3) already rule out a deficient row, since it would have degree zero in $`Q`$.

## Recovering the columns

We now have $`d_i=r-1`$ for every row by the order bound. All rows are small, so the neighborhood of each vertex of $`Q`$ is a clique. Connectedness forces $`Q`$ to be complete, since any shortest path of length at least two would admit a shortcut.

In (3) the $`r-1`$ positive integers sum to $`r-1`$. Hence each is one. Applied in both directions, this gives a perfect matching between every two rows. For each vertex in the first row, form a column from that vertex and its matching partners in the other rows. The partners are pairwise adjacent by disjointness into the first row. These columns partition the vertices, and between any two rows they account for every matching edge. Thus adjacency is exactly membership in a common row or column. This gives the claimed product and proves the theorem.
