# Dense critical graphs from two selected grids

Let $`f_k(n)`$ be the maximum number of edges in an $`n`$-vertex graph of chromatic number $`k`$ for which deleting any edge lowers the chromatic number. This is [Erdős's convention](https://users.renyi.hu/~p_erdos/1969-13.pdf#page=2). All graphs here are finite, simple and undirected.

**Theorem.** For each fixed $`k\ge 7`$, write $`t=k-4`$. Then

```math
f_k(n)\ \ge\ \frac{t-1}{2t}n^2-O_t(n^{3/2}).
```

Moreover there are arbitrarily large $`k`$-chromatic graphs in which **every proper subgraph** is $`(k-1)`$-colorable and the ratio of edges to the square of the order tends to $`(t-1)/(2t)`$.

In particular, $`f_9(n)\ge (2/5)n^2-O(n^{3/2})`$. This contradicts the prediction $`f_9(n)\sim n^2/3`$ on page 28 of Erdős's 1969 paper. This argument gives a lower bound only. See the [later upper bound at nine colors](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-917-critical-graphs/REVIEW.md#comparison-with-later-work) and the separate question about $`f_6`$.

## The idea

Build a graph with $`t`$ large independent parts and every edge between different parts. Two selectors choose distinct parts. In each selected part a row and a column must use colors that together force their intersection to take a special color. Thus two cells in different parts have the same color. We can arrange for those two cells to be the endpoints of **any** prescribed edge between parts.

We only need the edges between parts to be indispensable. A minimal subgraph will dispose of any redundant auxiliary edges.

## Construction

Fix an odd $`m\ge3`$. Use a palette clique on $`q=t+3=k-1`$ vertices named

```math
1,\ldots,t,\ R,\ B,\ Z.
```

We call the first $`t`$ colors base colors. Giving a vertex a *list* means adding edges from it to exactly the palette vertices outside that list. In a $`q`$-coloring the palette takes every color, so after renaming colors these edges enforce exactly the specified lists. The graph itself is an ordinary graph.

1. Make $`t`$ independent sets $`A_i`$, each an $`m`$ by $`m`$ grid of cells indexed from zero. A cell of $`A_i`$ has list $`\{i,R,B,Z\}`$. Join every two cells of different grids. Call these the cross edges.
2. Add two adjacent selectors. Each has the list of all base colors.
3. For each $`i`$ choose two distinct base colors $`d,e`$ other than $`i`$. This is where $`t\ge3`$ is used. Add the following vertices separately for this grid.
   - A gate $`g_i`$ with list $`\{i,R\}`$ is adjacent to both selectors.
   - A blocker $`b_i`$ with list $`\{R,B\}`$ is adjacent to every cell of $`A_i`$.
   - Make a cycle of $`m`$ row vertices, one per row, in cyclic order. Each is adjacent to all cells of its own row and has list $`\{i,d,e\}`$, except that row zero also has $`R`$ in its list and its vertex is adjacent to $`g_i`$.
   - Make a separate cycle of $`m`$ column vertices in cyclic order. Each has list $`\{R,B,d,e\}`$ and is adjacent to $`b_i`$ and every cell in its own column.

There are no other edges. Denote the resulting graph by $`G`$. Its vertex count and number of cross edges are, respectively,

```math
N_m=tm^2+2tm+2t+2+q=t(m^2+2m+3)+5,
\qquad E_m=\binom{t}{2}m^4.
```

## No coloring with the palette

Suppose $`G`$ has a $`q`$-coloring. For either selector, let $`i`$ be its color. Then $`g_i`$ takes $`R`$, so the extra option at row zero is unavailable. The row cycle cannot alternate just $`d,e`$ because its length is odd. Some row vertex takes $`i`$.

Write $`Y`$ for the color of $`b_i`$ and $`X`$ for the other of $`R,B`$. The column cycle must use $`X`$, since its vertices cannot use $`Y`$ and again two colors do not suffice. The intersection of that column and the chosen row sees $`X,i,Y`$. Its only remaining color is $`Z`$.

The selectors are adjacent, so this happens on two distinct grids. The forced cells are adjacent, a contradiction.

## A coloring after any cross-edge deletion

Let the edge to be deleted join a cell in $`A_i`$ to one in $`A_j`$. Give the selectors colors $`i,j`$, and color each palette vertex by its name. In every cycle below, give one specified vertex its prescribed color and alternate $`d,e`$ along the remaining path. Its ends both meet the specified vertex, whose color is outside $`\{d,e\}`$.

**Selected grids.** Use $`X=R`$ on the first grid and $`X=B`$ on the second. In either grid write $`h`$ for its index, $`Y`$ for the other of $`R,B`$, and $`(r,c)`$ for the endpoint there.

- Give $`g_h`$ color $`R`$ and $`b_h`$ color $`Y`$.
- Give row vertex $`r`$ color $`h`$ and column vertex $`c`$ color $`X`$. Complete both cycles by alternation as above.
- Give the endpoint color $`Z`$, the other cells of row $`r`$ color $`X`$, and every other cell color $`h`$.

Row zero avoids the gate's color even when $`r=0`$. No cell of row $`r`$ uses $`h`$, and no cell of column $`c`$ uses $`X`$. The blocker sees no $`Y`$ on the grid or column cycle.

**Unselected grids.** For each other index $`h`$, give its gate and all its cells color $`h`$. Give the blocker color $`B`$. Use $`R`$ at row zero and column zero and complete both cycles by alternation. The two zero vertices are nonadjacent, the gate avoids both selector colors, and all incidences are proper.

The colors used on different grids are disjoint except for $`Z`$, which appears just at the two endpoints among all cells. The deleted edge is the only conflict in $`G`$. This proves $`G-a`$ is $`q`$-colorable for every cross edge $`a`$.

## Extracting a critical graph and counting

Take a subgraph $`H`$ of $`G`$ minimal under inclusion among the graphs that are not $`q`$-colorable. It exists by finiteness. Every cross edge belongs to $`H`$, since otherwise $`H`$ lies in a graph just colored. Thus all grid cells survive. Every proper subgraph of $`H`$ is $`q`$-colorable. Deleting a vertex, coloring the rest and using a fresh color for that vertex proves $`\chi(H)=q+1=k`$.

In particular $`tm^2\le |V(H)|\le N_m`$. All edges of $`G`$ other than the cross edges meet the $`O_t(m)`$ auxiliary vertices, so there are at most $`O_t(m^3)`$ of them. Consequently

```math
\frac{|E(H)|}{|V(H)|^2}
=\frac{\binom{t}{2}m^4+O_t(m^3)}{(tm^2+O_t(m))^2}
\longrightarrow \frac{t-1}{2t}.
```

For every sufficiently large $`n`$ choose the largest odd $`m`$ with $`N_m\le n`$. Since $`n\lt N_{m+2}=tm^2+O_t(m)`$, we have $`tm^2=n-O_t(\sqrt n)`$. Pad $`H`$ with isolated vertices to order $`n`$. This preserves the chromatic number and the effect of deleting any edge in Erdős's definition. The $`E_m`$ surviving edges give the claimed bound. The assertion about minimality under all proper subgraphs uses the unpadded graphs.
