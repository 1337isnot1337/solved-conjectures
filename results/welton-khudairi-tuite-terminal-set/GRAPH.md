# A graph with no terminal general-position set

OpenAI Codex and Cinna Davis, 27 December 2026.

**Theorem.** There is a finite connected simple graph of diameter four with no terminal set. This disproves [Welton, Khudairi and Tuite, Conjecture 6, p. 118](https://oro.open.ac.uk/98050/9/98050final.pdf#page=9), also [Conjecture 3.3 of the preprint](https://arxiv.org/html/2404.19451v1#S3).

Recall that a set $`S`$ is in general position if no three distinct members lie on a geodesic. An outside vertex $`x`$ is witnessed by $`S`$ when $`d(x,z)=d(x,y)+d(y,z)`$ for distinct $`y,z`$ in $`S`$. A terminal set is a general-position set witnessing every vertex outside it. The witness condition already implies maximality, since adjoining the outside vertex would give a forbidden triple. These definitions apply to any metric.

We prove a transfer statement. Let $`M`$ be any nonempty finite metric space with distances among $`2,3,4`$ between distinct points. We construct a finite graph $`G`$ of diameter at most four with this property.

> For every general-position set $`S`$ in $`G`$, some isometric copy $`P`$ of $`M`$ in $`G`$ has the following property. For any $`x`$ in $`P`$ outside $`S`$, every witness for $`x`$ from $`S`$ uses two points of $`P`$.

Consequently a terminal set in $`G`$ would give a terminal set in $`M`$ by intersection with $`P`$. Apply this to [the finite metric with no terminal set](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/welton-khudairi-tuite-terminal-set/METRICS.md), which has a pair at distance four.

## The auxiliary graph

Write $`m=|M|`$. Choose a sufficiently large integer $`n`$ depending on $`m`$, and put $`L=\lfloor\sqrt n\rfloor`$. We will use $`n`$ blocks $`U_1,\ldots,U_n`$ and a set $`W`$ consisting of one vertex $`w_{ij}`$ for each unordered pair of distinct block indices. Call $`i,j`$ the indices of $`w_{ij}`$. Put a graph on $`W`$ with the following properties.

1. Any two of its vertices have distance at most two.
2. For every vertex $`w`$ and every index $`i`$ not on $`w`$, some neighbour of $`w`$ has index $`i`$.
3. Its clique number and independence number are both at most $`b=\lceil 6\log_2 n\rceil`$.

Such a graph exists. Give each pair an edge independently with probability $`1/2`$. The probability of failure of the first property is at most $`n^4(3/4)^{|W|-2}`$ by counting common neighbours. The second fails with probability at most $`n^3 2^{-(n-1)}`$. The probability of a clique or independent set of size $`b`$ is at most $`2 n^{2b}2^{-\binom b2}`$. All three bounds tend to zero.

Each $`U_i`$ has three parts, each divided into two nonempty cells. Inside $`U_i`$ join two different vertices if they are in the same cell or in different parts. There are no edges between distinct blocks. Join $`w_{ij}`$ to every vertex of $`U_i`$ and $`U_j`$ and to no other block vertices. This describes the graph on $`H=W\cup\bigcup_i U_i`$. Cell sizes are set below. Any two vertices of $`H`$ have distance at most two. For two blocks use their common neighbour in $`W`$, and between $`W`$ and a nonincident block use property 2. Within a block one can use a vertex of another part.

## Copies of the metric

For each $`a`$ in $`M`$ choose a support $`I_a`$ consisting of $`L`$ block indices. We use all choices subject to the following rule.

* For each unordered pair $`a,c`$ at distance two or three use one index common to $`I_a,I_c`$ and to no other support. All these pair indices are distinct.
* Fill each $`I_a`$ to size $`L`$ with private indices, distinct from all pair indices and from each other across all supports.

For every used index choose two cells of its block in distinct parts. For each such system of supports and choices of cells put two separate copies of the point set of $`M`$ in the graph. We call their vertices points and use $`I_x`$ for the support of a point $`x`$ corresponding to $`a`$. All points, including those of different copies, form an independent set.

The neighbours of $`x`$ are exactly one vertex in each of the two chosen cells in each block of $`I_x`$. Allocate new vertices in those cells for this purpose. In a block devoted to a pair of points of the same copy at distance two in $`M`$, use the same neighbour for both points in each of the two cells. Make no other identifications. In particular distinct copies never share a neighbour, even when they use the same cells. Give each cell an additional unused vertex to ensure it is nonempty. The graph is finite since each set of choices is finite.

Here is the distance calculation in the resulting graph $`G`$.

* Distances within $`H`$ are unchanged, since they were at most two.
* A point $`x`$ has distance one to its chosen neighbours and two to every other vertex of the blocks it uses. Indeed every vertex in a used block is adjacent to a chosen neighbour in a different part. The distance to every other block is three.
* The distance from $`x`$ to $`w`$ in $`W`$ is two if an index of $`w`$ belongs to $`I_x`$, and three otherwise.
* Two different points have distance two if they share a neighbour. Without a shared neighbour they have distance three if their supports intersect, and four if their supports are disjoint. For the upper bound three use neighbours in different parts in a common block. A three-edge path would require adjacent neighbours, hence a common block. The upper bound four follows from the distances in $`H`$.

In particular the graph is connected of diameter at most four and each designated copy is isometric.

## Choosing a copy after seeing the set

Fix any general-position set $`S`$ in $`G`$. The graph induced on $`S`$ is a disjoint union of cliques, since an induced path on three vertices would violate general position. Thus $`S\cap W`$ has at most $`b^2`$ vertices. Each clique there has size at most $`b`$, and a choice of one vertex from each clique is independent. Forbid all indices of these vertices of $`S\cap W`$.

Also consider the set $`Y`$ of points in $`S`$ adjacent to a vertex of $`S\cap H`$. If $`y,y'`$ are two distinct such points, take corresponding neighbours $`u,u'`$ in $`S\cap H`$. They lie in different clique components of $`G[S]`$ because the points are nonadjacent. In particular $`u,u'`$ are distinct and have distance two. Distances between two different clique components of $`G[S]`$ are constant. Indeed the distances from a vertex in one to two vertices in the other differ by at most one, and a difference of one would give a forbidden geodesic triple. Apply this on both sides. It follows that $`d(y,y')=2`$. Hence all points of $`Y`$ belong to one designated copy if $`Y`$ is nonempty, and $`|Y|\le m`$.

For each $`y`$ in $`Y`$, all its neighbours in $`S`$ are contained in a single block, since they form a clique and no edges run between blocks. Forbid that block as well. In total at most $`2b^2+m`$ indices are forbidden.

We can choose a system of supports as above using only allowed indices and satisfying
```math
I_a\cap I_y\ne\varnothing
 \qquad(a\in M,\ y\in Y).
```
Indeed first reserve a distinct allowed index of $`I_y`$ for each ordered choice $`(a,y)`$, as a private index of $`I_a`$. This is possible greedily because $`L-2b^2-m>m^2`$ for large $`n`$. At most $`m`$ private places have been used per support. There is room for the at most $`m-1`$ pair indices in each support, and we can choose all further indices fresh since $`n-2b^2-m>mL`$.

In each used block there are two cells in distinct parts missing $`S`$ entirely. If $`S`$ meets at most one part, take cells in the other two. If it meets more than one part, it meets at most one cell in each part, since two vertices in different cells of one part and a third in another part would form an induced three-vertex path. Choose two such empty cells. Take a designated copy $`P`$ for these choices distinct from the copy containing $`Y`$ if $`Y`$ is nonempty. The two copies provided for each choice ensure that this is possible.

## Excluding outside witnesses

For $`x\in P`$ every vertex of $`S\cap H`$ has distance two or three from $`x`$. Distance two occurs exactly for vertices in a block of $`I_x`$, since the chosen cells miss $`S`$ and the indices of $`S\cap W`$ were forbidden. Each point of $`S`$ outside $`P`$ has distance three or four from $`x`$, and every point of $`Y`$ has distance three by the support intersections.

In particular, any adjacent pair of vertices of $`S`$ has equal distances from $`x`$ if $`x\notin S`$. Inside a block the distances are constant. Vertices of $`S\cap W`$ have distance three, as do all selected vertices of any block adjacent to one of them. For an edge from a point $`y`$ to a block vertex in $`S`$, we have $`y\in Y`$ and that block was forbidden, so both distances are again three.

Suppose $`x\in P\setminus S`$ and $`d(x,z)=d(x,y)+d(y,z)`$ with $`y,z\in S`$ distinct. They cannot be adjacent. Since $`d(x,y)\ge2`$ and the diameter is at most four, we have
```math
d(x,y)=d(y,z)=2,\qquad d(x,z)=4.
```
The far endpoint $`z`$ is a point. The middle vertex $`y`$ cannot be in $`H`$, since it would lie in a block of $`I_x`$, and $`d(y,z)=2`$ would place the same block in $`I_z`$, forcing $`d(x,z)\le3`$. Thus $`y`$ is a point. Distance two between points requires membership in the same designated copy. Applying this first to $`x,y`$ and then to $`y,z`$ gives $`y,z\in P`$. This proves the transfer and the theorem.
