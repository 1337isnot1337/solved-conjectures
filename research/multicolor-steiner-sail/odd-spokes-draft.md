# Odd spoke counts in block colorings of Steiner triple systems

**Unreviewed research draft for [issue #852](https://github.com/1337isnot1337/solved-conjectures/issues/852).** This argument concerns a parity bound. The [multicolor sail problem](README.md) remains open. The limit argument and its use of the distinguished block distribution still need independent review.

Fix a positive integer $t$. For a block $T$ of a Steiner triple system and a point $p$ outside it, let $j(p,T)$ count the points $x$ of $T$ for which the block on $px$ has the color of $T$. Write $D$ for the number of pairs with $j(p,T)$ odd.

**Proposed bound.** There is $c_t>0$ such that every $t$-coloring of the blocks of every sufficiently large Steiner triple system of order $n$ satisfies $D\ge c_t n^3$.

In particular a coloring with no monochromatic sail must have a positive density of point-block pairs with exactly one matching spoke. The theorem alone does not force three matching spokes. It excludes every asymptotically odd-free coloring, including ones where a bilinear alternating form on a binary vector space accounts for each color's incidences.

## From the parity condition to approximate symmetries

Suppose otherwise, so there is a sequence with $n\to\infty$ and $D=o(n^3)$. Color every pair by its block. Fix a color $c$ and write $A$ for its zero-diagonal adjacency matrix. Let $\sigma_x$ swap the two other vertices of each $c$-block through $x$ and fix every remaining vertex. Define the bit
```math
 L_x(y,p)=A(\sigma_x y,p)\oplus A(y,p)\oplus A(x,y)A(x,p),
```
where $\oplus$ denotes addition modulo two. It vanishes outside the $c$-neighbors $y$ of $x$, and otherwise is the parity of the spoke count from $p$ to the block through $xy$. When $p$ belongs to this block the count is two. Thus $\sum_{x,y,p}L_x(y,p)\le 6D$. The identity
```math
 A(\sigma_x y,\sigma_x p)\oplus A(y,p)=L_x(y,\sigma_x p)\oplus L_x(p,y)
```
follows from $A(x,\sigma_x p)=A(x,p)$. Write $d_n(y)$ for its $c$-degree divided by $n$. Summing the resulting discrepancy bound and permuting the roles of the vertices of each ordered $c$-block gives
```math
 \sum_{x,y}A(x,y)\lvert d_n(x)-d_n(y)\rvert
 =\sum_{x,y}\lvert d_n(\sigma_x y)-d_n(y)\rvert
 \le 12D/n=o(n^2).
```

## A limit retaining the distinguished block triangles

Pass to a subsequence and use common relabelings on the unit interval so the $t$ adjacency step functions converge in cut norm to symmetric measurable kernels $W_c$ in $[0,1]$. They sum to one almost everywhere since the diagonal cells have total area $1/n$. Here is a direct compactness argument. Starting from the trivial partition in each finite system, refine in successive stages $k$ until all kernels differ in cut norm by at most $1/k$ from their cell averages. If there is a violation, split every part by the two witnessing vertex sets. The sum of squared $L^2$ norms of the cell averages increases by at least $1/k^2$ by orthogonal projection, and is bounded by $t$. The witnesses can be taken to be unions of vertex cells by bilinearity. Thus every stage uses boundedly many parts, uniformly in $n$. Order the parts and their children, padding with empty parts, so all parts are intervals after ordering the vertices. One can stop the construction at stage $n$ in system $n$. Along a diagonal subsequence all part sizes as proportions and all cell averages at fixed stages converge. At each fixed stage the step functions converge in $L^1$ to the corresponding step functions on the limiting intervals. These latter functions are consistent averages under coarsening, so their orthogonal successive differences have summable squared norms. Their $L^2$ limits give the desired cut limits by the triangle inequality.

Fix $c$ again and write $W=W_c$, $A_n$ for its step functions, and $`d(x)=\int W(x,p)\,dp`$. Attach mass $1/n^2$ to each ordering of every $c$-block and spread it uniformly over the three corresponding vertex cells, obtaining a finite measure $\nu_n$ on $[0,1]^3$. Pass to a common subsequence so these measures converge weakly for every color. Write $\nu$ for this color's limit. All pair marginals of $\nu_n$ have density $A_n$, and hence all pair marginals of $\nu$ have density $W$, by cut convergence and continuous approximation by rectangle step functions. In particular all one- and two-coordinate marginals have density at most one, uniformly including in the limit. Integrals of bounded measurable functions of any two coordinates therefore converge, by $L^1$ approximation by continuous functions. This remains true for absolute values of sums of several such functions, even if the functions vary with $n$ and converge in $L^1$.

The degree functions converge in $L^1$ by cut convergence. Consequently $d(x)=d(y)=d(z)$ for $\nu$-almost every $(x,y,z)$, by the discrepancy bound above. Set $U_n=1-2A_n$ and $U=1-2W$. For each indicator $f$ of an interval with rational endpoints the functions
```math
 \int f(p)U_n(z,p)\,dp,
 \qquad
 \int f(p)U_n(x,p)U_n(y,p)\,dp
```
converge in $L^1$ to the analogous expressions for $U$. For the product subtract one factor at a time, fixing the other row. The $L^1$ error in the varied row is at most four times the cut norm of $U_n-U$, since cut norm bounds integrals against products of functions bounded by one in absolute value up to this factor.

In the finite system the integral against $\nu_n$ of the absolute difference of the displayed functions is at most $12D/n^3$, by the definition of parity discrepancy. Passing to the limit and using the countable determining intervals yields
```math
 U(z,p)=U(x,p)U(y,p)
```
and both cyclic rotations for $\nu$-almost every triple and Lebesgue-almost every $p$. No absolute continuity of the triple law is used.

## Classifying the kernels

Three real numbers satisfying these three cyclic equations are all zero or all in $`\{-1,1\}`$. By the marginal laws, for almost every $x$ of positive degree, $W(x,p)$ takes only the values $0,1/2,1$ almost everywhere. Zero-degree rows vanish almost everywhere. Moreover, along almost every positive edge $W(x,y)>0$ the two rows of the indicator $H=\mathbf 1_{W=1/2}$ agree almost everywhere. Integrating the equation for $U$ and using equality of degrees also gives along those edges
```math
 \int W(x,p)W(y,p)\,dp=d(x)/2.
```

Every nonzero row of $H$, up to null sets, belongs to a positive-measure class of identical rows, since its neighbors have the same row. The row map into $L^1$ is measurable, and there are only countably many positive-measure classes. For any such class $B$ of nonzero rows, the common support is contained in $B$ up to null sets. Symmetry then forces $H=1$ almost everywhere on $B^2$, because there the value depends only on the second variable and equally only on the first. No positive $W$-edges leave $B$, by agreement of $H$-rows along those edges. We have obtained disjoint components on which the kernel is identically $1/2$.

At least one color must possess such a component. Otherwise every color kernel is zero-one almost everywhere, and the integral identity shows that on a positive $c$-edge the $L^1$ distance between the two $W_c$-rows is $d(x)$. Choose $\delta>0$ and a positive-measure set of points such that in each color their degree is either zero or at least $\delta$. This is possible by taking a countable sequence of thresholds tending to zero. By separability of the finite product of row spaces there is a positive-measure subset on which the row diameters are strictly less than $\delta$ in every color. Almost every pair there has no color, a contradiction.

Take a component $B$ of color $c$ with value $1/2$. Almost every pair in $B$ belongs to a component of value $1/2$ in exactly one further color, since the kernels sum to one. Intersect those other components with $B$. The resulting countably many sets are disjoint up to null sets, since a positive overlap would give at least three half contributions on its square. Their squares must cover $B^2$ up to null sets. Thus one component $B'$ of another color $b$ contains $B$ up to a null set. Applying the same argument to $B'$ shows the additional component covering it must be $B$ itself, since it already covers $B^2$ in color $c$. Thus $B=B'$ modulo null sets.

## The two-color contradiction

For either color $b,c$, the limiting measure of ordered blocks in $B^3$ is $\lvert B\rvert^2/2$, by the pair marginal and absence of edges leaving $B$. This mass converges from the finite systems by approximation using bounded one-coordinate densities. The number of other-colored pairs there, scaled by $n^2$, tends to zero by cut convergence. To avoid any boundary issue, weight each vertex by the fraction of its cell lying in $B$, and a tuple by the product of its vertex weights. These statements concern the corresponding weighted counts.

Choose independently an ordered $b$-block and an ordered $c$-block with these weights. Each choice has total weight of order $n^2$, so every particular block has probability $O(n^{-2})$ and each specified vertex in any position has probability $O(1/n)$ times its weight. With probability tending to one the blocks are disjoint, all nine cross pairs have one of the two colors, and every one of the six cross point-block pairs has even spoke count, by the other-color estimate and $D=o(n^3)$. But in the three-by-three cross array, the rows indexed by the $b$-block then have even numbers of $c$ entries, while columns have even numbers of $b$ entries and hence odd numbers of $c$ entries. This contradiction proves the theorem.
