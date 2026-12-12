# A power loss below square-root degree

**Theorem.** For every fixed $`0\lt\alpha\lt1/2`$ there is $`\eta>0`$ such that for all sufficiently large $`n`$ there is a simple bipartite graph on $`n`$ vertices with $`\lceil n^{1+\alpha}\rceil`$ edges in which every 2-connected subgraph of diameter at most five has

```math
O_\alpha(n^{2\alpha-\eta})
```

edges. In particular this holds for every subgraph whose distinct edges lie pairwise on internal simple cycles of length at most ten.

For the last assertion, the cases of zero or one edge are immediate. Otherwise discard isolated vertices. Any two distinct vertices can be covered by a pair of distinct edges and hence lie on a common cycle of length at most ten. Their distance is at most five. Removing a vertex cannot separate any other two vertices, since they lie on a common cycle.

## Idea

Use a linear hypergraph with long lines, large point degrees and no triangles. The graph has one vertex per line and many copies of each point. A short diameter forces any two selected disjoint lines to have a selected line meeting both. Randomly deleting some lines from the initial hypergraph makes this condition quite restrictive. Most selected lines must go through a few points. If many points carry large families, all these points must lie on one line. That line then gives a cut vertex.

There are two different uses of sparsity. We bound the number of two-line routes between a pair of points, and separately the number of lines joining two disjoint lines. Both estimates concern the retained hypergraph, before a subgraph is selected.

## 1. A supply of lines

Fix a sufficiently large integer $`k`$, say $`k\ge16`$. Let $`r`$ be an integer tending to infinity and put

```math
M=r^k,\qquad Q=(4rM)^k,\qquad
s=\left\lfloor\frac{M^{k-2}}{2k}\right\rfloor,\qquad
D=r^{k^2-2k-20}.
```

We use the arithmetic construction of [Erdős, Frankl and Rödl (1986), §5](https://www.renyi.hu/~p_erdos/1986-17.pdf), based on Behrend’s digit spheres. See also the [large-uniformity version](https://doi.org/10.1002/rsa.70078). We give the parameters because the line size $`r`$ grows. The extra sampling and the obstruction to a large subgraph come in the following sections.

Among the $`M^k`$ vectors in $`\{0,\ldots,M-1\}^k`$, at least $`s`$ have the same squared Euclidean norm, since there are at most $`kM^2+1`$ possible norms. Choose $`s`$ of them and read them as integers with $`k`$ digits in base $`4rM`$. Call this set $`S`$. For $`b_1,b_2,b_3\in S`$ and positive integers $`h,j`$ with $`h+j\le r`$,

```math
hb_1+jb_2=(h+j)b_3\quad\Longrightarrow\quad b_1=b_2=b_3.
```

There are no carries. The corresponding convex combination of two vectors on the sphere cannot lie on it unless the vectors coincide.

Write $`[a]=\{1,\ldots,a\}`$. The points are $`[r]\times[2Q]`$. For each $`a\in[Q], b\in S`$ take the line

```math
L(a,b)=\{(i,a+ib):1\le i\le r\}.
```

The second coordinates are in range since $`rb\lt Q`$. There are $`Qs`$ lines, each with $`r`$ points. Each point lies on at most $`s`$ lines. Two different lines meet in at most one point, a property called linearity.

There is no triangle, meaning three distinct lines meeting pairwise at three distinct points. The first coordinates of the three intersections would be distinct, say $`i_1\lt i_2\lt i_3`$. Label the slopes by the pairs of intersections on each line. Subtracting the second coordinates gives

```math
(i_2-i_1)b_{12}+(i_3-i_2)b_{23}=(i_3-i_1)b_{13}.
```

Equal slopes at an intersection give identical lines, a contradiction.

## 2. Sampling the lines

Retain each line independently with probability $`p=D/s=O_k(r^{-20})`$. Call a retained line meeting both of two disjoint lines a connector. With probability tending to one the following properties hold simultaneously.

1. The number of retained lines lies between $`QD/2`$ and $`2QD`$, and every point belongs to at most $`2D`$ retained lines.
2. For distinct points $`a,b`$, fewer than $`B=D/r^{12}`$ points $`z\notin\{a,b\}`$ have $`a,z`$ and $`z,b`$ on **distinct** retained lines.
3. Every two disjoint original lines have at most $`C=10k^2`$ connectors.
4. There is no family of $`r^3`$ pairwise disjoint original lines in which every pair has a connector.

For property 1, apply binomial concentration and the union bound over the polynomial number of points. All polynomial estimates in $`r`$ have $`k`$ fixed.

For property 2, fix $`a,b`$. There are at most $`rs`$ candidates for $`z`$ before sampling, by considering the lines at $`a`$. Each candidate requires a specific pair of distinct lines, by linearity. A line in such a pair occurs for at most $`r`$ candidates, since it contains $`z`$. If at least $`B`$ candidates work, a greedy choice gives $`t=\lfloor B/(2r)\rfloor`$ with all $`2t`$ required lines distinct. Thus the probability is at most

```math
\binom{rs}{t}p^{2t}
\le \left(\frac{ersp^2}{t}\right)^t
\le \left(\frac{3er^2Dp}{B}\right)^t.
```

The base is $`O_k(r^{-6})`$ and $`t`$ grows as a positive power of $`r`$. Sum over all pairs of points.

For property 3, a connector is specified by a point on each line, giving at most $`r^2`$ possible lines before sampling. The probability that some pair has at least $`C`$ connectors is at most

```math
(Qs)^2(r^2p)^C=o(1).
```

For property 4, fix $`r^3`$ disjoint lines. They have at most $`r^8`$ possible connectors in total. One connector can meet at most $`r`$ of these lines, so at least

```math
\binom{r^3}{2}\bigg/\binom{r}{2}\ge r^4
```

distinct connectors would have to survive. The union bound over families and sets of connectors gives at most

```math
(Qs)^{r^3}(r^8p)^{r^4}=o(1).
```

Fix a choice satisfying all four properties.

## 3. The incidence graph and its active lines

Make one left vertex for each retained line and $`D/r`$ right vertices for each point. A line is adjacent to every copy of each point it contains. This is a simple bipartite graph. Each left vertex has degree $`D`$. The number $`N`$ of vertices and the number $`m`$ of edges satisfy

```math
2QD\le N\le4QD,\qquad QD^2/2\le m\le2QD^2.
```

Consider a 2-connected subgraph $`H`$ of diameter at most five. Let $`\mathcal F`$ consist of its left vertices, regarded as lines. Use their full point sets even if $`H`$ omits some incidences. Two disjoint lines of $`\mathcal F`$ have a connector **in $`\mathcal F`$**. Indeed their distance in $`H`$ is even and at most five, so it must be four and the middle vertex is the connector.

Write $`d_{\mathcal F}(a)`$ for the number of lines of $`\mathcal F`$ containing a point $`a`$. Call $`a`$ heavy if $`d_{\mathcal F}(a)\ge D/r^7`$. By property 4 a maximal disjoint family in $`\mathcal F`$ has fewer than $`r^3`$ lines. Its union of fewer than $`r^4`$ points meets every member of $`\mathcal F`$. Thus the number of lines of $`\mathcal F`$ containing **no** heavy point is at most

```math
r^4 D/r^7=D/r^3.
```

**Claim 1.** If $`a`$ is heavy and $`L\in\mathcal F`$ does not contain $`a`$, some line of $`\mathcal F`$ through $`a`$ meets $`L`$.

Suppose otherwise. For each $`T\in\mathcal F`$ through $`a`$, take a connector $`R\in\mathcal F`$ between $`T`$ and $`L`$. By assumption $`R`$ avoids $`a`$. Write $`z`$ for the intersection with $`T`$ and $`b`$ for the intersection with $`L`$. Property 2 for $`a,b`$ gives fewer than $`B`$ possible $`z`$ per $`b`$, since the lines $`T,R`$ are distinct. The points $`a,z`$ determine $`T`$. Thus $`d_{\mathcal F}(a)\le rB\lt D/r^7`$, a contradiction.

**Claim 2.** Every two distinct heavy points lie on a common member of $`\mathcal F`$.

Otherwise, for heavy $`a,b`$ and every line $`T\in\mathcal F`$ through $`a`$, Claim 1 supplies a different line through $`b`$ meeting $`T`$. The intersection is different from $`a,b`$ and determines $`T`$ together with $`a`$. Property 2 gives at most $`B`$ such lines $`T`$, a contradiction.

**Claim 3.** There are at most $`C`$ heavy points.

Suppose there are more. They lie on a single line $`L_0\in\mathcal F`$ by Claim 2 and the absence of triangles. If $`L\in\mathcal F`$ is disjoint from $`L_0`$, Claim 1 gives a connector between these lines through each heavy point. The connectors are distinct by linearity, violating property 3.

Hence every other member of $`\mathcal F`$ meets $`L_0`$. Group these lines by their point of intersection with $`L_0`$. Lines in different groups cannot meet, since otherwise they and $`L_0`$ form a triangle. At least two groups are nonempty by heaviness. Removing the single vertex $`L_0`$ from $`H`$ therefore separates these groups. A path between groups would have to use a point shared by lines of different groups. This contradicts 2-connectivity.

## 4. Counting the edges

The lines containing heavy points contribute at most $`2CD`$ incidences with heavy points, by property 1 and Claim 3. There are at most $`D/r^3`$ remaining lines. A nonheavy point belongs to at most one line containing a heavy point. Indeed this follows from linearity if there is just one heavy point. If there are several, they lie on one line by Claim 2 and the absence of triangles. Two lines through different heavy points cannot meet off that line, and a second line through a heavy point cannot meet it again.

Each right vertex used in $`H`$ has at least two different left neighbors. Consequently every nonheavy point used by $`H`$ belongs to at least one line containing no heavy point. There are at most $`r(D/r^3)=D/r^2`$ incidences with these latter lines. At most that many further incidences at used nonheavy points can come from lines containing a heavy point. Allowing all $`D/r`$ copies at each counted incidence gives

```math
e(H)\le(2CD+2D/r^2)D/r=O_k(D^2/r).
```

This argument counts incidences in the full lines, but uses only paths in $`H`$ for the diameter and separation conditions.

## 5. All graph orders and exponents

Write $`\lambda=k^2-2k-20`$ and $`\nu=k^2+k+\lambda`$. The construction has $`N=\Theta_k(r^\nu)`$ and $`m/N\ge D/8=r^\lambda/8`$. Since $`\lambda/\nu\to1/2`$, choose $`k`$ so that $`\alpha\lt\lambda/\nu`$. Given $`n`$ set $`r=\lceil(32n^\alpha)^{1/\lambda}\rceil`$. Then $`N=o(n)`$.

Take $`\lfloor n/N\rfloor`$ disjoint copies and isolate the remaining vertices. At least half of the vertices are in the copies, so there are at least $`2n^{1+\alpha}`$ edges. Delete edges down to the requested count. Every 2-connected subgraph of diameter at most five still lies in one original copy and is a subgraph of that copy with the same internal distances. The last bound is

```math
O_k(D^2/r)=O_\alpha(n^{2\alpha-\alpha/\lambda}).
```

Thus $`\eta=\alpha/\lambda`$ works. The floor convention follows by deleting one additional edge if necessary.
