# Sharp sparse bounds for short common cycles

## Statement

For an edge-containing graph $`G`$, let $`T(G)`$ be the largest number of edges of a subgraph in which any two distinct edges lie on a common simple cycle of length at most eight in that subgraph. Let $`f_4(n,m)`$ be the minimum of $`T(G)`$ over $`n`$-vertex graphs with $`m`$ edges.

**Theorem.** Put $`d=m/n`$. For an absolute constant $`c>0`$,

```math
f_4(n,m)\ge c\left(1+\min\{d,d^4/n\}\right).
```

If $`d=\Theta(n^\alpha)`$ for a fixed $`0\lt\alpha\lt1/3`$, then

```math
f_4(n,m)=\Theta(1+d^4/n).
```

The constants in the second assertion can depend on the exponent and the implicit constants defining the range of $`d`$. The exponent in [Fox and Sudakov's question](https://people.math.ethz.ch/~sudakovb/cycle-connected.pdf) is $`\beta=1-\alpha`$.

## 1. From paths to a short-cycle subgraph

A layered family of paths of length $`r`$ from $`u`$ to $`v`$ has its vertices at each position in a separate set, disjoint from the sets for all other positions. Thus any two of the paths meet their common vertices in the same order.

**Lemma 1.** If a nonempty layered family has $`E`$ distinct edges in its union, the union contains a subgraph with at least $`c_r E`$ edges in which any two distinct edges lie together on an internal cycle of length at most $`2r`$. One can take $`c_1=1`$ and $`c_r=c_{r-1}/(2r)`$ for $`r\ge2`$.

**Proof.** The case $`r=1`$ is immediate. Choose one path $`P`$ as an anchor. Partition the family according to the first internal vertex of $`P`$ encountered, with a separate class for no internal meeting. Include $`P`$ itself in the partition. There are at most $`r`$ classes. At least one class covers $`E/r`$ edges.

If its paths all pass through one internal vertex, either their prefixes to that vertex or their suffixes from it cover at least $`E/(2r)`$ edges. Induct on those shorter paths.

Otherwise take the entire class avoiding the interior of $`P`$, together with $`P`$. Each path of the class forms a cycle with $`P`$. For edges on two paths of the class, split the paths at their common vertices. If both edges can be placed on one path by choosing between the two segments in each interval, use that path and $`P`$. Splicing is simple by layering. The only obstruction is when the two edges require different segments in the same interval. Those segments are internally disjoint and form the required cycle. This proves the lemma.

**Lower bound.** It suffices to treat $`d\ge 8`$, since one edge always works. Take a bipartite subgraph with at least half the edges by a random cut. Repeatedly delete vertices of degree less than $`d/2`$. Some nonempty graph remains, of minimum degree $`\delta\ge d/2`$, since deleting all vertices would remove fewer than $`nd/2`$ edges.

For any directed edge $`xy`$ in this graph consider extensions $`x,y,v`$ with $`v\ne x`$. Call the extension repeated if $`x,v`$ have another common neighbor $`y'`$. For each repeated extension take one path $`x,y',v,y`$. These paths form a layered family, since $`v\ne x`$ and $`y'\ne y`$ and the graph is bipartite. Distinct extensions contribute distinct final edges. If some directed edge has at least $`\delta/4`$ repeated extensions, Lemma 1 gives $`T(G)\ge c_3\delta/4`$.

Otherwise each directed edge has at least $`\delta/2`$ extensions whose endpoints have a unique common neighbor. At each middle vertex $`x`$, choose two distinct neighbors $`y,z`$ in order and one such extension from each of $`xy,xz`$. This produces paths

```math
v,y,x,z,w.
```

Here $`v\ne w`$ by uniqueness. If the remaining graph has $`n'`$ vertices, there are at least $`n'\delta^4/8`$ such ordered paths. Some ordered endpoint pair supports at least $`\delta^4/(8n')`$. For this pair all the middle vertices are distinct, since the middle vertex and endpoints determine both intermediate neighbors. Color the opposite part independently red or blue and keep paths with $`y`$ red and $`z`$ blue. Some coloring keeps at least one quarter. This family is layered and has at least as many distinct edges as paths. Lemma 1 now gives $`T(G)\ge c_4\delta^4/(32n)`$. This proves the first assertion.

## 2. A large hub forces many four-edge paths

Let $`H`$ be bipartite with $`M\ge2`$ edges, no isolated vertices and the required internal short cycles. Write $`a\ge b`$ for its part sizes. Its minimum degree is at least two, since every edge lies on a cycle. Any two distinct vertices lie on one of the short cycles by choosing incident edges. In particular every opposite pair is at distance at most three and every same-side pair is at distance at most four.

Suppose any two distinct vertices have at most $`L`$ simple paths of each length two and three, and at most $`R`$ simple paths of length four. We take $`L,R\ge1`$.

**Lemma 2.** If some vertex has degree at least $`\lambda M`$ for fixed $`\lambda>0`$, then $`M=O_{L,\lambda}(R)`$.

**Proof.** Call the vertex $`v`$. For each neighbor $`y`$ choose another neighbor $`x_y\ne v`$ of $`y`$. The same $`x_y`$ occurs at most $`L`$ times. Thus there is a set $`X`$ of at least $`\lambda M/L`$ distinct choices with distinct assigned $`y(x)`$.

Any two vertices of $`X`$ are at distance at most four in $`H-v`$. Indeed if their common cycle contains $`v`$, its arc through $`v`$ has length at least four since both vertices are on the same side as $`v`$. Use the other arc. When the cycle avoids $`v`$, use its shorter arc.

Every vertex $`w`$ opposite $`v`$ has at most $`L+1`$ neighbors in $`X`$. Each such neighbor gives a path $`v,y(x),x,w`$ unless $`w=y(x)`$, which happens at most once. For $`z`$ on the side of $`v`$ with $`z\ne v`$, let $`s_z`$ count the members of $`X`$ at distance at most two from $`z`$ in $`H-v`$. Then

```math
\sum_z s_z\le |X|+(L+1)M,\qquad
\sum_z s_z^2\ge |X|^2.
```

The first estimate counts two-edge walks via the intermediate vertex. For the second, use a midpoint of a shortest path of length four, or one endpoint for distance zero or two. Some $`z`$ has $`s_z\gg_{L,\lambda} M`$.

Except for $`x=z`$, every member counted at $`z`$ has a path $`x,w,z`$ in $`H-v`$. At most $`L`$ have $`w=y(x)`$, by the bound on common neighbors of $`v,z`$. All others give distinct simple paths $`v,y(x),x,w,z`$, so $`s_z\le 1+L+R`$. This proves Lemma 2.

## 3. A random host below degree $`n^{1/3}`$

Fix $`0\lt\alpha\lt1/3`$, $`\alpha\ne1/4`$. Use a random bipartite graph on two parts as equal as possible with independent edge probability $`p=8d/n`$. Let $`\ell=\log n`$ and $`\gamma=(1-3\alpha)/2>0`$. All estimates here hold with probability tending to one.

The host has at least $`m`$ edges and maximum degree $`O(d)`$ by binomial concentration. The following three uniform estimates will be used.

1. For all subsets of opposite parts of orders $`x,y`$, the edge count is at most
   $`C(pxy+(x+y)\ell)`$ for some absolute constant $`C`$. Indeed, for a binomial variable of mean $`\mu`$ the probability of at least $`s\ge\mu`$ successes is at most $`(e\mu/s)^s`$. Take $`s\ge e^2\mu+4(x+y)\ell`$ and sum over at most $`n^{x+y}`$ choices per size pair.
2. There are no opposite sets of sizes $`a\ge b\ge1`$ such that every vertex of the larger set has two neighbors in the smaller set and
   $`a\ge K b`$, $`n(pb)^2/a\le n^{-\gamma}`$, for a sufficiently large constant $`K=K(\alpha)`$. Indeed the union bound for each size pair is
   $`2n^b(en/a)^a(pb)^{2a}`$, since different vertices of the larger set use independent edges. For $`K>4/\gamma`$ this is at most $`2n^{-\gamma a/2}`$ for large $`n`$. Summing over $`a`$ and the at most $`a`$ choices of $`b`$ gives a vanishing bound.
3. Any two opposite subsets of sizes $`x,y\le d\ell^4`$ span at most $`C_\alpha(x+y)`$ edges. Apply the binomial estimate in step 1 with $`s=C_\alpha(x+y)`$. Now $`epxy/s=O(pd\ell^4)=O(n^{2\alpha-1}\ell^4)`$, so a large constant suffices in the same union bound.

We show that every $`H`$ as in Section 2 in this host has a vertex of degree $`\Omega_\alpha(M)`$. Write $`D`$ for its maximum degree and $`d_x`$ for the degree of a vertex in $`H`$. Counting opposing pairs by edges and the middle edges of three-edge paths gives

```math
ab\le M+\sum_{xy\in E(H)}d_x d_y
\le M+C(pM^2+2MD\ell).
```

For the second inequality sum estimate 1 over the pairs of level sets of vertices of degree at least $`i`$ on the first side and $`j`$ on the second, for $`1\le i,j\le D`$. The sizes of the level sets sum to $`M`$ on either side. Applying estimate 1 again gives

```math
M\le C(pab+2a\ell)
\le O\left((p+p^2M+pd\ell)M+a\ell\right).
```

Here $`p^2M=O(d^3/n)=o(1)`$ since $`M=O(nd)`$. It follows that

```math
a\gg M/\ell,\qquad b\ll (pM+d\ell)\ell.
```

If $`M\ge d\ell^4`$ these estimates imply $`b/a=o(1)`$ and

```math
\frac{n(pb)^2}{a}
\ll np^4 M\ell^3+\frac{np^2d^2\ell^5}{M}
\ll \left(\frac{d^5}{n^2}+\frac{d^3}{n}\right)\ell^5
\le n^{-\gamma}.
```

This contradicts estimate 2 by the minimum degree condition. Hence $`M\lt d\ell^4`$. In this smaller range $`n(pb)^2/a\le np^2 b\le n^{-\gamma}`$, so estimate 2 forces $`a\lt K b`$. Estimate 3 gives $`M=O_\alpha(a+b)`$, whence $`ab\gg_\alpha M^2`$. Using estimate 3 on the same level sets gives $`ab\le M+2C_\alpha MD`$. Thus $`D\gg_\alpha M`$ as required.

It remains to bound path counts in the host. For fixed distinct endpoints the probability of $`j`$ internally disjoint simple paths of length $`r`$ is at most

```math
\frac{(n^{r-1}p^r)^j}{j!},
```

by choosing the paths. For $`r=2,3`$ this is $`o(n^{-2})`$ for a sufficiently large fixed $`j`$ since $`d^3/n`$ decays as a power. The same holds for $`r=4`$ when $`\alpha\lt1/4`$. For $`r=4`$ and $`\alpha>1/4`$ take $`j=\lceil 4e n^3p^4\rceil`$ and use $`j!\ge(j/e)^j`$ to get $`o(n^{-2})`$. These bounds hold simultaneously after a union bound.

To convert from disjoint paths to all simple paths, induct on the length, starting from the bound one for length one. A maximal internally disjoint family meets every path in an internal vertex, when $`r\ge2`$. At each such vertex and position, the prefix and suffix have shorter lengths. If the bound for shorter lengths is $`L`$, the total count is at most $`(r-1)^2 L^2`$ times the maximal family size. Hence the bounds in Section 2 hold with $`L=O_\alpha(1)`$ and $`R=O_\alpha(1+d^4/n)`$. Lemma 2 proves the required upper bound.

## 4. The endpoint $`d=\Theta(n^{1/4})`$

Here we use a bounded-path construction. We give the details because the edge count must have an arbitrary prescribed leading constant and we need simultaneous bounds for paths of lengths two, three and four.

**Lemma 3.** For each fixed $`A>0`$ and all sufficiently large $`n`$, there exists a bipartite graph of order $`n`$ and at least $`A n^{5/4}`$ edges with at most $`B_A`$ simple paths of each length at most four between any two distinct vertices.

**Proof.** Adapt [Conlon's random algebraic method](https://arxiv.org/abs/1411.0856), using the finite-field variety bounds in Lemmas 3 and 5 there. The particular consequence we use is that a common zero set of boundedly many polynomials of bounded degree in boundedly many variables over $`\mathbb F_q`$ has either boundedly many rational points or at least $`q/2`$ rational points for all sufficiently large $`q`$. The bounds depend only on these complexity bounds. Indeed decompose the rational points into a bounded union coming from absolutely irreducible varieties defined over the field. A positive-dimensional one gives the second case by Lang–Weil, and zero-dimensional ones have bounded size.

Choose a prime $`q`$ between $`(n/2)^{1/4}/2`$ and $`(n/2)^{1/4}`$. On two copies of $`\mathbb F_q^4`$, choose three independent uniform polynomials $`P_1,P_2,P_3`$ in the eight coordinates of an ordered left-right pair, of total degree at most $`48`$. Take an arbitrary fixed set $`J\subset\mathbb F_q`$ of size $`h`$, a constant to be chosen. Use the edge condition

```math
P_1(x,y)\in J,\qquad P_2(x,y)=P_3(x,y)=0.
```

On any set of at most $`48`$ distinct pairs the values of one polynomial are independent uniform field elements. The evaluation map is onto by interpolation. For each pair, multiply affine linear factors, one vanishing at each of the other pairs but nonzero at the desired pair, and normalize. Hence the edge probability is $`h/q^3`$ with this same limited independence. Pairwise independence gives variance at most the expected size $`h q^5`$. With probability tending to one the size is at least $`h q^5/2`$, which exceeds $`A n^{5/4}`$ by choosing $`h`$ sufficiently large in terms of $`A`$.

Fix distinct endpoints and one length $`2\le r\le4`$. Write $`Z`$ for the number of simple paths between them of that length. Then $`\mathbb E Z^{12}=O_h(1)`$. Indeed expand over ordered lists of twelve paths. For each of the boundedly many coincidence patterns let $`s`$ count the internal vertices of the union and $`e`$ its edges. The contribution is at most $`q^{4s}(h/q^3)^e`$ by the independence just proved. Each path adding $`t>0`$ new vertices adds at least $`t+1`$ new edges, since the endpoints were fixed from the start. As $`t\le3`$ this gives $`4s\le3e`$, including steps adding no vertices.

The simple paths are covered by boundedly many sets of bounded complexity to which the point-count dichotomy applies. Encode the first edge condition by $`\prod_{j\in J}(P_1-j)=0`$ at each edge. To enforce simplicity, for every pair of positions on the same side choose a coordinate in which the vertices differ. Take the product of the chosen differences and set it times a new variable equal to one. Each valid tuple has a unique value of that variable in the chosen set. The union over coordinate choices covers exactly the simple paths. Consequently either $`Z=O_h(1)`$ or $`Z\ge q/2`$. The probability of the latter is $`O_h(q^{-12})`$. Summing over $`O(q^8)`$ endpoint pairs and the three lengths proves the simultaneous bound. Add isolated vertices to reach order $`n`$.

**Completion.** We prove that the bounded path counts in Lemma 3 force $`T(G)=O_A(1)`$. Consider $`H`$ as in Section 2 with $`L=R=B`$, where $`B\ge1`$ is a common fixed bound. Call a vertex heavy if its degree exceeds $`2B`$.

Every heavy vertex $`v`$ is within distance two of every other vertex on its side. Otherwise some vertex $`z`$ is at distance four. Each neighbor of $`v`$ is at distance at most three from $`z`$, giving a different simple four-edge path from $`v`$ to $`z`$, which is impossible. Also, every heavy vertex on one side is adjacent to every heavy vertex on the other. Indeed if $`v`$ is heavy and $`w`$ is a nonneighbor on the opposite side, every neighbor of $`w`$ gives a distinct three-edge path from $`v`$ to $`w`$, so $`d_w\le B`$.

There are only $`O_B(1)`$ heavy vertices on each side. To bound those on the first side, suppose first there is a heavy vertex $`w`$ on the second. If $`x`$ on the first side misses $`w`$, every heavy vertex on the first side supplies a three-edge path from $`x`$ to $`w`$, by the preceding paragraph. If $`w`$ sees the entire first side, for each $`x`$ there and each neighbor $`y\ne w`$ of $`x`$, choose another neighbor of $`y`$. This gives a three-edge path from $`x`$ to $`w`$ through $`y`$, so $`d_x\le B+1`$.

If there is no heavy vertex on the second side, fix two heavy vertices $`x,x'`$ on the first side, if they exist. Every other heavy vertex $`z`$ shares a neighbor with each. Distinct choices of the two neighbors give a path of length four through $`z`$, so this accounts for at most $`B`$ such $`z`$. Coincident choices put $`z`$ next to one of at most $`B`$ common neighbors of $`x,x'`$, each of degree at most $`2B`$. This proves the claimed bound.

If there is no heavy vertex, bounded degree and diameter at most four give bounded size. Otherwise let $`v`$ be a vertex of maximum degree $`D`$. Its side has size $`O_B(D)`$, by counting vertices within two steps of $`v`$. Only boundedly many of its neighbors are heavy and the others have degree at most $`2B`$. Summing degrees on the side of $`v`$ now gives $`M=O_B(D)`$, again since there are boundedly many heavy vertices. Lemma 2 gives $`M=O_B(1)`$.

This proves the endpoint. In every construction excess edges can be deleted because all cycles witnessing the property must be internal to the selected subgraph. This completes the theorem.
