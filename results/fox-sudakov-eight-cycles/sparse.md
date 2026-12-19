# Sharp sparse bounds for short common cycles

## Statement

For an edge-containing graph $`G`$, let $`T(G)`$ be the largest number of edges of a subgraph in which any two distinct edges lie on a common simple cycle of length at most eight in that subgraph. Let $`f_4(n,m)`$ be the minimum of $`T(G)`$ over $`n`$-vertex graphs with $`m`$ edges.

**Theorem.** Put $`d=m/n`$. For an absolute constant $`c>0`$,

```math
f_4(n,m)\ge c\left(1+\min\{d,d^4/n\}\right).
```

If $`d=\Theta(n^\alpha)`$ for a fixed $`0\lt\alpha\le1/3`$, then

```math
f_4(n,m)=\Theta(1+d^4/n).
```

The constants in the second assertion can depend on the exponent and the implicit constants defining the range of $`d`$. The exponent in [Fox and Sudakov's question](https://people.math.ethz.ch/~sudakovb/cycle-connected.pdf) is $`\beta=1-\alpha`$.

## 1. From paths to a short-cycle subgraph

A layered family of paths of length $`r`$ from $`u`$ to $`v`$ has its vertices at each position in a separate set, disjoint from the sets for all other positions. Thus any two of the paths meet their common vertices in the same order.

**Lemma 1.** If a nonempty layered family has $`E`$ distinct edges in its union, the union contains a subgraph with at least $`c_r E`$ edges in which any two distinct edges lie together on an internal cycle of length at most $`2r`$. One can take $`c_1=1`$ and $`c_r=c_{r-1}/(2r)`$ for $`r\ge2`$.

**Proof.** The case $`r=1`$ is immediate. Choose one path $`P`$ as an anchor. Partition the family according to the first internal vertex of $`P`$ encountered, with a separate class for no internal meeting. Include $`P`$ itself in the partition. There are at most $`r`$ classes. At least one class covers $`E/r`$ edges.

If the class was defined by an internal meeting, either their prefixes to that vertex or their suffixes from it cover at least $`E/(2r)`$ edges. Induct on those shorter paths.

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

## 3. Random hosts through degree $`n^{1/3}`$

Fix $`0\lt\alpha\le1/3`$, $`\alpha\ne1/4`$. Use a random bipartite graph on two parts as equal as possible with independent edge probability $`p=8d/n`$. Let $`\ell=\log n`$. Constants may depend on the fixed density parameters.

### Path estimates in the host

The host has at least $`m`$ edges and maximum degree at most $`C d`$ with probability tending to one, by binomial concentration. We use the binomial upper tail $`(e\mu/s)^s`$ at thresholds $`s\ge\mu`$ for mean $`\mu`$. With probability tending to one the following hold simultaneously for all distinct endpoints.

* Codegrees are bounded by a constant, since $`np^2=O(n^{-1/3})`$.
* There are $`O(\ell)`$ simple paths of length three, and only $`O(1)`$ when $`\alpha\lt1/3`$. Expose the neighborhoods of the two opposite endpoints. The simple paths use edges between the resulting neighbor sets after excluding the endpoints. These edges have not been exposed and the conditional mean is at most $`C^2d^2p`$ on the degree bounds for these endpoints. This is bounded, and decays as a power if $`\alpha\lt1/3`$.
* There are $`O(1+d^4/n)`$ simple paths of length four. For same-side endpoints expose their neighborhoods. Each possible middle vertex distinct from them needs edges to two distinct neighbors, one in each exposed set. These events are independent across possible middle vertices, with probabilities at most $`C^2d^2p^2`$ on the endpoint degree bounds. The mean number of such vertices is $`O(d^4/n)`$. Each supplies only boundedly many choices of a path on the codegree bound.

In each case choose the implied constants to make the failure probability for one pair $`o(n^{-2})`$, apart from the degree and codegree exceptions already bounded. In the last estimate the mean bound grows or decays as a power, since $`\alpha\ne1/4`$.

### Restricting the smaller side

First, with probability tending to one there are no two opposite sets of size $`s=\lceil K\ell\rceil`$ with the following property. There are no edges between the two sets and every opposing pair has a three-edge path whose internal vertices are private neighbors of its respective endpoints. Here private means adjacent to just that one selected vertex on the relevant side. We only need this assertion on the maximum degree bound.

Indeed, for fixed sets expose all edges incident with the selected vertices. The private neighbor sets are disjoint on each side. When there are no edges between the selected sets, all $`s^2`$ tests for an edge between corresponding private neighbor sets are independent conditional on this exposure. Each succeeds with probability at most

```math
1-(1-p)^{C^2d^2}\le 1-\varepsilon
```

for some constant $`\varepsilon>0`$, since $`pd^2=O(1)`$. Choose $`K`$ so large that $`n^{2s}(1-\varepsilon)^{s^2}=o(1)`$.

It follows that every $`H`$ as in Section 2 has $`b\le d\ell^4`$. Otherwise sample $`s`$ vertices without replacement from each side of $`H`$ independently. The probability of any host edge between the two samples is $`O(s^2 d/b)`$. For each opposite pair of vertices in $`H`$ nonadjacent in the host, preselect one three-edge path. Conditional on such a pair being sampled, the chance of a further sampled vertex spoiling privacy of either internal vertex is $`O(sd/b)`$ by the host degree bound. Thus the chance of any failure is $`O(s^3d/b)=o(1)`$. This would give the two forbidden sets.

We also have the following simultaneous sparsity estimate with probability tending to one. Opposite sets of sizes $`x,y`$ with $`\min(x,y)\le d\ell^4`$ span at most $`C_0(x+y)`$ edges. In the binomial bound take $`s'=C_0(x+y)`$. Then $`epxy/s'=O(pd\ell^4)`$ decays as a power of $`n`$, so a large constant $`C_0`$ suffices to sum over at most $`2n^{x+y}`$ choices at each size.

Apply this to $`H`$, so $`M\le C_0(a+b)`$. Write $`D`$ for its maximum degree and $`d_x`$ for degrees in $`H`$. Count all opposing pairs by edges and the middle edges of three-edge paths, obtaining

```math
ab\le M+\sum_{xy\in E(H)} d_xd_y\le M+2C_0 MD.
```

For the second bound sum the sparsity estimate over the pairs of level sets of degree at least $`i`$ on one side and $`j`$ on the other, for $`1\le i,j\le D`$. On either side the sizes of the level sets sum to $`M`$. Consequently $`b=O(D)=O(d)`$.

### Below the boundary

If $`\alpha\lt1/3`$, we must also have $`a=O(b)`$ with probability tending to one, simultaneously for all $`H`$. Fix a constant $`C_1`$ bounding $`b/d`$ above. Opposite sets of orders $`a\ge b`$, $`b\le C_1d`$, in which each vertex of the larger set has at least two neighbors in the smaller set, have union bound at most

```math
2n^b(en/a)^a(pb)^{2a}.
```

Here $`en(pb)^2/a=O(d^3/n)`$ decays as a power. Summing the bound over $`a\ge C_2 b`$ gives $`o(1)`$ for a sufficiently large constant $`C_2`$. The minimum degree condition therefore gives $`M=O(b)=O(D)`$. Lemma 2 and the path estimates prove the required bound.

### At the boundary $`\alpha=1/3`$

Now $`n=\Theta(d^3)`$, $`p=\Theta(d^{-2})`$, and our target is $`O(d)`$. Write $`A,B`$ for the sides of $`H`$, of sizes $`a,b`$, respectively. We still have $`b\le C_1d`$. The preceding union bound gives $`a\le d\ell^2`$ with probability tending to one. Indeed at $`a\ge d\ell^2`$ its parenthesized base after extracting $`2n^b`$ is $`O(1/\ell^2)`$, and $`b=O(d)`$.

Fix $`\tau=1/20`$. We use one additional uniform estimate. For any $`B`$ of size at most $`C_1d`$ and $`Y\subset B`$ of size at most $`d^{1-\tau/2}`$, at most $`C_3d`$ opposite vertices have two distinct neighbors in $`B`$ with at least one in $`Y`$. Indeed for fixed sets the events are independent over opposite vertices, with mean count at most $`np^2|B||Y|=O(d^{1-\tau/2})`$. The binomial tail at $`C_3d`$ beats the $`\exp(O(d\log n))`$ choices of sets for a sufficiently large constant $`C_3`$.

In $`H`$ put

```math
Z=\{z\in A:d_z>d^{1-3\tau}\}.
```

Then $`|Z|=O(d^{3\tau}\ell^2)`$ since $`M=O(a)=O(d\ell^2)`$. Exclude from $`B`$ those vertices of degree greater than $`d^\tau`$ and those with more than $`2C_0`$ neighbors in $`Z`$. The first group has size $`O(d^{1-\tau}\ell^2)`$. The second has size at most $`|Z|`$ by the sparsity estimate. Their union $`Y`$ thus satisfies $`|Y|\le d^{1-\tau/2}`$ for large $`n`$.

Discard from $`A`$ all vertices touching $`Y`$ and all of degree greater than $`2C_0`$. The former account for $`O(d)`$ vertices by the extra uniform estimate and minimum degree. The latter number at most $`b`$ by sparsity. Call the remainder $`X`$. We have $`|X|\ge a-O(d)`$. Each vertex of $`X`$ has bounded degree and each of its neighbors sees only boundedly many members of $`Z`$.

Count ordered pairs of distinct members of $`X`$. Only $`O(Md^\tau)`$ share a neighbor, by summing squares of the numbers of neighbors in $`X`$ over $`B\setminus Y`$. For $`z\in A\setminus Z`$, at most $`d_z d^\tau`$ members of $`X`$ are joined to it by a two-edge path. The number of pairs linked by any four-edge path with such a middle vertex is at most

```math
\sum_{z\in A\setminus Z} (d_z d^\tau)^2
\le M d^{1-\tau}.
```

Every remaining pair must lie on an eight-cycle as opposite vertices. Each of the two arcs has length four, since no common neighbor exists. The arcs have **distinct** middle vertices $`z,z'\in Z`$. Moreover each endpoint in $`X`$ is itself the middle of a simple four-edge path from $`z`$ to $`z'`$, by following the cycle the other way around.

For each unordered pair $`\{z,z'\}\subset Z`$ count such possible middle vertices in $`X`$ by $`m_{zz'}`$, allowing all simple paths in $`H`$. The path estimate gives $`m_{zz'}=O(d)`$. Also $`\sum m_{zz'}=O(|X|)`$ because every $`x\in X`$ has only boundedly many choices of the two neighbors and their respective neighbors in $`Z`$. Thus the remaining pairs number at most $`\sum m_{zz'}^2=O(d|X|)`$. Altogether $`|X|(|X|-1)=O(ad)`$. As $`|X|\ge a-O(d)`$, we get $`a=O(d)`$ and $`M=O(d)`$. This uses the common-cycle condition in an essential way.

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
