# The ordinary eight-cycle bound fails below square-root degree

**Theorem.** For each fixed $`0\lt\alpha\lt1/2`$ there is an $`\eta>0`$ such that for all sufficiently large $`n`$ there is a bipartite graph on $`n`$ vertices with $`\lceil n^{1+\alpha}\rceil`$ edges in which every internally $`C_8`$-connected subgraph has at most

```math
O_\alpha(n^{2\alpha-\eta})
```

edges. Here internally $`C_8`$-connected means every two distinct edges lie on a common simple cycle of length at most eight in the subgraph. We impose no additional condition on adjacent edges.

This rules out the proposed quadratic-in-average-degree guarantee in [Fox and Sudakov, p. 1061](https://people.math.ethz.ch/~sudakovb/cycle-connected.pdf), for all fixed $`\beta=1-\alpha>1/2`$. The new interval beyond the [sharp sparse estimate](sparse.md) is $`1/2\lt\beta\lt2/3`$.

The construction replaces each vertex of a high-girth graph by copies indexed by a pair of polynomials. Each base edge allows shifts in its own subspace. Two facts drive the proof.

* An internal short-cycle subgraph projects to a tree of radius at most two. A large such tree would force a nonzero polynomial coming from two neighbors of a leaf to vanish at too many prescribed points.
* Even a single base edge could in principle carry many edges of the subgraph. We thin the graph at random so that among the affine cosets on each base edge only one can have many active labels at both ends. The three-edge paths required within the subgraph give the necessary constraints.

## 1. The spaces of allowed shifts

Fix an integer $`k\ge2`$. Let $`p`$ tend to infinity through primes. Write $`F=\mathbb F_p`$, and let $`P_j`$ be the space of homogeneous polynomials of degree $`j`$ in three variables over $`F`$. Put

```math
r=\binom{k+1}{2},\quad R=\binom{k+2}{2},\quad
D=p^r,\quad W=P_k\times P_k,\quad
a=\frac{1}{8R},\quad f=\lfloor p^a\rfloor.
```

Thus $`\dim P_{k-1}=r`$, $`\dim P_k=R`$. We use colors $`1,\ldots,2f`$, viewed also as distinct field elements.

**Choice of lines.** There are $`2f`$ distinct projective lines with linear equations $`\ell_i=0`$ in the projective plane over $`F`$ such that for **any** $`R`$ disjoint pairs of colors, the only member of $`P_k`$ vanishing at all $`R`$ pairwise intersection points is zero. Here disjoint means no color occurs twice in the list of pairs.

To see this, choose independent uniform projective lines. Repetitions have probability $`O(f^2/p^2)`$. Fix one list of disjoint pairs and condition only on different lines within each pair. Their intersections are independent uniform projective points by symmetry. Choose any nonzero representatives for evaluation. Expose these points sequentially. As long as fewer than $`R`$ evaluations have been exposed, choose any nonzero member of $`P_k`$ annihilated by all of them. If the next evaluation is dependent on its predecessors, that polynomial must vanish at the new point. The probability of this event is at most $`2k/p`$, since a nonzero polynomial of degree $`k`$ has at most $`kp^2`$ zeros in $`F^3`$ by the polynomial root bound, and vanishing is invariant under nonzero rescaling. A union bound costs at most $`(2f)^{2R}2Rk/p=o(1)`$ in addition to the probability of repetitions. This proves the choice.

Define the subspaces and projections

```math
L_i=\{(A,iA): A\in \ell_i P_{k-1}\}\subset W,\qquad
\pi_i(B,C)=C-iB.
```

Each $`L_i`$ has size $`D`$. Distinct ones intersect only in zero. In $`W/L_i`$ write $`V_j`$ for the image of $`L_j`$ for $`j\ne i`$, with the fixed $`i`$ suppressed. The map $`\pi_i`$ factors through this quotient and is injective on each $`V_j`$, with image $`\ell_j P_{k-1}`$. Consequently

1. Every nonzero coset in $`W/L_i`$ belongs to at most $`k`$ of the $`V_j`$. If it belongs to one, its image under $`\pi_i`$ is nonzero and must be divisible by every corresponding distinct linear factor.
2. For distinct $`j,h\ne i`$, $`|V_j\cap V_h|\le p^{r-k}`$. Indeed the image must be divisible by $`\ell_j\ell_h`$ and $`\dim P_{k-2}=r-k`$.

One useful consequence is the following bound on sets of cosets.

**Lemma 1.** If $`\mathcal C\subset W/L_i`$ has all its nonzero differences in the union of the $`V_j`$, then $`|\mathcal C|\le D`$.

**Proof.** This holds if the set is empty or contained in any translate of a single $`V_j`$. Otherwise fix $`c_0\in\mathcal C`$. For each $`j`$ choose $`c_j\in\mathcal C`$ outside $`c_0+V_j`$. Every member in $`c_0+V_j`$ belongs to some $`c_j+V_h`$ with $`h\ne j`$. Two such translates intersect in at most $`p^{r-k}`$ points. Sum over the indices. The bound is $`(2f)^2p^{r-k}\le D`$.

## 2. Projection to a tree

Take a simple bipartite base graph $`B`$ of girth at least ten, with $`f^9`$ vertices per side, maximum degree at most $`f`$ and at least $`f^{10}/2`$ edges. For existence take a maximal graph subject to the first three conditions. If the edge count were smaller, more than half of each side would have degree less than $`f`$. A vertex sees at most $`1+f+\cdots+f^7`$ vertices within seven steps, so for large $`f`$ one could join two unsaturated vertices at distance greater than seven without creating a cycle of length at most eight. Give the edges a proper coloring with the $`2f`$ colors, greedily.

Replace each base vertex $`v`$ by the vertices $`(v,x)`$, $`x\in W`$. Over a base edge $`e=uv`$ of color $`i`$, permit an edge between $`(u,x)`$ and $`(v,y)`$ exactly when $`x-y\in L_i`$. For now any subset of the permitted edges may be taken.

Let $`H`$ be an internally $`C_8`$-connected subgraph with at least two edges, discarding isolated vertices. All its vertices have degree at least two. Any two vertices are on a common short cycle by picking incident edges. Hence the diameter is at most four and opposite pairs are at distance at most three.

The projection $`T`$ formed by the base edges used by $`H`$ is connected and has diameter at most four. It is a tree. Indeed a breadth-first tree rooted at any vertex has depth at most four, so an extra edge would yield a cycle of length at most nine. Choose a center of $`T`$, with all vertices within two steps. Call a two-edge path outward from the center a turn and record its two colors in order.

**Lemma 2.** The tree $`T`$ has $`O_k(f)`$ edges.

**Proof.** If there is no turn this is immediate. Otherwise fix one with colors $`i,c`$ and let $`b`$ be its intermediate base vertex. Choose an active vertex over its leaf. All its neighbors in $`H`$ are over $`b`$, so we may choose two with different labels $`y,y'`$. Then $`0\ne y-y'\in L_c`$. In particular

```math
P=\pi_i(y-y')\in P_k
```

is nonzero, because $`c\ne i`$.

Consider another turn on a different arm, with colors $`j,h`$. Choose an active vertex of label $`x`$ above that leaf. Each chosen vertex over $`b`$ is on the opposite side from it, and therefore reaches it in at most three steps. The projection must follow the unique length-three path in $`T`$. Consequently both $`y-x`$ and $`y'-x`$ are in $`L_i+L_j+L_h`$. Subtracting and applying $`\pi_i`$ shows that $`P`$ vanishes at the intersection of $`\ell_j=0`$ and $`\ell_h=0`$.

By the choice of lines these other turns have no $`R`$ pairwise color-disjoint members. The fewer than $`2R`$ colors of a maximal disjoint collection thus meet every such turn. A single color occurs first on at most $`f`$ turns since it specifies at most one arm. It occurs second on at most $`f`$ turns, once per arm. Adding the at most $`f`$ turns on the original arm and the at most $`f`$ edges incident with the center proves Lemma 2.

## 3. Controlling a single base edge

Fix a base edge $`e=uv`$ of color $`i`$, with $`u`$ on the left. Its permitted edges split into complete bipartite graphs, one on the two copies of each coset of $`L_i`$. Call a coset active at $`e`$ if $`H`$ uses an edge there, and count only endpoints of such edges when discussing activity at this base edge.

Take two different active cosets $`C,C'`$, an active label $`x\in C`$ at $`u`$ and an active label $`y\in C'`$ at $`v`$. They cannot be joined by an edge. Hence there is a path of length three in $`H`$ between them. In the base tree a walk of length three between adjacent vertices either goes back and forth on their edge or makes a two-step excursion at one end of it. The first case cannot change the coset. In the second case the colors are $`i,j,j`$ or $`j,j,i`$ for some $`j\ne i`$. It follows that $`C'-C\in V_j`$. By Lemma 1 at most $`D`$ cosets are active at $`e`$.

For each possible color $`j`$ there is a unique $`t_j\in L_j`$ representing the difference $`C'-C`$, by the trivial intersection of $`L_j`$ with $`L_i`$. There are at most $`k`$ such colors. For the first walk pattern the initial edge over $`e`$ must have labels $`(x,y-t_j)`$. For the second pattern the final edge over $`e`$ must have labels $`(x+t_j,y)`$. Thus at least one edge on the following list must be present.

```math
(x,y-t_j),\qquad (x+t_j,y)
\qquad (j\ne i,\ C'-C\in V_j).
```

We may include both patterns and all the possible colors on this list, even if the appropriate incident edge of that color is absent in the base.

**Lemma 3.** Put $`b=a/4`$. Retain each permitted edge of the entire graph independently with probability $`p^{-b}`$. With probability tending to one, for every choice of $`H`$ and every $`e`$, at most one active coset has at least $`s`$ active labels at each endpoint, for a constant $`s=s(k)`$.

**Proof.** Fix the base edge, two different cosets, $`s`$ distinct labels at $`u`$ in the first and $`s`$ at $`v`$ in the second. For each of the $`s^2`$ pairs consider the list just displayed. If any list is empty the required paths are impossible. Otherwise each list has size at most $`2k`$. Each edge occurs on at most $`2k`$ lists, since the translations for a fixed color and pattern are injective on the pairs. Greedy selection gives at least $`s^2/(4k^2)`$ disjoint lists. The probability all the lists are hit is therefore at most

```math
(2k p^{-b})^{s^2/(4k^2)}.
```

There are at most $`n_p^{2s}`$ choices, where $`n_p=2f^9 p^{2R}`$ is the order of the graph. Indeed the two ordered tuples of lifted vertices determine the base edge and both cosets. Choose $`s`$ so that $`b s^2/(4k^2)>2s(2R+9a)`$. The union bound tends to zero. Two cosets with at least $`s`$ active labels on both sides would have given a forbidden choice, proving the lemma.

At each base edge one exceptional coset can contribute at most $`D^2`$ edges, and each other active coset at most $`sD`$. Therefore the number of edges over any one base edge is at most $`(s+1)D^2`$. Together with Lemma 2 this gives the uniform bound

```math
e(H)=O_k(fD^2)=O_k(p^{2r+a}).
```

## 4. Density and arbitrary graph orders

The number of permitted edges before thinning is $`e(B)|W|D`$. By binomial concentration the retained graph has at least half its expectation with probability tending to one. Thus a choice with Lemma 3 also satisfies

```math
\frac{e(G_p)}{n_p}
\ge \frac{f D p^{-b}}{8}\ge \frac{p^{r+3a/4}}{16}
```

for all sufficiently large $`p`$. Set $`\sigma=r+3a/4`$. We have $`2r+a=2\sigma-a/2`$ and

```math
\frac{\sigma}{2R+9a}\longrightarrow \frac12
\qquad (k\to\infty).
```

Given $`0\lt\alpha\lt1/2`$, choose $`k`$ so the ratio exceeds $`\alpha`$. For each large $`n`$ choose a prime between $`(64 n^\alpha)^{1/\sigma}`$ and twice that number by Bertrand's postulate. Then $`n_p=o(n)`$. Take $`\lfloor n/n_p\rfloor`$ disjoint copies of the retained graph and pad with isolated vertices. This gives at least $`2n^{1+\alpha}`$ edges for large $`n`$. Any qualifying subgraph with at least two edges has all its edges in one copy. The preceding bound therefore gives

```math
O_\alpha(p^{2\sigma-a/2})=
O_\alpha(n^{2\alpha-\eta}),\qquad
\eta=\frac{\alpha a}{2\sigma}>0.
```

The one-edge case is harmless. Delete excess edges to obtain the prescribed count. This completes the proof.
