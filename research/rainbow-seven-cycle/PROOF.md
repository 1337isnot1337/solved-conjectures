# Stability with a linear error at the seven-cycle threshold

All graphs here are simple. Call two distinct edges **compatible** if they lie on a common cycle of length seven. A compatible family requires this for every pair. Different pairs may use different cycles. A coloring is admissible if the seven edges of every such cycle have distinct colors.

Let $`k=k(G)`$ be the maximum size of a compatible family, so every admissible coloring needs at least $`k`$ colors. Let $`D(G)`$ be the minimum number of edge additions and deletions needed to make $`G`$ the union of two vertex-disjoint cliques on its vertex set. The part sizes are free.

**Theorem.** There are absolute constants $`c,C>0`$ such that if an $`n`$-vertex graph $`G`$ has $`e=\lfloor n^2/4\rfloor+1`$ edges, then

```math
k\ \ge\ \frac{n^2}{8}+cD(G)-Cn.
```

In particular this answers Questions 2, 3 and 4 in Section 8 of [Plasma AI, *The seven-cycle case of the maximal anti-Ramsey conjecture*](https://github.com/plasma-ai/erdos-809/blob/eb385a88c1c98f88cafcc7d833abfb86d63b8bfc/paper/c7_threshold.pdf#page=11). We refer to that paper as [P]. The [weighted walk theorem](WALKS.md) is proved separately using [P, Theorem 2.1].

## 1. A gap for nearly bipartite graphs

Suppose $`G`$ has more than $`\lfloor n^2/4\rfloor`$ edges and can be made bipartite by deleting $`o(n^2)`$ edges. We show that it has a compatible family of size at least

```math
(1/6-o(1))n^2.
```

Take a maximum cut with sides $`P,Q`$. They each have size $`n/2+o(n)`$. The number $`I`$ of internal edges exceeds the number $`M`$ of absent cross edges, and both are $`o(n^2)`$. Write $`m(x)`$ for the number of vertices on the opposite side missed by $`x`$. Call a vertex typical if $`m(x)\le\delta n`$, choosing $`\delta\to0`$ slowly enough that there are only $`o(n)`$ atypical vertices. Any bounded list of typical vertices on one side has all but $`o(n)`$ vertices on the other side as common neighbors. All auxiliary vertices in cycles below are chosen distinct and outside the prescribed vertices.

First suppose some internal edge $`uv`$, say in $`P`$, has $`m(u),m(v)\lt n/12`$. Its common typical neighbors $`S`$ in $`Q`$ number at least $`n/3-o(n)`$. As in [P, Lemma 5.1], take all edges from typical vertices of $`P\setminus\{u,v\}`$ to $`S`$. They number at least $`n^2/6-o(n^2)`$. Write the prescribed edges with their $`P`$ endpoint first.

- For $`ab,cd`$ disjoint, use $`u,v,b,a,t,c,d,u`$ with $`t`$ a common neighbor of $`a,c`$ in $`Q`$.
- For $`ab,ad`$, use $`u,s,c,b,a,d,v,u`$. Take $`s\in S`$ and $`c`$ a common neighbor of $`s,b`$ in $`P`$.
- For $`ab,cb`$, use $`u,s,a,b,c,t,v,u`$ with $`s,t\in S`$ adjacent to $`a,c`$, respectively.

Otherwise the set $`X=\{x:m(x)\ge n/12\}`$ meets all internal edges and has size $`o(n)`$. In summing missing cross degrees over $`X`$, double counts contribute at most $`|X|^2`$. Thus

```math
\sum_{x\in X} d_{\rm in}(x)\ge I>M\ge \sum_{x\in X}m(x)-|X|^2.
```

Choose $`x\in X`$ with $`d_{\rm in}(x)\ge m(x)-|X|`$. This set is nonempty since $`I>0`$. The cross degree of $`x`$ is at least its internal degree by maximality of the cut. Its total degree is at least $`n/2-o(n)`$, with at least $`n/12-o(n)`$ on each side.

Let $`S,T`$ be the typical neighbors of $`x`$ in $`P,Q`$, and put $`\sigma=|S|/n,\ \rho=|T|/n`$. Take **all** cross edges between typical vertices with at least one endpoint in $`S\cup T`$. These number

```math
n^2\big((\sigma+\rho)/2-\sigma\rho+o(1)\big)
\ \ge\ (3/16-o(1))n^2
```

since $`1/2-o(1)\le\sigma+\rho\le 1`$ and $`4\sigma\rho\le(\sigma+\rho)^2`$.

For two disjoint selected edges mark one neighbor of $`x`$ on each. If the marks are in opposite parts, join them through $`x`$ and join the other ends by a three-edge cross path. If both marks are in $`P`$, join them by a three-edge path via $`x`$ and a vertex of $`T`$ adjacent to the second mark. Join the two remaining ends by a two-edge cross path. Exchange parts if needed. For adjacent edges with unshared ends $`a,b\in P`$, use the five-edge path $`a,r,x,s,t,b`$ with $`r\in T`$ adjacent to $`a`$, $`s\in S`$, and $`t\in Q`$ adjacent to $`s,b`$. The other side is symmetric. Typicality and the linear sizes of $`S,T`$ allow all these choices. This proves the gap.

## 2. Qualitative stability

Consider a sequence satisfying the edge hypothesis and $`k\le n^2/8+o(n^2)`$. We recall how [P, Sections 5, 6 and 8] reduces this case to nearly regular graphs.

The variance of the normalized degrees $`d(v)/n`$ tends to zero. Indeed, otherwise take a subsequence with variance at least $`v>0`$. Apply the [spectral cleaning proof](CLEANING.md) of [P, Lemma 4.1], deleting $`o(n^2)`$ edges to get $`H`$ in which any two distinct edges in a common closed seven-walk are compatible in $`G`$. Put $`q=e(H)/n^2`$ and $`z_i=d_H(i)/n-2q`$. The variance $`V=\sum_i z_i^2/n`$ is still at least $`v/2`$ eventually, by boundedness and the $`o(1)`$ mean change in normalized degrees. Use weights $`w_i=(1+\lambda z_i)/n`$ for small fixed $`0\lt\lambda\lt1`$. They sum to one, and

```math
Q=\sum_{ij\in E(H)}w_iw_j
\ge q+(\lambda-\lambda^2/2)V\ge 1/4+\lambda v/8
```

eventually. Here the linear term is $`\lambda V`$ and $`(\sum_i |z_i|/n)^2\le V`$. By the [weighted walk theorem](WALKS.md), some family in $`H`$ on pairwise common closed seven-walks has weight at least $`Q-1/8+\tfrac14\sqrt{Q-1/4}`$. Its edges are pairwise compatible in $`G`$, and each weighs at most $`(1+\lambda)^2/n^2`$. Hence

```math
(1+\lambda)^2 k/n^2 \ge Q-1/8+\tfrac14\sqrt{Q-1/4}
\ge 1/8+\tfrac14\sqrt{\lambda v/8}.
```

This contradicts the assumed bound on $`k`$ for sufficiently small fixed $`\lambda`$.

As in [P, Lemma 5.3], choose $`h\to0`$ with $`hn\to\infty`$ and original variance $`o(h^3)`$. At current order $`N`$ delete a vertex of degree below $`N/2-hn`$ while possible. Strict excess over $`\lfloor N^2/4\rfloor`$ persists since the floor drops by $`\lfloor N/2\rfloor`$. Before $`hn`$ deletions, each deleted vertex had original degree at most $`n/2-hn/2`$. By the variance bound there are only $`o(hn)`$ such vertices. Thus $`N=n-o(n)`$ at termination. Write $`J`$ for the remainder. It has minimum degree $`N/2-o(N)`$ or larger and $`N^2/4+o(N^2)`$ edges.

Use the following split from [P, Lemma 5.2]. Suppose first that every distinct pair of vertices of $`J`$ admits a three-edge path avoiding any three other prescribed vertices. Choose $`p`$ of degree $`N/2+o(N)`$, and set $`U=N_J(p)`$. All edges incident with $`U`$ except those at $`p`$ form a compatible family. For disjoint edges join one end from each through $`p`$ and the other ends by the stipulated path. For adjacent edges extend the two-edge path greedily to length four and close by the stipulated path. Hence

```math
k\ge\sum_{u\in U}d_J(u)-e_J(U)-d_J(p)\ge N^2/4-e_J(U)-o(N^2).
```

It follows that $`U`$ misses only $`o(N^2)`$ internal edges. Its degree sum is at most $`N^2/4+o(N^2)`$ by the minimum degree on its complement and the total degree. So there are $`o(N^2)`$ cross edges and the complement is also missing only $`o(N^2)`$ internal edges.

Otherwise some distinct $`x,y`$ have no three-edge path avoiding a set $`F`$ of at most three other vertices. Remove $`F\cup\{x,y\}`$ from each of their neighborhoods to get $`A,B`$. Both have size at least $`N/2-o(N)`$ and no edge goes from $`A`$ to $`B`$. If they are disjoint, they cover all but $`o(N)`$ vertices and both are nearly complete by minimum degree. If they intersect, a common vertex misses $`A\cup B`$, forcing $`|A\cup B|\le N/2+o(N)`$. Hence $`|A\setminus B|=o(N)`$ and $`e_J(A)=o(N^2)`$. Summing degrees on $`A`$ yields a cut with at least $`N^2/4-o(N^2)`$ edges. Section 1 now gives a compatible family larger than allowed.

Restoring the discarded vertices costs $`o(n^2)`$ edits. This proves $`D(G)=o(n^2)`$, with two parts of orders $`n/2+o(n)`$.

## 3. Isolating the cost of the exceptional vertices

If the theorem fails, for each integer $`j\to\infty`$ take a counterexample to the bound with $`c=1/j,\ C=j`$. Write $`D=D(G)`$. Since $`D\le n^2`$, necessarily $`n\to\infty`$ and $`k\le n^2/8+o(n^2)`$. Section 2 gives $`D=o(n^2)`$.

Choose a minimizing partition $`A_0,B_0`$ with sizes $`n/2\pm d`$, $`d\ge0`$. Both sizes are $`n/2+o(n)`$ by counting edges. We first have

```math
k\ge n^2/8+nd/2-O(D+n).
```

Indeed, in the larger part delete vertices missing more than $`n/20`$ neighbors within the part, at most $`40D/n`$ vertices. Among those left any two vertices have linearly many common neighbors. All remaining internal edges form a compatible family. Join corresponding ends of disjoint edges by paths of lengths two and three, or the unshared ends of adjacent edges by a path of length five. These paths can avoid any bounded set by extending greedily up to the last two steps and then using a common neighbor. At least $`\binom{n/2+d}{2}-41D`$ edges remain, proving the bound.

Comparison with $`k\lt n^2/8+D/j-jn`$ now gives

```math
n=o(D),\qquad nd=O(D),\qquad d^2=o(D),\qquad k\le e/2+o(D).
```

Put $`z=D/n^2`$. For $`t>0`$ let $`R_t`$ be the vertices missing more than $`tn`$ other vertices in their own original part. Choose a dyadic $`\tau`$ between $`z^{1/4}`$ and $`z^{1/8}`$ so that, writing $`R=R_\tau,\ r=|R|`$,

```math
r\tau n=o(D).
```

In fact the sum of $`tn|R_t|`$ over these dyadic values is at most twice the sum of internal missing degrees, hence at most $`4D`$, and their number diverges. Since $`r\le 2D/(\tau n)`$ and $`z/\tau^2\to0`$, we have

```math
r^2=o(D),\qquad d+r=o(\tau n),\qquad \tau n\to\infty .
```

Write $`A=A_0\setminus R,\ B=B_0\setminus R`$ for the two cores. Write $`H`$ for the total number of missing edges inside them and $`X`$ for the number of edges between them. For $`x\in R`$, put

```math
a_x=\min\{1/2,|N(x)\cap A|/n\},\qquad
b_x=\min\{1/2,|N(x)\cap B|/n\}.
```

Clipping these fractions changes each by $`o(\tau)`$, hence their total degree contribution by $`o(D)`$. The sum of the two core clique sizes in edges is $`n^2/4-rn/2+O(n+d^2+r^2)`$. Edges within $`R`$ cost $`o(D)`$. Consequently

```math
e=n^2/4-H+X+n\sum_{x\in R}(a_x+b_x-1/2)+o(D).
```

Call $`x`$ strong towards $`A`$ if $`a_x\ge4\tau`$, and likewise for $`B`$. Let $`L`$ consist of the vertices strong towards both cores, and put $`P=R\setminus L`$.

## 4. Matching pairs of incompatible edges

Retain the following three families.

- $`F_A`$ contains all edges in $`A`$ and edges $`xa`$ with $`x\in R`$ strong towards $`A`$ and $`a\in A`$. When $`x\in L`$ require also that $`a`$ have at least ten neighbors in $`L`$.
- $`F_B`$ is defined by exchanging the cores.
- $`T`$ consists of edges between the cores for which both endpoints have at least ten neighbors in the opposite core.

All these tests use the original graph. The number of edges omitted is $`O(r^2+r\tau n+n)=o(D)`$. Indeed the restrictions at core vertices cost only $`O(n)`$ edges and all incidences of vertices in $`R`$ with weak sides cost at most $`8r\tau n`$. We may use omitted edges freely in constructing cycles.

Here is a path observation used throughout. Two distinct terminals, each in $`A`$ or strong towards $`A`$, can be joined with all internal vertices in $`A`$ by paths of lengths three, four and five. Length two also works if at least one terminal is in $`A`$. One may avoid any bounded number of other vertices. Indeed a core vertex misses at most $`\tau n`$ others in its core, and each terminal has at least $`4\tau n`$ neighbors there for large $`n`$. This gives the length-two statement. For longer lengths, take a greedy prefix in the core up to the last two steps and apply that statement. The same holds for $`B`$.

Each of $`F_A,F_B`$ is a compatible family. For disjoint edges in $`F_A`$ join their core ends by a two-edge path and their other ends by a three-edge path. For incident edges join the unshared ends by a five-edge path. At every step avoid the other prescribed vertices and previously chosen interiors.

Every edge $`uv\in T`$, $`u\in A,\ v\in B`$, is compatible with every other retained edge.

- For disjoint edges in $`T`$ use lengths two and three in the respective cores. For incident edges use length five within one core.
- For a disjoint edge $`xa\in F_A`$, $`a\in A`$, join $`u,x`$ by a two-edge path in the sense above. Join $`v,a`$ by an edge to a fresh neighbor of $`v`$ in $`A`$ followed by a two-edge path there. If they share $`u`$, join $`v`$ to the unshared end by an edge to a fresh neighbor in $`A`$ followed by a four-edge path. Exchange the cores for $`F_B`$.

Form a bipartite graph on $`F_A,F_B`$ in which adjacency means incompatibility in $`G`$. Let a maximum matching have size $`h`$. It pairs $`2h`$ retained edges, each with an incompatible **mate**. By Kőnig's matching theorem, deleting $`h`$ vertices of the bipartite graph suffices to cover its edges. The remaining vertices together with all of $`T`$ therefore give a compatible family. If $`f`$ edges were retained, then $`k`$ is at least $`f-h`$. Thus the number $`s`$ of unmatched retained edges, counting all of $`T`$, satisfies

```math
s=f-2h\le2k-f\le2k-e+o(D)=o(D).
```

In particular $`|T|=o(D)`$, so $`X=o(D)`$.

## 5. The cost of a matched pair

Fix a retained edge $`xa`$ with $`x\in L,\ a\in A`$. Choose another neighbor $`z\in L`$ of $`a`$, avoiding all prescribed endpoints. We claim the following.

1. The edge $`xa`$ is compatible with every internal edge $`bc`$ of $`B`$. Join $`x,b`$ by a two-edge path through $`B`$. Join $`a,c`$ by $`az`$ followed by a two-edge path from $`z`$ to $`c`$ through $`B`$.
2. It is compatible with every $`yb\in F_B`$ with $`y\in L,\ b\in B`$. If $`y\ne x`$, join $`x,b`$ by a two-edge path through $`B`$ and $`y,a`$ by a three-edge path through $`A`$. If $`y=x`$, join $`a,b`$ by $`az`$ followed by a four-edge path through $`B`$.
3. If $`yb\in F_B`$, $`y\in P,\ b\in B`$, is the mate of $`xa`$, then $`x,y`$ have at most one common neighbor in $`B`$. Otherwise take a common neighbor $`t\ne b`$. Join $`x,y`$ through $`t`$ and join $`a,b`$ by $`az`$ followed by a two-edge path through $`B`$ avoiding $`t`$. This would put two matched edges on a common seven-cycle.

Consequently any mate of $`xa`$ is as in case 3, with

```math
b_x+b_y\le (|B|+1)/n\le 1/2+o(\tau).
```

All assertions also hold with the sides exchanged.

Assign a charge $`2b_x`$ to each retained $`xA`$ edge with $`x\in L`$, and $`2a_x`$ to each retained $`xB`$ edge. Each charge is at most one, so those on edges with no mate sum to $`o(D)`$. By the clipping and omission estimates the total charge is

```math
4n\sum_{x\in L} a_x b_x + o(D).
```

Each remaining charge has a distinct mate at some $`y\in P`$. If $`y`$ is strong towards $`B`$, all its potential mates are edges to $`B`$ and each costs at most $`1-2b_y+o(\tau)`$. The total charged to $`y`$ is at most

```math
n\big(b_y(1-2b_y)+o(\tau)\big)
\le n\big(1/2-a_y-b_y+O(\tau)\big),
```

because $`a_y\lt4\tau`$ and $`1/2-b_y-b_y(1-2b_y)=2(1/2-b_y)^2`$. The same bound holds if it is strong only towards $`A`$, or weak towards both and pays nothing. Summing gives

```math
4n\sum_{x\in L}a_xb_x\le n\sum_{y\in P}(1/2-a_y-b_y)+o(D).
```

Combine this with the edge count of Section 3, $`e=n^2/4+O(1)`$ and $`X=o(D)`$. It follows that

```math
H+n\sum_{x\in L}(4a_xb_x-a_x-b_x+1/2)\le o(D).
```

For $`0\le a,b\le 1/2`$, put $`\Delta(a,b)=1/2-\max(a,b)+\min(a,b)`$. Then

```math
4ab-a-b+1/2\ \ge\ \tfrac12\Delta(a,b)\ \ge\ 0.
```

Indeed for fixed $`a\ge b`$ the first difference is affine in $`b`$ and has values $`1/4-a/2`$ and $`4(a-1/4)^2`$ at $`b=0,a`$. Thus $`H=o(D)`$ and $`n\sum_L\Delta(a_x,b_x)=o(D)`$. Since $`|1/2-a-b|\le\Delta(a,b)`$, the edge count now gives $`n\sum_P(1/2-a_y-b_y)=o(D)`$. On $`P`$ the smaller fraction is below $`4\tau`$, so the same holds with $`\Delta`$ in that sum.

Place each vertex of $`R`$ in the part with more neighbors in the corresponding core, breaking ties arbitrarily. The edits needed are at most

```math
H+X+n\sum_{x\in R}\Delta(a_x,b_x)+O(r^2+rd)=o(D).
```

Indeed the two actual core orders differ from $`n/2`$ by at most $`d+r`$, and clipping changes the two degrees by at most this much each. The final term includes all edits inside $`R`$. This contradicts minimality of $`D`$, proving the theorem.

## 6. Consequences

Any admissible coloring uses at least $`k`$ colors. Thus Section 2 gives the stability requested in Question 2. More quantitatively, the theorem gives $`D=O(k-n^2/8+Cn)`$ with the constant $`C`$ in the theorem.

For Question 3, from any graph with more than $`\lfloor n^2/4\rfloor`$ edges take a spanning subgraph with exactly $`\lfloor n^2/4\rfloor+1`$ edges. Its compatible family of size at least $`n^2/8-Cn`$ remains compatible in the original graph.

For Question 4 the matching upper order is already in [P]. For completeness, take two cliques meeting in one vertex. For $`n=2m`$ use orders $`m-1,m+2`$, giving $`m^2+2`$ edges, and delete one edge. For $`n=2m+1`$ use $`m,m+2`$, giving $`m(m+1)+1`$ edges. Every cycle lies in one clique. Give distinct colors within each clique using the same palette of at most $`\binom{m+2}{2}=n^2/8+O(n)`$ colors. Together with the theorem this gives

```math
\chi_S(n,\lfloor n^2/4\rfloor+1,C_7)=n^2/8+O(n).
```
