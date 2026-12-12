# Six common neighbors at distance two

**Theorem.** For every sufficiently large finite degree $`k`$, every connected amply regular graph with six common neighbors at distance two is finite. In fact, apart from finitely many integer pairs $`(k,L)`$, where $`L`$ is the common-neighbor count on edges, the diameter is at most

```math
\begin{cases}
\lfloor 24k/(6L+24-q)\rfloor & 0\lt q\lt 6(L+4),\\ \lfloor 4k/(L+4)\rfloor & \text{otherwise},
\end{cases}
\qquad q=L^2-8k .
```

We use the [definition and conventions for amply regular graphs](PROOF.md). The theorem is asymptotic. It gives no list of the possible exceptions and leaves the case of six common neighbors open in general. The proof also gives a sufficient local condition for four common neighbors in Section 1.

For comparison, [Chen’s Theorems 1.4 and 1.5](https://arxiv.org/pdf/2610.36620v2#page=4) give bounds under degree hypotheses involving $`L`$ and a finiteness theorem for all $`k,L`$ above seven common neighbors at distance two. The degree threshold here is independent of $`L`$. The reduction to a covering by large cliques and the initial edge estimate follow [Chen’s Section 3.4](https://arxiv.org/pdf/2610.36620v2#page=23).

The counting argument uses a maximal clique $`A`$. Label each exterior neighbor by the subset of $`A`$ that it sees. A pair of adjacent exterior vertices has a cost involving the two labels. Large cliques through those vertices give a lower bound on the cost. The leading terms leave just one possible configuration in the limit. Its labels have size three, and each of the three pairs in a label gives a large clique containing almost half of a common neighborhood. We retain the lower-order terms to exclude it. The [scalar comparison](LABELS.md) is part of the proof.

## 1. A partition of a neighborhood

Write $`\mu`$ for the common-neighbor count at distance two. For $`\mu=2h+2`$ with $`h=1,2`$, the curvature formula in [Chen, equations (6) and (7)](https://arxiv.org/pdf/2610.36620v2#page=8), from [Chen–Hu–Liu–Zhang, Theorem 4.3](https://arxiv.org/pdf/2410.21055v3#page=13), gives the following reduction. For $`H`$ induced on the neighbors of $`x`$, the curvature at $`x`$ is

```math
2+L/2+\min\left(0,\min_{\theta\in\mathop{\mathrm{Spec}}(H)}
\frac{2hk-2\theta(L-\theta)}{2h+2}\right).
```

A uniform lower bound $`K>0`$ implies diameter at most $`\lfloor 2k/K\rfloor`$. The estimate $`\theta(L-\theta)\le L^2/4`$ suffices for finiteness when $`L^2\lt 4hk+\mu(L+4)`$ and gives the stated bounds there for $`\mu=6`$. We may therefore assume

```math
L^2\ge 4hk+\mu(L+4). \qquad (1)
```

Call a maximal clique of order greater than $`1+(L+\mu)/2`$ a **line**. Outside a maximal clique a vertex sees at most $`\mu`$ of its points, by counting common neighbors with a missed point. Thus distinct maximal cliques meet in at most $`\mu`$ points. Two lines through an edge would give more than $`L`$ common neighbors. If every edge is on a line, the lines through $`x`$, with $`x`$ removed, partition $`H`$ into maximal cliques. We now prove that such partitions give diameter at most $`\lfloor 4k/(L+4)\rfloor`$.

Let $`b`$ be the minimum part size in this partition. Then $`2b>L+\mu`$. Also $`k\ge L+2`$, so (1) implies $`L\ge11`$ for $`h=1`$ and $`L\ge17`$ for $`h=2`$. In particular $`b\ge8,12`$ respectively. Let $`P,Q`$ be two parts of sizes $`p,q'`$ and consider the bipartite graph of edges between them. Its degrees are at most $`2h+1`$ by maximality in $`H`$, since nonadjacent pairs in $`H`$ have at most $`2h+1`$ common neighbors there. At a nonedge between the two parts the two bipartite degrees sum to at most $`2h+1`$, as they count distinct common neighbors in the parts.

The number of cross edges is at most $`h\max(p,q')+h+1`$. Indeed, if the maximum degree is $`2h+1`$, all nonisolated vertices on the opposite side see a vertex of that degree. This gives at most $`(2h+1)^2`$ edges, within the bound. If $`h=2`$ and the maximum is four, say attained on $`P`$, every vertex of $`Q`$ of degree at least two sees this vertex. There are at most $`q'+12\le 2q'`$ edges. Otherwise the maximum is at most $`h+1`$. All degree-$`(h+1)`$ vertices on one side see every such vertex on the other. If both sets are nonempty, each has size at most $`h+1`$, proving the bound. An empty set gives it directly.

Put $`C=h+(h+1)/b`$ and $`U=Ck/b`$. Between parts $`i,j`$ of sizes $`b_i,b_j`$ the bound is at most $`Cb_i b_j/b`$. The Laplacian energy of a function taking value $`v_i`$ on part $`i`$ is at most

```math
\frac Cb\sum_{i\lt j} b_i b_j(v_i-v_j)^2\le U\sum_i b_i v_i^2 .
```

Thus at least as many adjacency eigenvalues as there are parts are at least $`L-U`$. A smallest part has constant exterior degree $`\rho=L+1-b`$, the largest exterior degree anywhere, and $`b\rho\le C(k-b)`$. On the orthogonal complement of the part constants the internal adjacency acts by $`-1`$. The remaining eigenvalues are at most $`\rho-1\le U-C-1`$ by the min–max principle. If $`U\le L/2`$, every eigenvalue therefore satisfies

```math
\theta(L-\theta)\le U(L-U)\le (Ck/b)(b-1-C)\le hk,
```

using $`h+1\le C(1+C)`$. If $`U>L/2`$, use $`L^2/4\le UL/2\le (Ck/b)(b-h-1)\le hk`$. This proves the curvature assertion.

## 2. A sequence with an uncovered edge

From now on $`\mu=6`$. Suppose there are pairs obeying (1) with arbitrarily large $`L`$ for which some edge is on no line. Take a sequence with $`L\to\infty`$. A contradiction suffices, since bounded $`L`$ in (1) also bounds $`k`$.

For an edge $`xy`$ let $`H_{xy}`$ be the graph on its $`L`$ common neighbors. Nonadjacent pairs there have at most four common neighbors there. Write $`S(F)=|V(F)|+2|E(F)|`$. Counting paths of length two from $`y`$ in the graph on the neighbors of $`x`$ gives

```math
S(H_{xy})\ge L^2-5(k-L-1)\ge (3/8)L^2 . \qquad (2)
```

Indeed, of $`L(L-1)`$ paths ending away from $`y`$, exactly $`2|E(H_{xy})|`$ end at its neighbors. Use (1) for the last inequality.

We give details of a useful approximation by cliques. Call a maximal clique large if its order is at least $`\eta L`$, with $`\eta\to0`$ slowly enough that $`\eta^{-2}=o(L)`$. All orders here refer to cliques of the ambient graph. The large cliques on an edge have sections in $`H_{xy}`$ obtained by removing the two endpoints. There are $`O(1/\eta)`$ such sections, and their total order is at most $`L+O(\eta^{-2})`$. Indeed, each has size at least $`\eta L-2`$, two overlap in at most four points, and already $`\lceil 2/\eta\rceil`$ of them would have union of order greater than $`L`$.

Edges not within any section contribute $`o(L^2)`$ uniformly in $`xy`$. For an edge with at least one end in a section, charge it to the other end outside that section, which sees at most four section points. This costs $`O(L/\eta)`$. The remaining vertices induce a graph of clique number at most $`\eta L`$. In any induced subgraph of these vertices a minimum degree $`d>\max(4,\eta L)`$ satisfies

```math
(d-\eta L)(d-3)\le 8L
```

by [the missing-degree argument](CERTIFICATE.md#1-elementary-estimates) with nonedge bound four. Thus successively removing minimum-degree vertices costs $`O(\eta L+\sqrt L)`$ edges per vertex. In particular, dividing the large clique orders on $`xy`$ by $`L`$ gives numbers $`p_i`$ with

```math
\sum_i p_i\le1+o(1),\qquad \sum_i p_i^2\ge3/8-o(1). \qquad (3)
```

On an uncovered edge choose a largest clique $`A`$, of order $`m`$. Pass to a subsequence with $`m/L\to a`$. We have

```math
5/12\le a\le1/2 . \qquad (4)
```

The upper bound follows from $`m\le L/2+4`$. The lower bound follows from (3). With total mass at most one and individual masses bounded by $`5/12`$, the largest sum of squares is $`2(5/12)^2+(1/6)^2=3/8`$, attained only by filling these three slots. This follows by moving mass to larger slots until full.


## 3. A count with exterior labels

Let $`W`$ consist of the vertices outside $`A`$ adjacent to at least one vertex of $`A`$. Give $`z\in W`$ the label $`S_z=N(z)\cap A`$ and write $`t_z=|S_z|`$, so $`1\le t_z\le6`$. For a pair $`x,y`$ of distinct points of $`A`$, write

```math
D_{xy}=\{z\in W:x,y\in S_z\},\qquad R=|D_{xy}|=L+2-m.
```

Counting points and ordered pairs in the labels gives

```math
\sum_z t_z=m(k-m+1),\qquad \sum_z t_z(t_z-1)=m(m-1)R.
```

In particular $`|W|`$ has order $`L^3`$, using (1), (4) and the upper bound of six on the label sizes. With $`k_*=(L^2-6L-24)/8`$, put

```math
s_*=\frac{(m-1)R}{k_*-m+1}.
```

Then $`s_*\to 8a(1-a)`$ and $`\sum_z t_z(t_z-1-s_*)\ge0`$.

For an ordered adjacent pair $`z,q`$ in $`W`$ put $`j=|S_z\cap S_q|`$. In sums over pairs below take only $`j>0`$. For fixed $`z`$ with $`t=t_z`$,

```math
\sum_q j=t(L+1-t),\qquad
\sum_q (t_q-j)\le (m-t)(6-t).
```

For the first identity each $`x\in S_z`$ has $`L`$ common neighbors with $`z`$, of which $`t-1`$ are on $`A`$. For the second, each missed point of $`A`$ has six common neighbors with $`z`$, including $`S_z`$.

Choose a positive $`w`$ and nonnegative numbers $`d_1,\ldots,d_6`$, fixed along the sequence. Multiply the second inequality by $`t+d_t`$ and sum, writing $`t+d_t=j+(t-j+d_t)`$. In the sum of $`j(t_q-j)`$, interchange $`z,q`$. Use $`j(t-j)=(t-1)j-j(j-1)`$, then add $`wL\sum_z t_z(t_z-1-s_*)`$. Writing $`e_{xy}(z)`$ for the degree of $`z`$ in $`D_{xy}`$, this gives

```math
\begin{aligned}
0&\le \sum_{z\in W}\left(F(t_z)+2\sum_{\{x,y\}\subseteq S_z}e_{xy}(z)\right)-P,\\ F(t)&=(t+d_t)(m-t)(6-t)-t(t-1)(L+1-t)+wLt(t-1-s_*),\\ P&=\sum_{z,q}(t_z-j+d_{t_z})(t_q-j).
\end{aligned}
\qquad (5)
```

## 4. Estimating the two terms involving edges

Use all large cliques $`B`$ meeting both $`W`$ and $`A`$. Put

```math
S_B=B\cap A,\qquad r_B=|S_B|,\qquad n_B=|B\setminus A|,\qquad p_B=n_B/L.
```

All points of $`B\setminus A`$ belong to $`W`$. Write $`B\ni z`$ for the chosen cliques containing $`z`$. There are $`O(1/\eta)`$ at a vertex $`z\in W`$, by applying Section 2 on each edge from $`z`$ to $`A`$. For each $`x\in S_z`$, (3) holds with the $`p_B`$ of the cliques through $`x,z`$, since changing each order by at most six does not affect the estimates. If $`r_B\ge2`$, then $`n_B\le R`$.

For the degree sum in (5) we have

```math
2\sum_z\sum_{\{x,y\}\subseteq S_z}e_{xy}(z)
\le\sum_z\sum_{B\ni z} r_B(r_B-1)(n_B-1)+o(L)|W|. \qquad (6)
```

Indeed, count the edges inside the sections $`B\setminus A`$ in each $`D_{xy}`$. The same outside-neighbor and minimum-degree bounds as in Section 2 apply to the rest. A clique in $`D_{xy}`$ extends together with $`x,y`$ to a maximal clique, so the remaining vertices after removing the sections have clique number at most $`\eta L`$. Each $`z`$ belongs to at most 15 of the sets $`D_{xy}`$.

For $`P`$, choose a bounded nonnegative number $`\ell_B`$ for each $`B`$. Put

```math
H_B(t)=2\ell_B\sqrt{(t-r_B)(t-r_B+d_t)}-\ell_B^2 .
```

Then

```math
P\ge \sum_z\sum_{B\ni z} n_B H_B(t_z)-o(L)|W| . \qquad (7)
```

Within $`B\setminus A`$ use all ordered pairs, including the diagonal, temporarily replacing $`j`$ by $`r_B`$. Cauchy–Schwarz gives a lower bound for the resulting product of sums by the square of the sum of the square roots in $`H_B`$. Taking the tangent to the square at $`n_B\ell_B`$ gives the displayed contribution. For a fixed $`z`$ discard the diagonal, all pairs with $`j>r_B`$, and all pairs counted in two or more cliques. In each $`B`$ at most six choices of $`q`$ see any particular point of $`S_z\setminus S_B`$. For each pair of cliques through $`z`$ their intersection has at most six points. The discarded products are bounded, so the total cost per vertex is $`O(\eta^{-2})=o(L)`$. All remaining terms are distinct terms of $`P`$, which is a sum of nonnegative quantities.

Write

```math
V_z=F(t_z)+\sum_{B\ni z}\left(r_B(r_B-1)(n_B-1)-n_B H_B(t_z)\right).
```

Equations (5)–(7) give $`0\le\sum_z V_z+o(L)|W|`$.

## 5. The limiting configuration

For a point $`z\in W`$, the subsets $`S_B`$ of its label of size at least two intersect pairwise in at most one point, with $`O(m^2/\eta^2)`$ possible exceptional vertices $`z`$. Indeed, for a pair $`x,y`$ in the intersection count pairs of large cliques through $`xy`$ and their at most six intersection points. In particular the number of exceptional vertices is $`o(|W|)`$.

For nonexceptional $`z`$, use the [label comparison](LABELS.md), with $`t=t_z`$ and the subsets $`S_B`$ of $`S_z`$. Use Section 2 there if $`a\ge0.487`$ and Section 3 otherwise. The comparison specifies $`w`$ and the six values $`d_t`$ using $`a`$. It specifies $`\ell_B`$ using $`a,r_B,p_B`$ only, so this weight is constant throughout each $`B`$. The quantity compared there is the limiting value of $`V_z/(tL)`$. Indeed, distribute each clique term among the $`r_B`$ points of $`S_B`$ and use $`s_*\to8a(1-a)`$.

Here is the precise passage to the limit. In any sequence of nonexceptional vertices, take a subsequence with fixed label size and fixed pattern of subsets of size at least two. Their masses $`p_B`$ have limits. At each label point sort the singleton masses in nonincreasing order, padding with zeros, and take a diagonal subsequence. By (3) the limiting total mass is at most one, and the squared masses sum to at least $`3/8`$. Indeed the tail of the sum of squares beyond slot $`N`$ is $`O(1/N)`$ uniformly. Every mass on a subset of size at least two is at most $`1-a`$ in the limit. In the smaller-$`a`$ range of the comparison the singleton summands are $`O(p_B^2)`$ near zero, and the comparison allows either limiting value at a jump. In the larger-$`a`$ range, where the singleton terms are linear, also pass to a limit for the total singleton mass. Any excess over the sum of the limiting singleton masses is allowed there.

The comparison is strictly negative except when $`a=1/2`$, $`t=3`$ and all three pairs in the label occur with mass $`1/2`$ each. Thus $`a=1/2`$. Moreover, for each fixed $`\epsilon>0`$, all but $`o(|W|)`$ vertices have a label of size three, with each of the three pairs in a clique $`B`$ with $`r_B=2`$ and $`n_B>(1/2-\epsilon)L`$. To see the uniformity, any failure of a strict negative margin away from this configuration would give a subsequence as above with nonnegative limit. The supremum of $`V_z/(tL)`$ over nonexceptional vertices is at most $`o(1)`$. Exceptional vertices have $`V_z=O(L)`$ by (3), so the bound on the sum forces the stated concentration.


## 6. Keeping the lower-order terms

The preceding approximation alone gives no contradiction in the remaining case. We now use $`w=1.47`$, all $`d_t=0`$, and the weights of Section 2 of the comparison. We can choose the cutoff $`\eta`$ again.

For each fixed $`\epsilon>0`$, all but $`o(L^2)`$ of the pairs $`x,y`$ of $`A`$ have a clique $`B`$ with $`S_B=\{x,y\}`$ and $`n_B>(1/2-\epsilon)L`$. Otherwise, since each pair occurs in $`R`$ labels and each label contains at most 15 pairs, the concentration in Section 5 fails.

Choose $`\eta`$ tending to zero sufficiently slowly that the number of pairs missing such a clique for $`\epsilon=\eta/10`$ is $`o(\eta^2 L^2)`$, that $`|R-L/2|\le\eta L/10`$ and that $`\eta^{-2}=o(L)`$. This is possible by taking successively smaller fixed cutoffs and starting each sufficiently late. For each pair having such a clique, no second large clique can contain it, by the size of $`D_{xy}`$ and bounded overlaps. Thus the number of exceptional vertices in Section 5 is now $`o(L^2)`$.

Let $`Y`$ consist of the nonexceptional vertices in $`W`$ whose labels have size three and for which each label pair occurs as $`S_B`$ for a clique through the vertex with $`n_B>0.4L`$. Call these three the principal cliques at the vertex. Put $`Z=W\setminus Y`$. The limiting argument of Section 5 gives a fixed $`\gamma>0`$ such that, for sufficiently large $`L`$ and all nonexceptional vertices in $`Z`$,

```math
V_z\le-\gamma L. \qquad (8)
```

Every additional large clique through a vertex of $`Y`$ has $`r_B=1`$, and contributes $`-n_B H_B(3)`$ to $`V_z`$. Here $`H_B(3)=4(0.655)-(0.655)^2>2`$. Such a vertex therefore has an extra negative contribution of at least $`2(\eta L-6)`$.

In (6), all uncounted edges of $`D_{xy}`$ with an endpoint in a section $`B\setminus A`$ can be charged at a cost $`O(1/\eta)`$ per vertex of $`Z`$. In detail, if one endpoint belongs to $`Y`$, it lies in a section of order greater than $`0.4L`$, unique among sections of that size for $`xy`$. The other endpoint must be outside this section and in $`Z`$, since two sections of order greater than $`0.4L`$ cannot fit in $`D_{xy}`$. If both endpoints are in $`Z`$, charge as before. Vertices outside all sections are in $`Z`$, so the minimum-degree argument also costs only $`o(L)|Z|`$. Thus the whole error in (6) is $`o(L)|Z|`$.

In (7), discard the diagonal as before. It is convenient to charge $`1`$ for each of the three principal cliques at a vertex of $`Y`$, since $`t-r_B=1`$. Pairs with an endpoint in $`Z`$ cost $`O(\eta^{-2})`$ per such endpoint, counting both orders, by the previous estimates. Pairs with an endpoint of $`Y`$ having an extra large clique cost the same per such endpoint, absorbed by the extra negative contribution just found, provided $`\eta^{-2}=o(\eta L)`$. Impose this too when choosing the slow cutoff.

It remains to bound the losses between vertices in $`Y`$ having only their three principal cliques. In each clique through $`z`$, any $`q`$ with $`j>2`$ must see the third point of $`S_z`$. At most six points of the clique see that point, including the two points on $`A`$ and $`z`$ itself. There are at most three such $`q`$ other than $`z`$. Any repeated pair also has $`j>2`$, since the three cliques at $`z`$ use different label pairs. Each discarded product here is one. Including the diagonal, this costs at most twelve per vertex in $`Y`$.

Finally, for each principal clique at $`z\in Y`$ the contribution to $`V_z`$ is $`2(n_B-1)-n_B=n_B-2\le R-2`$. Including the cost of twelve and setting aside the extra negative contributions already used, the upper bound per vertex is

```math
F(3)+3(R-2)+12=3\big(2m-L-1-wL(s_*-2)\big).
```

Write $`D=m-L/2=o(L)`$, with $`D\le4`$. Then

```math
L(s_*-2)=\frac{L(3L-D^2+5D+2)}{k_*-m+1}
=24+o(1+|D|).
```

The upper bound is strictly negative with a uniform margin for large $`L`$. For bounded $`D`$ use $`2D-1\le7`$ and $`24w>7`$. If $`D\to-\infty`$, the term $`2D`$ dominates.

Combining these estimates, for some constant $`c>0`$ we have

```math
0\le -c|Y|-\gamma L|Z|+o(L)|Z|+o(L^3).
```

The last error includes $`O(L)`$ for each of the $`o(L^2)`$ exceptional vertices. This contradicts $`|Y|+|Z|=|W|`$ of order $`L^3`$. The covering by lines follows for all sufficiently large $`L`$ under (1), and Section 1 proves the theorem.
