# Terwilliger's finiteness problem with seven common neighbors

A connected, noncomplete simple graph is **amply regular** with parameters $`(k,L,\mu)`$ here if every vertex has finite degree $`k`$, adjacent pairs have $`L`$ common neighbors, and pairs at distance two have $`\mu`$ common neighbors. The order is unrestricted.

**Theorem.** Such a graph with $`\mu=7`$ is finite. In fact, put $`q=L^2-10k`$. Then

```math
\mathop{\mathrm{diam}}(G)\le
\begin{cases}
\left\lfloor 28k/(7L+28-q)\right\rfloor & 0\lt q\lt 7(L+4),\\ \left\lfloor 4k/(L+4)\right\rfloor & \text{otherwise}.
\end{cases}
```

Thus the conclusion of [Kaizhe Chen's Theorem 1.5](https://arxiv.org/pdf/2610.36620v2#page=4) extends by one full value of $`\mu`$. The proof uses Chen's line and four-cycle method, especially [Section 3.4](https://arxiv.org/pdf/2610.36620v2#page=23). The main change is in proving the line covering. We change the initial clique if necessary, allow two partners at an edge, and weight the lower count by the actual sizes of the cliques in the next step. A [computer-assisted comparison](CERTIFICATE.md) using [integer arithmetic](check.cpp) finishes that argument.

## 1. The reduction

Write $`F_x`$ for the graph on the neighbors of $`x`$. We use [Chen, equations (6) and (7)](https://arxiv.org/pdf/2610.36620v2#page=8), including the [curvature formula of Chen–Hu–Liu–Zhang, Theorem 4.3](https://arxiv.org/pdf/2410.21055v3#page=13). With our parameters the Bakry–Émery curvature at $`x`$ is

```math
2+\frac L2+
\min\left(0,\min_{\theta\in\mathop{\mathrm{Spec}}(F_x)}
\frac{5k-2\theta(L-\theta)}7\right).
```

A uniform lower bound $`K>0`$ on this quantity gives diameter at most $`\lfloor 2k/K\rfloor`$. The bound applies before finiteness is known. A finite-radius ball here is finite. Since $`2\theta(L-\theta)\le L^2/2`$, the formula proves the theorem except possibly when

```math
10k\le L^2-7(L+4). \qquad (1)
```

Under (1) we show that every edge lies in a maximal clique of order greater than $`1+(L+7)/2`$. Call these cliques **lines**. We first give the consequence of this covering and then prove it.

## 2. When lines cover the edges

The calculation follows Chen's Lemma 3.15. We include the estimate that permits $`\mu=7`$.

A vertex outside a maximal clique has at most seven neighbors on it. Indeed, pick a nonneighbor on the clique and count common neighbors. Thus two distinct maximal cliques meet in at most seven vertices. Two lines through the same edge would together give more than $`L`$ common neighbors of its endpoints. So the line is unique. At any vertex the lines through it, punctured there, partition its neighbors.

Choose a shortest line $`B`$ and put

```math
b=|B|-1,\qquad M=k/b,\qquad Y=M-1,\qquad \rho=L+1-b .
```

Here $`\rho\ge0`$ and $`Y>0`$ by noncompleteness and connectedness. At most $`M`$ lines pass through any vertex. From (1) and $`2b>L+7`$,

```math
M\lt \frac{L(L-7)}{10b}\lt\frac{L-7}{5}\lt\frac{2(b-7)}5 .
```

For $`z`$ outside and adjacent to $`B`$ put $`t_z=|N(z)\cap B|`$. We have $`t_z\le\min(7,M)`$, because the edges to $`B`$ lie on distinct lines. Index the other lines meeting $`B`$ by $`i`$. Write $`a_i`$ for the intersection point, $`Q_i`$ for the remaining points, and $`s_i`$ for the mean of $`t_z`$ on $`Q_i`$. Let $`\mathbb E`$ average over $`i`$ with weights proportional to $`|Q_i|`$. Each $`z`$ belongs to $`t_z`$ such sets. Counting edges to $`B`$, then exterior common neighbors of ordered pairs in $`B`$, gives

```math
\sum_z t_z=(b+1)(k-b),\qquad
\sum_z t_z(t_z-1)=(b+1)b\rho,\qquad
s:=\mathbb E s_i=1+\frac{b\rho}{k-b}.
```

For each $`z`$ with $`t=t_z`$,

```math
\sum_{i:z\in Q_i}s_i
\le t+\frac{(b+1-t)(7-t)+6t(t-1)}b
=7+\frac{7(t-1)^2}b. \qquad (2)
```

To see this, sum $`|Q_i|(s_i-1)`$ over these lines. Each point of $`B`$ missing $`z`$ gives at most $`7-t`$ exterior common neighbors, counted once since the lines through $`z`$ are disjoint away from $`z`$. Each point of $`B`$ adjacent to $`z`$ other than $`a_i`$ sees at most six points of $`Q_i`$, as it sees $`a_i`$ already. Use $`|Q_i|\ge b`$.

Let $`u_i,v_i`$ be the respective means of $`(t_z-2)_+`$ and $`\mathbf 1_{\{t_z=1\}}`$ on $`Q_i`$, so $`s_i=2+u_i-v_i`$. For $`3\le t\le\min(7,M)`$,

```math
\frac7t-2+\frac{7(t-1)^2}{bt}\le g:=\frac13+\frac{28}{3b}.
```

The difference from $`g`$ is $`7(t-3)(3t-b-1)/(3bt)\le0`$, since $`b>7+5M/2`$ and $`t\le 7`$. Subtract $`2t`$ in (2), multiply by $`(t-2)_+`$, and sum over $`z`$. Interchanging summations gives $`\mathbb E[u_i(u_i-v_i)]\le g\mathbb E u_i`$. With $`D=s-2`$ and $`H=\mathbb E v_i`$, Jensen's inequality on $`u_i-v_i/2`$ and $`v_i^2\le v_i`$ yield

```math
0\ge D(D-g)+(D-g-1/4)H+H^2/4.
```

If $`2s(k-b)\ge5k`$, then $`D\ge 1/2+5/(2Y)`$, and

```math
D-g>\frac16+\frac5{2Y}-\frac{56}{3(19+5Y)}>\frac18.
```

The last comparison is $`5Y^2-129Y+1140>0`$. The right side of the Jensen bound now exceeds $`1/16-H/8+H^2/4\ge 3/64`$. Consequently

```math
2s(k-b)\lt 5k. \qquad (3)
```

At $`x`$ the adjacency matrix of $`F_x`$ is $`P-I+E`$, with $`P`$ the all-ones blocks of the punctured lines through $`x`$ and $`E`$ the edges between blocks. Then $`\|E\|\le\rho`$. Also $`E\succeq -(M-1)I`$, by taking the row Gram matrix of incidence between $`N(x)`$ and lines missing $`x`$. Its off-diagonal part is $`E`$ by uniqueness, and its diagonal entries are at most $`M-1`$. By min–max, as many eigenvalues as there are blocks are at least $`b-M`$, and all the rest are at most $`\rho-1`$.

Put $`U=\rho+M-1`$. If $`U\lt L/2`$, then each eigenvalue $`\theta`$ is at most $`U`$ or at least $`L-U`$, so $`\theta(L-\theta)\le U(L-U)\le bU`$. For $`U\ge L/2`$ use $`L^2/4\le bU`$. Thus $`2\theta(L-\theta)\le 2bU=2s(k-b)\lt5k`$ by (3). This gives $`K=2+L/2`$ as required.

## 3. Where to start the count

Assume (1) and suppose that some edge is on no line. For an edge $`xy`$ let $`H_{xy}`$ be the graph on its $`L`$ common neighbors. Nonadjacent pairs in $`F_x`$ have at most six common neighbors there, and in $`H_{xy}`$ at most five. In either graph an outside vertex sees at most the same number of points of a maximal clique. This also bounds intersections of distinct maximal cliques. Maximal cliques through $`x`$ correspond to maximal cliques in $`F_x`$ by removing $`x`$, and likewise through $`x,y`$ and in $`H_{xy}`$. Below, **size parameter** of a maximal clique $`B`$ in $`G`$ means $`b=|B|-2`$, its order in $`H_{xy}`$ whenever it contains the edge.

For $`p\in N(y)`$ define the deficit

```math
\delta_y(p)=\sum_{q\in N(y)\setminus N[p]}
\big(6-|N_{F_y}(p)\cap N_{F_y}(q)|\big)
=H_0+L+2|E(H_{yp})|,\qquad
H_0=6(k-L-1)-L^2 . \qquad (4)
```

Here $`N[p]`$ includes $`p`$. In $`F_y`$ there are $`L(L-1)`$ paths of length two from $`p`$ with endpoint different from $`p`$. Exactly $`2|E(H_{yp})|`$ end at a neighbor of $`p`$. This proves (4). Each summand counts common neighbors of $`p,q`$ outside $`N[y]`$, and in particular $`\delta_y(p)\ge0`$.

Take a largest clique on the uncovered edge. Its size parameter is at most $`u=\lfloor(L+5)/2\rfloor`$. If it meets a line in at least two vertices, replace it by that line. Denote the resulting initial clique by $`A`$, and put

```math
a=|A|-2,\qquad d=a+1,\qquad r=L-a .
```

If $`a_0`$ is a lower bound for the original size parameter, we have

```math
a_0\le a\le L+5-a_0,\qquad
b\le\min(u,r+5) \qquad (5)
```

for every other maximal clique $`B`$ meeting $`A`$ in at least two points. Indeed the two cliques through an edge have sections in its common neighborhood overlapping in at most five points. Two distinct lines cannot share an edge. The replacement in (5) keeps large second cliques out of the way in the next count.

The [numerical comparison](CERTIFICATE.md) chooses a real cutoff $`t`$ for this $`L,a`$. Call the other maximal cliques $`B`$ meeting $`A`$ in at least two points and with $`b\ge t`$ **partners**. For an edge $`xy`$ of $`A`$, every partner through it has parameters

```math
m=|A\cap B|-1\in[1,6],\quad
n_B=|B\setminus A|=b-m+1,\quad
w_B=r-n_B.
```

We will use the following properties proved in the comparison.

1. In every $`H_{xy}`$ with $`x,y\in A`$, a largest clique outside $`A`$ (in the induced graph after deletion) has order at least $`t`$. Extending one to a maximal clique produces a partner. Its order outside $`A`$ equals this maximum, denoted by $`n`$.
2. At any edge of $`G`$ there are at most two maximal cliques whose size parameters belong to $`[t,\min(u,r+5)]`$. Thus each edge of $`A`$ has one or two partners.
3. For any edge $`xq`$ in a partner $`B`$, there is a maximal clique $`J`$ through that edge distinct from $`B`$ with size parameter at least $`j(b)`$. The comparison gives these lower bounds by deleting $`B`$ in $`H_{xq}`$. They are all at least a common threshold $`T\ge t`$ such that every edge is on at most two maximal cliques of size parameter at least $`T`$.

Only the second property has an upper cutoff on the sizes being counted. The cliques $`J`$ can be very large.

## 4. An upper and lower count at the initial clique

Fix $`x\in A`$. For each $`y\in A\setminus\{x\}`$ make a list of pairs $`(y,q)`$, one for each $`q`$ in $`B\setminus A`$ for a partner $`B`$ through $`xy`$. If $`q`$ occurs in both partners through that edge, **omit it from both**. Each listed pair determines $`B`$. Choose a $`J`$ as in property 3 through $`xq`$ for this pair. Then $`y\notin J`$. Otherwise $`J`$ is also a partner through $`xy`$ and $`q`$ would have been omitted. All choices can be fixed once, with no symmetry requirement.

Count ordered pairs of list entries $`(y,q),(p,z)`$ for which the chosen $`J`$ is the same. Write $`g_J`$ for the number of entries using $`J`$. Property 3 bounds the sum of $`|J|-1`$ over used cliques by $`2k`$, by counting incidences with the $`k`$ neighbors of $`x`$. Hence the initial count satisfies

```math
\sum_J g_J^2\ge
\frac{1}{2k}\left(\sum_J g_J\sqrt{|J|-1}\right)^2. \qquad (6)
```

The square root weight in (6) lets a large clique at the second step compensate for a small partner at the first step.

Keep a record only when $`y`$ misses $`z`$ and $`p`$ misses $`q`$. These conditions also ensure four distinct vertices. The cycle in $`F_x`$ is $`y,p,z,q,y`$. We need an upper bound on the discarded count. Entries using the same partner as well as the same $`J`$ always fail both tests. Charge these once. For entries using different partners charge twice the failures of $`y`$ missing $`z`$, that is, twice the cases $`y\sim z`$. Swapping the two entries interchanges the failure totals.

Write $`N`$ for the number of entries at $`x,y`$. With two partners the charge is at most $`72N`$. Indeed, per entry $`(y,q)`$, there are at most six choices of $`z`$ in the section of $`J`$ adjacent to $`y`$, because $`y\notin J`$. Each $`z`$ sees at most six choices of $`p`$ in the section of $`A`$. The entries are unique for fixed $`p,z`$.

With a single partner $`B`$, we have $`N=n=n_B`$. Fix an entry $`(y,q)`$ and let $`s=|(B\cap J)\setminus\{x\}|`$, so $`1\le s\le6`$. Per entry the charge is bounded by

```math
ms+2s(6-m)+2(6-s)5=60+(2-m)s.
```

Indeed the first term counts uses of the same partner. For $`z\in B`$ with a different partner, $`p`$ must be outside $`B`$, by the omission rule. If $`p`$ were in $`B`$, both partners would contain $`x,p,z`$. Of the at most six points of $`A\setminus\{x\}`$ adjacent to $`z`$, exactly $`m`$ are in $`B`$. For $`z\notin B`$ there are at most $`6-s`$ choices because every point of $`(B\cap J)\setminus\{x\}`$ already sees $`y`$. Now $`p\ne y`$ since $`y`$ uses only $`B`$, leaving at most five choices. Thus the following is a valid upper bound for the charge at $`x,y`$.

```math
n\big(60+\max(2-m,6(2-m))\big). \qquad (7)
```

There is a second bound. Three distinct maximal cliques through the same edge have size parameters summing to at most $`L+10`$. In the common neighborhood, if two of the three cliques intersect outside the third, such a point sees the union of their intersections with the third, of size at most five. If no such point exists, all three pairwise intersections are equal. In either case at most ten vertices are lost from the sum of the orders when taking the union.

Let $`M`$ be a lower bound for $`b'+j(b')`$ over all partner parameters $`b'`$. If $`b+M>L+10`$, a failure with different partners $`B,B'`$ cannot have $`z\in B`$. Otherwise $`B,B',J`$ are three distinct maximal cliques through $`xz`$. There are at most $`w_B`$ choices of $`z`$ outside $`A\cup B`$ adjacent to both $`x,y`$, then at most five choices of $`p`$. This fixes the entry $`(p,z)`$ and its $`J`$. There are at most five choices of $`q`$ in $`B\setminus A`$ adjacent to $`z`$ in $`F_x`$, since $`y`$ already counts as one of at most six. Thus, in this case the charge is also at most

```math
6mn+50w_B . \qquad (8)
```

## 5. Counting the retained records at another vertex

View a retained record at $`y`$. The nonedge $`p,q`$ in $`F_y`$ has the common neighbor $`z`$ outside $`N[y]`$, so it contributes to (4). We must bound how often a fixed $`y,p,q,z`$ arises from different $`x`$.

Fix $`y`$ and a partner $`B`$ containing it. The possible sources $`x`$ using $`B`$ for the entry $`(y,q)`$ lie in $`(A\cap B)\setminus\{y\}`$, of size $`m`$. For each $`z`$ keep records from just one such source if any exist. Two sources have at most $`w_B`$ common neighbors outside $`A\cup B`$, as $`a+n_B`$ of their common neighbors are in the union. This bounds the number of discarded source and $`z`$ pairs by $`\binom m2 w_B`$. For each source and $`z`$, the choices of $`p,q`$ are among the at most six common neighbors of $`y,z`$ in $`F_x`$. The two sets of choices are disjoint because $`p\in A`$ and $`q\notin A`$, giving at most nine pairs. There is no additional multiplicity for fixed entries.

Summing over $`y,B`$, the additional charge is

```math
\frac92(m-1)w_B \qquad (9)
```

per ordered $`x,y`$ and partner $`B`$ through $`xy`$. Indeed for each $`y,B`$ there are $`m`$ possible $`x`$ in that sum, whether or not they contributed records. After this discard a given $`y,p,q,z`$ occurs at most twice by property 2 at the edge $`yq`$.

Finally, average over ordered distinct $`x,y`$ in $`A`$. Let $`X`$ be the sum of $`\sqrt{|J|-1}`$ for the entries at $`x,y`$. Let $`Q`$ be twice $`\delta_x(y)`$, plus the charge from Section 4 and the sum of (9) over partners through $`xy`$. Upper bounds on $`Q`$ and nonnegative lower bounds on $`X`$ are allowed. Combining (6), Cauchy–Schwarz over $`x`$, and the upper count just proved gives

```math
\frac{d}{2k}(\mathbb E X)^2\le \mathbb E Q . \qquad (10)
```

Here the sum of $`\delta_y(p)`$ over $`y,p`$ is the same total as the sum of $`\delta_x(y)`$ over $`x,y`$. The [certificate](CERTIFICATE.md) supplies a single positive real $`P`$ for each seed such that every possibility satisfies

```math
d(2PX-P^2)>2kQ . \qquad (11)
```

Averaging and using $`(\mathbb E X-P)^2\ge0`$ contradicts (10). This proves the line covering, and Section 2 finishes the theorem.
