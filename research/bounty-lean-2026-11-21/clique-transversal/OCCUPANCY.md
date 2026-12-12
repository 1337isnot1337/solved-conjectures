# A sharp limit for pointwise occupancy in Erdős 151

Call a vertex set **safe** if it contains no inclusion-maximal clique of size at least two. Its complement is a clique transversal. For a graph $G$ give each safe set $I$ probability proportional to $`\lambda^{|I|}`$, where the activity $`\lambda>0`$ is common to all vertices. Write

```math
Q_D(v,\lambda)
 =D\,\Pr(v\in I)+\mathbb E|N(v)\cap I|,
\qquad
L(D)=\frac{\log D}{\log\log D}.
```

All logarithms are natural.

**Theorem.** For every sufficiently large multiple $D$ of 16 there is a single connected simple $D$-regular $`K_4`$-free graph on $`O(D\log^3 D)`$ vertices in which every edge is in a triangle and

```math
\sup_{\lambda>0}\min_v Q_D(v,\lambda) \le C L(D)
```

for an absolute constant $C$. Conversely, on every $`K_4`$-free graph of maximum degree at most $D$, at every vertex,

```math
Q_D(v,1)\ge (1-o(1))L(D)
```

even after conditioning on **any** feasible exterior configuration off the closed neighborhood of $v$. The error is uniform as $D$ tends to infinity.

We can require the same two conclusions for the ordinary hard-core law on independent sets, on the same graph, by the modification in Section 6. The upper bound uses unconditional probabilities. The vertex can depend on the activity. On a regular graph the sum of the local quantities is $`2D\mathbb E|I|`$. Thus a pointwise lower bound of order $`\log D`$ would give safe sets of size at least of order $`n\log D/D`$. In combination with the safety of every open neighborhood this would give the Ramsey scale of [Erdős 151](https://www.erdosproblems.com/151). Even choosing the common activity after seeing the graph cannot make this pointwise argument work. The theorem also applies to any nonnegative linear combination of the two expectations with coefficients $`\beta,\gamma`$ normalized by $`\beta+D\gamma=D`$, since this combination is bounded above by $Q_D$. Conversely the balanced combination gives half our lower bound.

The theorem places no such upper bound on the **average** over vertices, or on the largest safe set. In particular, the constructed graphs have very large safe sets. The exact question about the minimum over graphs of order $n$ remains open. See [sources and checks](OCCUPANCY-AUDIT.md).

## 1. The lower estimate

Fix the exterior. The set consisting just of the prescribed exterior vertices is safe. So is its union with the center $v$. Let $U$ consist of neighbors individually addable to the exterior with $v$ absent. The graph on $U$ is triangle-free. Every independent subset of it can be added to the exterior, since a clique meeting the subset contains at most one of its vertices.

Let $Z$ count choices in the neighborhood with $v$ absent, $z=\log Z$, and $m=|U|$. A triangle-free graph on $m$ vertices has an independent set of size at least $`\sqrt m/2`$, by taking a neighborhood of size at least this or by greedy selection. Thus $`m\le 4(z/\log 2)^2`$. If the mean number chosen conditional on $v$ being absent is $u$, the entropy bound by the sum of the binary marginal entropies gives

```math
z\le u\log(em/u)\le u\log(C_0 z^2/u)
```

when $z>0$. Indeed the binary entropy at $p$ is at most $`p\log(e/p)`$, and the latter is concave. As $z$ grows, $`u\ge(1-o(1))z/\log z`$ uniformly. To see this, substitute $`u=(1-\epsilon)z/\log z`$ in the last upper bound, which is increasing up to $`C_0z^2`$.

If $`p=\Pr(v\in I)`$ is at least $`\log D/D`$ we are done. Otherwise $`p\ge1/(1+Z)`$ implies $`z\ge(1-o(1))\log D`$. Now $`(1-p)u`$ gives the stated bound.

## 2. Two nested triangle-free graphs

For every sufficiently large integer $n$ there are graphs $`B\subset H`$ on the same $n$ vertices, with $H$ triangle-free without isolates, such that, writing $`h=n^{9/10}\log n`$ and $`k=\lfloor h/20\rfloor`$,

```math
\alpha(H)\le n^{0.82},\qquad
\alpha(B)\le 7h,\qquad
i_k(B)\ge\exp(c h\log n).
```

Here $`i_k`$ counts independent $k$-sets and $c>0$ is absolute.

Assign independent uniform labels in $[0,1]$ to the pairs and take the edges with labels at most $`p=n^{-4/5}`$ for $H$ and at most $`q=n^{-9/10}`$ for $B$. A fixed $k$-set $S$ is independent in $B$ with probability $`(1-q)^{\binom{k}{2}}`$. Conditional on this, the following three properties hold together with probability tending to one.

* Every independent set of $H$ has size at most $`6 n^{4/5}\log n`$. The edge indicators of $H$ remain independent, with probabilities at least $`(p-q)/(1-q)\ge p/2`$.
* Every independent set of $B$ outside $S$ has size at most $`5h`$. Those edges retain probability $q$.
* The number of triangles of $H$ is at most $`n^{7/10}`$, by Markov's inequality since their conditional expected number is at most $`n^3p^3=n^{3/5}`$.

For each of the first two assertions the union bound for an independent $j$-set is at most $`n^j\exp(-p'\binom{j}{2})`$ with the corresponding lower edge probability $p'$ and $j$ the first integer above the threshold. In particular the first two properties imply the same bound on $`\alpha(H)`$ and the bound $`\alpha(B)\le 5h+k`$ on the full graph. These two full-graph bounds and the triangle bound are properties of the pair alone. The expected number of independent $k$-sets of $B$ counted only on pairs satisfying these three full-graph bounds is at least

```math
(1-o(1))\binom nk(1-q)^{\binom{k}{2}}
\ge \exp(c h\log n),
```

using $`\binom nk\ge(n/k)^k`$ and $`\log(1-q)\ge-2q`$. Fix such a pair with at least this many sets. Delete an edge of each remaining triangle from $H$ and also from $B$ if present. Each deletion increases either independence number by at most one. Finally join every isolate of $H$ to a fixed nonisolated vertex of $H$, adding nothing to $B$. The bound on the independence number ensures that an edge remains. This proves all three claims.

Write $`Z_J(x)=\sum_j i_j(J)x^j`$. Uniformly for $`x\ge1`$ we have, reducing $c$ if necessary,

```math
\frac{Z_H(x)}{Z_B(x)}\le
\exp(-c h\log n)\,x^{-k/2}.
\tag{1}
```

Indeed $`Z_H(x)\le(n+1)^{n^{0.82}+1}x^{n^{0.82}}`$, while $`Z_B(x)\ge i_k(B)x^k`$.

## 3. A center for one range of activities

Use an upper scale $`0<b\le1`$, with $`t=Db`$ above a sufficiently large absolute constant $T$. We treat $`b/2\lt\lambda\le b`$, also allowing every $`\lambda>1`$ if $b=1$. Take

```math
n=\left\lceil\left(\frac{A\log t}{(\log\log t)^2}\right)^{10/9}\right\rceil,
\qquad M=2\lceil1/b\rceil,\qquad R=2nM.
```

Choose $A$ large enough and then $T$ large enough that $`c h\log n\ge 3\log t`$ in (1). We have $`h=O(L(t))`$, $`n=O((\log t)^{10/9})`$, and $`M\le4/b`$.

Replace each vertex of $H$ by an independent group of $M$ vertices and each edge by all pairs between the two groups. Join two nonadjacent centers $v,w$ to the whole blow-up. For each edge of $B$ add $R$ independent witnesses joined to both endpoint groups and to nothing else. All witnesses together form an independent set. The resulting graph has $`O(Mn^3)`$ vertices, even degrees, no four-clique, and every edge is in a triangle. For example the degree of a vertex of a group at $i$ is

```math
2+M\deg_H(i)+R\deg_B(i).
```

The centers have degree $nM$ and the witnesses have degree $2M$. We can take $T$ large enough to have the order of this graph at most $`D/16`$, since $`Mn^3/D=O(n^3/t)`$. Call the graph for this scale a core.

Put $`x=(1+\lambda)^M-1`$. We have $`x\ge1`$, since $`M\lambda\ge1`$. Divide all weights by the total weight of unrestricted witness choices. A set of occupied groups with index set $S$ has normalized weight $`x^{|S|}`$ times

```math
(1+\lambda)^{-R e_B(S)} ,
```

where $`e_B(S)`$ counts edges spanned in $B$. In fact if both groups at a $B$ edge are occupied then all its witnesses must be absent. The two centers can be chosen freely precisely when $S$ is independent in $H$, and otherwise they must both be absent. These restrictions list all triangles. Since every edge belongs to a triangle and no four-clique is present, they are exactly the safety conditions.

With both centers absent the normalized partition function is at least $`Z_B(x)`$. The normalized weight with $v$ present is $`\lambda(1+\lambda) Z_H(x)`$. Since $`D\lambda(1+\lambda)\le 2t x`$, (1) gives

```math
D\Pr(v\in I)\le 2t^{-2}.
```

The probability that $S$ spans any $B$ edge is at most $`(1+\lambda)^{Mn-R}\le e^{-c_1 n}`$ for an absolute $`c_1>0`$. Otherwise $`|S|\le 7h`$. In each occupied group the expected number chosen is

```math
\frac{M\lambda}{(1+\lambda)(1-(1+\lambda)^{-M})}\le 8,
```

using $`M\lambda\le4`$ when $`\lambda\le1`$ and $M=2$ for the remaining case. Consequently $`\mathbb E|N(v)\cap I|=O(h)`$ within the core.

## 4. Filling the degrees

Take one core for each $`b=1,1/2,1/4,\ldots`$ with $`Db\ge T`$. They are initially disjoint. We will preserve their internal distributions up to a bounded factor **on their own activity ranges**. This step also makes all degrees equal without introducing maximal two-cliques.

Write $D=16a$. Make the total edge count of the disjoint union divisible by $8a$ by adding at most four books, each consisting of an edge and $j$ common neighbors with no other edges. For odd $j$ from 1 through $`4a-1`$, the edge counts $`2j+1`$ realize all residues congruent to 3 modulo 4 in $`\mathbb Z/(8a)`$. Choose the number of books from 1 through 4 for the desired residue modulo 4, fix all but one, and use the last for the desired residue modulo $8a$. All degrees remain even and smaller than $D$. Call these vertices and the cores the old graph.

Split its vertices into independent groups of size at most $a$. We can use $`O(\log^3 D)`$ groups. For each core use the centers, the $n$ groups of the blow-up, and all the witnesses as separate groups, for at most $n+2$ groups total per core. The books need only constantly many groups, by separating their two spine vertices and splitting the pages. Each old vertex $u$ requires $`r(u)=(D-\deg(u))/2`$ further **pairs** of neighbors. The sum of these requirements is divisible by $8a$.

### A reservoir

Arrange four bags of $7a$ vertices each in a cycle, with all edges between consecutive bags and no other bag edges. For each side of the cycle introduce a class of $a$ hubs, each joined to both bags of that side. Match the hubs of opposite sides perfectly. This gives $2a$ matched pairs, called rows, with no other hub edges. In each row join both ends to the same $`2a-1`$ distinct external vertices forming an independent set. No external vertex is in a bag or hub class.

Each bag vertex has $`14a+2a=D`$ neighbors. Each hub has $`14a+1+(2a-1)=D`$ neighbors. A triangle either uses a consecutive bag pair and a hub on its side, or uses a matched pair and one of its external vertices. In particular opposite hubs have disjoint bag neighborhoods, and the external vertices of one row are independent. With the assignments below, this describes all new triangles, every new edge belongs to one, and none extends to a four-clique.

### Filling rows and connecting components

For each old group allocate four private reservoirs. Number their $8a$ rows consecutively. Insert each vertex $u$ of the group in the first $r(u)$ rows. Each row has at least $a-1$ spaces left. The total number of vacant spaces is divisible by $8a$ because each group has $8a$ rows and the sum of requirements is divisible by $8a$.

Add one new dummy vertex per $8a$ vacant spaces. These vertices have no edges to each other or the old graph. There are at least $`2a-1`$ dummies, since there are at least three groups for large $D$. Cycle through the dummies in order, filling the remaining spaces row by row. Every row has distinct external vertices forming an independent set. Every dummy now has $8a$ rows and hence degree $D$.

We may make the incidence multigraph between reservoirs and dummies connected. Its edges are the dummy entries, so a dummy in several rows of one reservoir gives parallel edges. Each component has minimum degree at least two and therefore has a nonbridge edge. If there are two components, exchange the dummies in two such entries, one from each component. This joins the components while preserving row distinctness and all degrees. Iterate. Every reservoir is internally connected, every old vertex is attached, and the resulting graph is connected. Counting the reservoirs and their entries gives $`O(D\log^3 D)`$ vertices in total, including the dummies.

## 5. The activity estimate survives

Fix the statuses of all external vertices, namely the old graph and dummies, consistently with safety in the old graph. The reservoirs then have independent choices. In one reservoir the partition function with all hubs absent is $`(1+\lambda)^{28a}`$. Presence of any specified hub forces at least one entire incident bag to be empty. Thus under **any** of these external conditions its probability of presence is at most

```math
2\lambda(1+\lambda)^{4a-1-7a}
=2\lambda(1+\lambda)^{-3a-1}.
```

Similarly the probability that a specified matched pair is present is at most $`\rho=2\lambda^2(1+\lambda)^{-3a-2}`$. These bounds follow by summing over all other hubs without restrictions and charging at most two choices of the empty bag.

Now condition on all external statuses **except** the vertices of one core in its specified range. Compare the reservoir partition functions for any fixed safe configuration of that core to those with the core empty. The only additional constraints forbid selecting a matched pair when one of its assigned vertices is selected. By the union bound, the product of the reservoir partition functions is between $`1-O(Mn^3D\rho)`$ and 1 times its value for the empty core. For $`\lambda\le1`$ the error term is at most

```math
O(n^3 t\, e^{-c_2t}),
```

since $`M\le4/b`$, $`b/2\lt\lambda\le b`$, and $`\log(1+\lambda)\ge\lambda/2`$. For $`\lambda>1`$ it is $`O(n^3D\,2^{-3a})`$. Thus by choosing $T$ large the ratio is at least $1/2$. After normalization, every nonnegative core statistic has conditional expectation at most twice its expectation in the original core. This remains true after removing the conditioning.

For the center $v$ the additional neighbors are hubs. Their total expected contribution is at most $`2D\lambda(1+\lambda)^{-3a-1}=O(1)`$ uniformly. This completes the upper bound over all the scales, since $`L(t)\le L(D)`$ for $`T\le t\le D`$. For the remaining activities $`D\lambda\le T`$, deletion of a vertex preserves safety, so each vertex has probability at most $`\lambda/(1+\lambda)`$ of being chosen. Every $Q_D$ is then at most $2T$.

This proves the theorem. In particular, filling the degrees does not rely on conditioning the witnesses to be chosen, on typicality of any fixed exterior, or on changing graphs when the activity changes.

## 6. The same limitation for ordinary independent sets

An independent set is always safe. One might therefore try the same argument using the ordinary hard-core model on independent sets. The **same graph** can be made to satisfy both conclusions for that law as well, allowing different witnessing vertices. This rules out choosing between the two pointwise arguments after seeing the graph. It has no implication against global bounds on independence numbers.

The lower estimate goes through verbatim. For the upper estimate add one more core per scale, before the book adjustment. Make a triangle-free graph $J$ from $B$ by joining its isolates to one fixed nonisolated vertex $u$ if necessary. Such a vertex exists by the independence bound. Then

```math
\alpha(J)\le 7h,\qquad
Z_J(x)\ge Z_{B-u}(x)\ge Z_B(x)/(1+x).
```

Use the same blow-up size $M$ and two centers, with $J$ in place of $H$ and no witnesses. This preserves the group count bound, degree parity and triangle conditions. For independent sets of the new core, the normalized mass with the first center present is $`\lambda(1+\lambda)`$, against $`Z_J(x)`$ with both centers absent. The latter is at least $`\exp(c h\log n)x^k/(1+x)`$. The same occupancy estimates follow since $`D\lambda(1+\lambda)\le 2tx`$ and every possible support has size at most $7h$. In particular the expected total size in that core is $O(h)$ including the centers.

For this law a selected external vertex forbids both hubs of each of its rows. With all hubs absent the bags alone now have partition function at least $`(1+\lambda)^{14a}`$, by allowing both opposite bags on one side of the bipartition. If a given hub is present, both incident bags are empty and the two remaining consecutive bags admit total weight at most $`2(1+\lambda)^{7a}`$. Thus the same single-hub bound $`2\lambda(1+\lambda)^{-3a-1}`$ holds under any feasible external conditions.

Fix the other external statuses as before. Relative to the extra core being empty, its independent configuration of size $j$ reduces the product of reservoir partition functions by a fraction at most $`2jD\lambda(1+\lambda)^{-3a-1}`$ by the union bound. Averaging this over the original core law gives a loss bounded by

```math
O(hD\lambda(1+\lambda)^{-3a-1})=o_{t\to\infty}(1)
```

uniformly on its range. This controls the **normalizing constant** even when the number of actual vertices in the core is much larger than $h$. Its expected nonnegative statistics after normalization are again at most twice their original values. The additional neighbors and the smallest activities are handled as in Section 5. The safe-set argument is unchanged by the extra cores since it was uniform in all other external statuses.
