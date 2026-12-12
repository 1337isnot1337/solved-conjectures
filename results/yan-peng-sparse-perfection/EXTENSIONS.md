# Exact Turán numbers of the extensions

[Result](README.md) · [Link criterion](PROOF.md) · [Audit](AUDIT.md)

Let $`F`$ satisfy the theorem of the [main proof](PROOF.md), increasing $`t_0(r)`$ if necessary. Set $`q=t-1`$. Form $`H_F`$ from $`F`$ by covering each previously uncovered pair with one new edge using $`r-2`$ fresh vertices, all distinct across pairs. Let $`T(n)`$ be the complete balanced $`q`$-partite $`r`$-graph on $`n`$ vertices. Here partite means that every edge meets each class at most once, and balanced means the class sizes differ by at most one.

**Theorem.** For all sufficiently large $`n`$ depending on $`F`$,

```math
\mathrm{ex}(n,H_F)=|E(T(n))|,
```

with $`T(n)`$ the unique extremal graph up to isomorphism. More strongly, for some $`\eta>0`$, every sufficiently large $`H_F`$-free $`G`$ with

```math
\delta(G)\ge (rA-\eta)n^{r-1},\qquad
A=\binom qr/q^r
```

is $`q`$-partite. Here $`\delta`$ denotes minimum vertex degree.

We give the proof in full. It uses the core families and cleaning idea of [Brandt, Irwin and Jiang](https://arxiv.org/abs/1510.03461) and the single-vertex symmetrization and vertex-extendability method of [Liu, Mubayi and Reiher, Section 3](https://arxiv.org/pdf/2104.00167#page=11). See also [Chen and Liu](https://arxiv.org/abs/2406.05748). The link criterion lets us handle symmetrized graphs **after** deleting low-degree vertices. The other input specific to this problem is that the sparsity of $`F`$ suffices for vertex-extendability even when it has no vertex of degree zero or one.

Throughout the proof $`r`$ is fixed and $`t`$ is sufficiently large in terms of $`r`$. We then fix $`F,t`$ and take $`n\to\infty`$. In particular $`o(1)`$ below refers to $`n`$, with $`t`$ fixed.

## 1. Two vertices of the core

Choose a vertex $`a`$ of minimum degree in $`F`$. We have

```math
d_F(a)\le r|E(F)|/t\le r c_r t^{1/(r-1)}.
```

Hence $`(r-1)d_F(a)\lt t-1`$ for large $`t`$. Fix $`b\ne a`$ such that no edge contains both.

In a host on $`n`$ vertices call a pair strong if it lies in more than $`|V(H_F)|n^{r-3}`$ edges. Given an embedded copy of the core $`F`$, every uncovered pair with a strong image can be extended greedily. Fewer than $`|V(H_F)|`$ vertices need to be avoided at any step, and each other vertex rules out at most $`n^{r-3}`$ edges through the pair. We may also start with a prescribed extending edge for $`a,b`$ if it is disjoint from the remaining core.

Here is a useful observation. Suppose a subgraph $`P`$ of a host has $`n-o(n)`$ vertices, is $`q`$-partite, and has minimum degree at least $`(rA-o(1))n^{r-1}`$. Then each class has size $`(1/q+o(1))n`$. Indeed the limiting class proportions along any convergent subsequence maximize the clique polynomial by summing the degrees. The unique maximizer is uniform by the clique argument in the main proof. Consequently each vertex misses only $`o(n^{r-1})`$ possible crossing edges, uniformly. This follows from

```math
rA=\binom{q-1}{r-1}/q^{r-1}.
```

For each vertex, all but $`o(n)`$ vertices of other classes form strong pairs with it. A pair across classes lies in $`(\binom{q-2}{r-2}/q^{r-2}+o(1))n^{r-2}`$ possible crossing edges, and each missing edge through a given vertex is counted at most $`r-1`$ times in this comparison.

**Consequence.** If the host is $`H_F`$-free, no edge of the host can contain two vertices $`x,y`$ of one class of $`P`$, even if other vertices of the edge lie outside $`P`$. Otherwise prescribe this edge for $`a,b`$, mapped to $`x,y`$. Assign the other $`t-2=q-1`$ core vertices bijectively to the other classes and choose one vertex uniformly and independently in each of them, avoiding the prescribed edge. Every required core edge is crossing and contains at most one fixed vertex, so it is present in $`P`$ except with probability $`o(1)`$. Likewise all pairs except $`x,y`$ are strong except with probability $`o(1)`$. These estimates use only a fixed number of classes and constraints. A union bound and greedy extension give the contradiction.

## 2. Vertex-extendability

We claim that for some $`\zeta>0`$, if $`G`$ is sufficiently large and $`H_F`$-free, $`\delta(G)\ge(rA-\zeta)n^{r-1}`$ and $`G-v`$ is $`q`$-partite, then $`G`$ is $`q`$-partite.

Otherwise take counterexamples with $`n\to\infty`$ and $`\zeta\to0`$. Removing $`v`$ costs each other vertex at most $`n^{r-2}`$ edges. Apply Section 1 to $`P=G-v`$ with classes $`V_1,\ldots,V_q`$. Every edge through $`v`$ uses distinct classes of $`P`$ by the consequence above. If some class has no neighbor of $`v`$, we may insert $`v`$ there. So $`v`$ has a neighbor in every class.

The number of missing crossing $`(r-1)`$-sets in the link of $`v`$ is at most

```math
\left(\binom q{r-1}-\binom{q-1}{r-1}+o(1)\right)(n/q)^{r-1}
=(B+o(1))(n/q)^{r-1},\qquad B=\binom{q-1}{r-2}.
\qquad (1)
```

In all but at most one class there are at least $`|V_i|/4`$ vertices forming strong pairs with $`v`$. Indeed if two classes violated this, each would account for at least $`(3B/4-o(1))(n/q)^{r-1}`$ missing sets, by counting completions of its weak vertices. Sets using both classes number at most

```math
\left(\binom{q-2}{r-3}+o(1)\right)(n/q)^{r-1}.
```

The binomial coefficient is $`B(r-2)/(q-1)\lt B/2`$, contradicting (1).

Choose the exceptional class if there is one, or any class otherwise. Map $`a`$ to $`v`$, map $`b`$ to a neighbor of $`v`$ in the chosen class, and reserve an edge witnessing this adjacency to extend $`a,b`$. Put the remaining core vertices in the remaining classes by a uniformly random bijection. In each such class choose the representative independently from the vertices forming strong pairs with $`v`$, excluding the reserved edge. There are at least $`n/(5q)`$ choices in each class for large $`n`$.

For a given core edge through $`a`$, its other vertices use a uniform $`(r-1)`$-subset of these $`q-1`$ classes. Every specific eligible set of representatives has probability at most $`(5q/n)^{r-1}/\binom{q-1}{r-1}`$. By (1) this edge fails with probability at most

```math
5^{r-1}\frac{B+o(1)}{\binom{q-1}{r-1}}
=5^{r-1}\frac{r-1}{q-r+1}+o(1).
```

The sum for edges through $`a`$ is less than $`1/2`$ for large $`t`$ and then large $`n`$, by the degree bound in Section 1. All other core edges and all pairs away from $`v`$ meet the Section 1 requirements with probability $`1-o(1)`$, since each random representative still ranges uniformly over a positive fraction of a class. Pairs through $`v`$ have already been accounted for. This gives $`H_F`$ and proves the claim.

## 3. Weak extensions and symmetrization

Call a graph **weakly free** here if there is no set of $`t`$ vertices carrying a copy of $`F`$ with every pair of the set covered by an edge of the graph. This forbids the family of weak extensions, allowing auxiliary edges to overlap. It implies $`H_F`$-freeness and is inherited by subgraphs and blow-ups. Indeed a pair-covered core in a blow-up projects injectively to the original graph.

Every weakly free $`G`$ has $`|E(G)|\le A n^r`$. To see this, partition vertices into classes of twins, meaning identical links. Twins cannot share an edge. Suppose two vertices $`u,w`$ in different classes do not share an edge. Replace the link of the lower-degree one, say $`u`$, by that of $`w`$, breaking ties by taking $`u`$ from the smaller class or either class of equal size. This produces a blow-up of $`G-u`$. It strictly increases the lexicographic pair

```math
\left(|E(G)|,\ \sum_C |C|^2\right),
```

where $`C`$ runs over twin classes. In a degree tie the smaller class loses one member and the larger gains one. The remaining twins stay twins, so further merging can only increase the sum. At termination the quotient on one representative per class covers pairs and hence is $`F`$-free. The graph is its blow-up. Weighting the quotient by class proportions gives $`r!|E(G_{\rm final})|/n^r\le d_q`$ by the main theorem, proving the bound.

**Stability for weak extensions.** Suppose $`G`$ is weakly free with $`|E(G)|\ge (A-o(1))n^r`$. Then deleting $`o(n)`$ vertices leaves a $`q`$-partite graph with minimum degree at least $`(rA-o(1))n^{r-1}`$.

Here are details of the deletion and reversal of symmetrization. Fix any sequence $`\epsilon_n\to0`$ with $`\epsilon_n\ge 1/n`$, and consider all weakly free graphs on $`n`$ vertices with at least $`(A-\epsilon_n)n^r`$ edges. Put $`\tau=\epsilon_n^{1/3}`$, and let $`Z(G)`$ consist of the vertices of degree below $`(rA-\tau)n^{r-1}`$. Uniformly, $`|Z(G)|\lt\lceil2\tau^2 n\rceil`$ for large $`n`$. Indeed deleting $`k=\lceil2\tau^2 n\rceil`$ such vertices would give

```math
(A-\epsilon_n)n^r\le A(n-k)^r+k(rA-\tau)n^{r-1}
\le A n^r-k\tau n^{r-1}+O(k^2 n^{r-2}),
```

which is impossible since $`k\tau/n\ge2\epsilon_n`$ and $`k^2/n^2=o(\epsilon_n)`$. Thus $`Z(G)`$ has size $`o(n)`$.

If $`G-Z(G)`$ fails to be $`q`$-partite, choose such a counterexample maximizing the lexicographic pair at its order $`n`$. If symmetrization has terminated, deleting $`Z(G)`$ removes whole twin classes. The resulting graph on $`n'=n-o(n)`$ vertices is a blow-up of a subgraph of the $`F`$-free quotient. Every remaining vertex has degree at least $`(rA-o(1))n^{r-1}`$. With class proportions as weights, each link probability in this subquotient is its corresponding vertex degree times $`(r-1)!/(n')^{r-1}`$, hence at least $`d_q-o(1)`$. By the [link criterion](PROOF.md) the subquotient has fewer than $`t`$ vertices for large $`n`$. This gives a $`q`$-partition, a contradiction.

Otherwise carry out one replacement of $`u`$ as above to obtain $`G'`$. By maximality, $`G'-Z(G')`$ is $`q`$-partite. Deleting $`Z(G)\cup Z(G')\cup\{u\}`$ therefore leaves a $`q`$-partite graph in $`G`$ too. Add back one by one the deleted vertices outside $`Z(G)`$. Every intermediate induced graph has minimum degree at least $`(rA-o(1))n^{r-1}`$, since only $`o(n)`$ vertices have been omitted and every retained vertex had high original degree. Section 2 keeps every step $`q`$-partite. This proves the asserted stability by taking $`\epsilon_n`$ large enough to cover the initial edge deficit.

## 4. Ordinary extensions and the exact extremal graph

Given an $`H_F`$-free graph $`G`$, discard every edge containing a pair that is not strong in $`G`$. This costs at most $`\binom n2|V(H_F)|n^{r-3}=O(n^{r-1})`$ edges. The resulting graph is weakly free, since a pair-covered core there would extend greedily in $`G`$. Consequently $`|E(G)|\le A n^r+O(n^{r-1})`$.

If $`\delta(G)\ge(rA-o(1))n^{r-1}`$, the pruned graph still has at least $`(A-o(1))n^r`$ edges. By Section 3 it contains a $`q`$-partite subgraph $`P`$ as in Section 1. The consequence there shows that $`G[V(P)]`$ itself is $`q`$-partite. Add back the $`o(n)`$ remaining vertices by Section 2 as before. This proves the stated minimum-degree theorem, since counterexamples for every $`\eta>0`$ at arbitrarily large orders would yield a sequence contradicting this argument.

Finally $`T(n)`$ avoids $`H_F`$ because the $`t`$ core vertices must occupy distinct classes. Among $`q`$-partite graphs, $`T(n)`$ uniquely maximizes the number of edges up to isomorphism for large $`n`$. Complete every crossing edge and balance two classes differing by at least two. Moving one vertex to the smaller class increases the product of their sizes while preserving their sum. The coefficient of the product is positive if at least $`r`$ classes are nonempty, as holds at any maximum.

Write $`T_n=|E(T(n))|`$. We have $`T_n=A n^r+O(n^{r-1})`$ and $`T_n-T_{n-1}=(rA+o(1))n^{r-1}`$ by removing a vertex of a largest class. Start from an extremal $`H_F`$-free graph with at least $`T_n`$ edges. As long as the current graph on $`s`$ vertices has minimum degree below $`(rA-\eta)s^{r-1}`$, remove a minimum-degree vertex. Each deletion increases the excess over the balanced count by at least $`(\eta/2)s^{r-1}`$ for large $`s`$. This cannot continue down to $`\lfloor n/2\rfloor`$ by the $`A s^r+O(s^{r-1})`$ bound. When it stops the graph is $`q`$-partite, so its excess is nonpositive. Thus no deletion occurred, and the original graph is $`T(n)`$. $`\square`$
