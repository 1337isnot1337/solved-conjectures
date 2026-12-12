# A quadratic edge gap for Erdős 617

Cinna Davis and OpenAI GPT-6.3 Astra, 12 December 2026. [Issue 45](https://github.com/1337isnot1337/solved-conjectures/issues/45). Written partial result with an author check. No independent mathematical review or Lean verification.

## Statement

Let $r\ge3$, $s\ge1$ be integers. Write $T_s(n)$ for the number of edges in the disjoint union of $s$ cliques of orders differing by at most one, on $n$ vertices in total. For a graph $G$, let $W(U)$ be the number of unordered **nonedges** within $U$.

**Theorem.** Suppose $G$ has $n\ge sr+1$ vertices, $\alpha(G)\le s$, and satisfies

```math
 W(U)\ge(r-1)(|U|-r)\qquad\text{for every vertex set }U .
```

Then

```math
 e(G)>T_s(n)+\frac{(r-1)^2}{20}.
```

In an $r$-edge-coloring where every $r+1$ vertices see all colors, the hypothesis holds in each color and on each induced subset. Indeed, in every other color, deleting one endpoint per edge from $U$ leaves at most $r$ vertices.

Two consequences concern the **full** color graphs and all their induced subgraphs.

* On $r^2+1$ vertices each color has more than $T_r(r^2+1)+(r-1)^2/20$ edges. The per-color surplus over the Turán minimum must therefore be quadratic.
* If any $sr+1$ vertices have independence number at most $s$ in some color, then $r<10s(s-1)$. Equivalently, whenever $r\ge10s(s-1)$ every such set contains $s+1$ points independent in each prescribed color. To see this, each other color has at least $T_r(sr+1)=r\binom{s}{2}+s$ edges on the set by Turán's theorem. The selected color has surplus over $T_s(sr+1)=s\binom r2+r$ at most

```math
 r\binom{s}{2}-r+s .
```

For $s\ge2$ and $r\ge10s(s-1)$ this is at most $r^2/20-r+s<(r-1)^2/20$. The case $s=1$ follows from the hypothesis on $W$.

The full [Erdős–Gyárfás conjecture, Conjecture 1, p. 80](https://users.renyi.hu/~gyarfas/Cikkek/92_splitandbalanced.pdf#page=2) would rule out the coloring for every $r\ge3$. The mean surplus on all $r^2+1$ vertices is $r(r-1)/2$, which is still larger than the lower bound above. The local conclusion alone does not reach $s=r$.

## Proof

Put $R=r-1$, $\eta=e(G)-T_s(n)$ and assume $\eta\le R^2/20$. The case $s=1$ is impossible, since $G$ would be complete. Take a partition into $s$ parts $V_i$, initially allowing empty parts, minimizing the total number $\mu$ of nonedges inside parts. Write $m_i=|V_i|=r+b_i$. Let $X$ count edges between different parts.

### Partition estimates

We have $\mu\le\eta$ by [Füredi's stability argument](https://arxiv.org/abs/1501.03129) applied to the complement. Here is the short argument. In the remaining graph take a minimum-degree vertex of degree $d$ and remove its closed neighborhood as one part. Its size is $d+1$. If it has $u$ nonedges then at least $2u$ edges go to later parts by the minimum degree. The chosen vertices are independent, so this uses at most $s$ parts. Adding empty parts as needed, the edge count is at least the sum of the internal binomial coefficients plus the nonedge total for that partition. The binomial sum is at least $T_s(n)$ by balancing. Minimizing the nonedge total gives the assertion.

For our minimizing partition,

```math
 X=e(G)-\sum_i\binom{m_i}{2}+\mu\le\eta+\mu\le R^2/10,\qquad
 R\sum_i\max(b_i,0)\le\mu\le R^2/20 .
```

The second inequality uses the hypothesis on $W$ in each part. As $\sum b_i\ge1$, we get $|b_i|\le R/20$, in particular all parts are nonempty.

### Lists at one vertex

For $x\in V_i$ let $a$ count its nonneighbors in $V_i$ other than itself. For $j\ne i$ let $a_j$ count its nonneighbors in $V_j$ and put $a'=\min_{j\ne i}a_j$. Moving $x$ to any other part cannot lower $\mu$, so $a\le a'$.

We claim $aa'\le X$. This is immediate for $a=0$. Otherwise take one uniformly random nonneighbor of $x$ in each part, independently, excluding $x$ itself. There must be an edge among the choices, or they and $x$ would be independent. The probability of selecting both ends of any given edge between parts is at most $1/(aa')$, since at most one list has size below $a'$. The union bound proves the claim.

### A second part for each endpoint that needs one

Set $\lambda=8/25$, so $\lambda^2>1/10$. Call an outside vertex $x$ eligible at $V_j$ if

```math
 a_j\le (m_j+\lambda R)/2 .
```

Every nonedge $xy$ within $V_i$ has at least one endpoint eligible somewhere. Otherwise, in every other part there are more than $\lambda R$ common nonneighbors of $x,y$. Choosing one uniformly and independently in each such part, the expected number of edges among them is at most $X/(\lambda R)^2<1$. This includes the case of just one other part. An edgeless choice extends $x,y$ to $s+1$ independent vertices, a contradiction.

Give each vertex eligible somewhere exactly one additional part at which it is eligible. When $a>R/6$, choose a part attaining $a'$. Indeed $a'\le X/a<3R/5$ in this case, and $(m_j+\lambda R)/2>3R/5$ in every part. For smaller $a$ any eligible part works.

Let $D_j$ consist of the vertices given $V_j$ as their additional part, and put $q_j=|D_j|$. Each contributes at least $(m_j-\lambda R)/2$ edges to $V_j$. These edges are distinct for a fixed $j$. Thus

```math
 \frac{q_j}{2}\le\frac{X}{m_j-\lambda R}.
```

We will show that every $x\in D_j$ pays for all its nonedges in its original part in the following precise sense.

```math
 a+a_j+\frac{q_j-1}{2}\le R.
```

First let $a\le R/6$. Put $z=b_j/R$, so $|z|\le1/20$. By eligibility and the bound for $q_j$,

```math
 \frac{a+a_j+(q_j-1)/2}{R}
 \le \frac16+\frac{1+z+\lambda}{2}+\frac{1}{10(1+z-\lambda)}<1 .
```

The function is convex and its endpoint values are both below one. The $+1$ in $m_j=R+1+b_j$ cancels the $-1$ in $q_j-1$.

If $a>R/6$, write $u=a/R$. Since $a^2\le aa'\le X$, we have $u^2\le1/10$. Here $a_j=a'$. The function $u+1/(10u)$ decreases up to $\sqrt{1/10}$, giving

```math
 \frac{a+a_j+(q_j-1)/2}{R}
 \le \frac16+\frac35+\frac{1}{10(1-1/20-\lambda)}<1 .
```

### Summing the inequalities

Every original internal nonedge has an endpoint in some $D_j$. Thus the sum of $a$ over all vertices given an additional part is at least $\mu$. On the other hand,

```math
 \begin{aligned}
 R\left(n-sr+\sum_j q_j\right)
 &\le\sum_j W(V_j\cup D_j) \\[2pt]
 &\le\mu+\sum_j\sum_{x\in D_j}\left(a_j(x)+\frac{q_j-1}{2}\right) \\[2pt]
 &\le R\sum_j q_j .
 \end{aligned}
```

For the middle inequality, charge the original internal nonedges, the nonedges from the new points into the original part, and at most all pairs among the new points. The final inequality uses the estimate just proved, with $a_j(x)$ denoting $a_j$ for $x$. This contradicts $n>sr$.

## Comparison and checks

The [archive and discussions](https://www.erdosproblems.com/617) give the full question. The [August edge minimum calculation](https://www.erdosproblemaday.com/day/617-ramsey-edge-frontier) uses only the independence and clique caps, giving a linear surplus $r-1$ when $s=r$. Here the inequality on every subset is essential. Related approaches include the [local independence argument](https://erdosproblems.ai/wiki/research/erdos_617/independent/growing_local_independence_range), [the earlier normalization here](erdos617-extremal-core-normalization.md), the [Cameron-Lyons obstruction window](https://github.com/Cameron-Lyons/formal-math-lab/tree/38106d72c9812c4edcfb8de714539c71d40d2506/erdos/617-missing-colors), [Sneiderman and Astra's partition and row estimates](https://github.com/Robby955/erdos-617-fixed-cases/blob/3fcf23c7aa153bf98870dcd5fea2cf9efa7038fd/cutoff/proof/balanced-coloring.md) and [jacklarmer's labeling argument](https://github.com/jacklarmer/erdos-617/blob/7e4ea144cb951fffea8f8f923d44999d8ae58ebc/seven.md). The [independent investigation](https://erdosproblems.ai/wiki/research/erdos_617/independent/small_independence_and_packing_obstructions) already suggests the minimizing partition and the single-vertex move. See the [source comparison](sources-20261212.md). The argument here uses the product bound for the two shortest nonneighbor lists at each vertex of a minimizing partition, and applies the subset inequality directly to enlarged parts without requiring a clique in each part.

[Exact checks](check_surplus.py) test the numerical inequalities and finite graph identities. Run `python3 check_surplus.py` in this directory. For labeled graphs of orders 2 through 5, the script checks every minimizing nonempty partition with $2\le s\le n$ and $\alpha\le s$. For the endpoint coverage check it uses an integer threshold strictly above $\sqrt X$ in place of $\lambda R$, so that the test need not assume the palette bound. The general conclusion is a written deduction. No priority or sponsor adjudication is claimed.
