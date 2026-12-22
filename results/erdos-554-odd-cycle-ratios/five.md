# A factorial upper bound with subexponential loss for the five-cycle

**Theorem.** For every positive integer $`k`$,

```math
 R_k(C_5)\le 1+10^6 k^4\prod_{j=1}^k(\sqrt j+6)
 \le 1+10^6 k^4\sqrt{k!}\exp(12\sqrt k).
```

This removes the exponential factor $`3^k`$ from the upper bound of [Huang, Yang and Chen, Theorem 5](https://arxiv.org/pdf/2608.01921), up to subexponential terms. We allow monochromatic triangles. The ratio to $`R_k(K_3)`$ remains open. See the [companion lower bound](triangle.md) and [source notes](audit.md).

The proof combines a vertex weight depending on the current number of incident colours with a modification of [Shearer's random ordering](https://doi.org/10.37236/1221). In the latter step we start a two-edge walk with an arbitrary edge of the colour and insist that the last edge lies in no triangle of that colour. This makes the set of possible endpoints independent in the **original** colour graph. Keeping the order of the two steps matters.

## 1. A weighted minimal counterexample

Write $`b_j=\sqrt j+6`$, $`F(d)=\prod_{j=1}^d b_j`$, including $`F(0)=1`$. Fix a palette of $`k`$ colours. For every colouring of a complete graph with these colours having no monochromatic five-cycle, we claim

```math
 \sum_x \frac{1}{F(d_x)}\le 10^6 k^4,\qquad
 d_x=|P_x|,
```

where $`P_x`$ is the set of colours on edges incident with $`x`$. The theorem follows since $`d_x\le k`$ and $`\sum_{j=1}^k j^{-1/2}\le2\sqrt k`$.

Take a counterexample on the fewest vertices. There are at least two, so $`d_x\ge1`$. Normalize the displayed weights to sum to one, writing $`\mu_x`$ for the resulting weights, and put

```math
 \nu_x=b_{d_x}\mu_x,\qquad
 Q=\sum_x\sqrt{d_x}\,\mu_x,\qquad
 W=\sum_x\nu_x=Q+6,\qquad
 \tau=\max_x\nu_x.
```

For a set use the corresponding letter for its total weight. We have $`W\le7\sqrt k`$ and $`\tau\le7\sqrt k/(10^6 k^4)`$.

For an appearing colour $`c`$ let $`G`$ be its graph on the set $`V_c=\{x:c\in P_x\}`$ and put $`m_c=\mu(V_c)`$. Write $`N_G(A)`$ for all its neighbours of a set $`A`$. For any independent set $`S`$ of $`G`$,

```math
 \nu(S)\le\mu(S\cup N_G(S))\le m_c. \tag{1}
```

For nonempty $`S`$, delete $`N_G(S)`$, which is nonempty and disjoint from $`S`$. Each vertex of $`S`$ loses colour $`c`$ and its unnormalized weight increases by a factor of at least $`b_{d_x}`$. The other surviving weights do not decrease. The total before renormalization must decrease by minimality, proving (1).

For $`v\in V_c`$ write $`B(v)`$ for the ball of radius two about $`v`$ in $`G`$. This ball is the union of at most six independent sets. Indeed the first layer induces no path on four distinct vertices, since such a path closes with $`v`$ to form a five-cycle. This layer has chromatic number at most three, by successively deleting endpoints of longest paths, of degree at most two in the remaining graph. Assign each vertex at distance two a parent in the first layer. Two adjacent vertices at distance two have the same parent, or they close a five-cycle with the parents and $`v`$. Each parent class is inside a neighbourhood, hence is three-colourable by the first-layer argument. Add $`v`$ to any class of the second layer. This proves the assertion.

Choose a ball $`H_c`$ of maximum $`\mu`$-weight and put $`h_c=\mu(H_c)`$. By (1),

```math
 \nu(H_c)\le6m_c. \tag{2}
```

## 2. Random ordering with two different edge sets

Write $`G'`$ for the spanning subgraph of $`G`$ consisting of the edges lying in no triangle of $`G`$. For $`x\in V_c`$ put

```math
 S_x=N_{G'}(x),\qquad T_x=\bigcup_{z\in N_G(x)}N_{G'}(z).
```

Both sets are independent in $`G`$ and they are disjoint. The assertion about $`S_x`$ and disjointness follow from the triangle restriction. For $`a,b\in T_x`$ joined by an edge of $`G`$, choose walks $`xza`$ and $`xwb`$ with last edges in $`G'`$. Neither endpoint can equal $`x`$ since $`T_x`$ contains no neighbour of $`x`$ in $`G`$. Indeed such a neighbour would close a triangle with a last edge. Thus neither endpoint equals either intermediate vertex. If $`z=w`$ we obtain a triangle using an edge of $`G'`$, and otherwise a five-cycle. Both are impossible.

By (1), $`\nu(T_x)\le m_c`$ and $`\nu(S_x)\le h_c`$, the latter since $`S_x\cup N_G(S_x)\subseteq B(x)`$.

Give each vertex an independent exponential clock of rate $`\nu_x`$. Select $`x`$ when the first clock among $`S_x\cup T_x`$ lies in $`S_x`$, leaving it unselected for an empty union. The selected set is independent in $`G`$. Indeed if $`xy`$ is an edge of $`G`$, then $`S_x\subseteq T_y`$ and $`S_y\subseteq T_x`$. Selecting both would require two distinct clocks each to precede the other. Ties have probability zero.

The selection probability is at least $`\nu(S_x)/(m_c+h_c)`$ since the chance a clock rings first in a nonempty set is its rate divided by the total rate there. Applying (1) in expectation now gives

```math
 \sum_{x\in V_c}\nu_x\nu(S_x)\le m_c^2+m_c h_c. \tag{3}
```

The left side counts the edges of $`G'`$ in both orientations, weighted by the products of endpoint weights.

## 3. Paying for the neighbourhoods

For each ordered pair, including repetitions, put $`r_{xy}=|P_x\cap P_y|`$. Thus

```math
 \sum_c m_c^2=\sum_{x,y}\mu_x\mu_y r_{xy}\le Q^2.
```

We claim the stronger inequality

```math
 \sum_c(m_c^2+m_c h_c)\le Q^2+12Q. \tag{4}
```

Expand the extra term as

```math
 \sum_c m_c h_c
 =\sum_y\mu_y\sum_{c\in P_y}\sum_{x\in H_c}\mu_x .
```

For each $`y`$, first keep only $`x`$ with $`d_x\ge d_y/4`$. Then by (2) the sum inside $`\sum_y\mu_y`$ is bounded by

```math
 \frac{2}{\sqrt{d_y}}\sum_{c\in P_y}\nu(H_c)
 \le \frac{12}{\sqrt{d_y}}\sum_{c\in P_y}m_c
 \le 12\sqrt{d_y}.
```

The remaining ordered pairs have $`d_x\lt d_y/4`$. Each pair occurs for at most $`r_{xy}`$ colours since $`H_c\subseteq V_c`$, and

```math
 r_{xy}\le d_x\le\sqrt{d_xd_y}-r_{xy}.
```

Thus their total contribution is at most $`Q^2-\sum_c m_c^2`$, proving (4).

## 4. The cost of edges lying in triangles

We include the elementary weighted estimate. In any four-cycle-free graph on the vertices with weights $`\nu`$, let $`a_x`$ be the sum of weights in the neighbourhood of $`x`$. Distinct vertices have at most one common neighbour. In the expansion of $`\sum_x \nu_x a_x^2`$, the terms with distinct neighbours therefore sum to at most $`\tau W^2`$. Those with repeated neighbour sum to at most $`W\sum_y\nu_y^2\le\tau W^2`$. By Cauchy–Schwarz the ordered edge weight satisfies

```math
 \sum_x\nu_x a_x\le\sqrt{2\tau W^3}.
```

For every edge of $`G`$ in a triangle choose one witness, a common neighbour of its ends in $`G`$. Retain vertices independently with probability $`1/2`$. Keep the edges for which both ends were retained and the witness was discarded. These edges form a four-cycle-free graph, since replacing any edge of a four-cycle by the two edges through its discarded witness would give a five-cycle in $`G`$. Each eligible edge is kept with probability $`1/8`$. Therefore the ordered weight of edges lost in passing from $`G`$ to $`G'`$ is at most $`8\sqrt{2\tau W^3}`$.

Sum (3) over all colours and use (4). The omitted diagonal has weight at most $`\tau W`$. Since every off-diagonal pair has a colour, we conclude

```math
 (Q+6)^2=W^2\le Q^2+12Q+8k\sqrt{2\tau W^3}+\tau W.
```

But $`W\le7\sqrt k`$ and $`\tau\le 7\sqrt k/(10^6 k^4)`$ give

```math
 8k\sqrt{2\tau W^3}+\tau W
 \le\frac{392\sqrt2}{1000}+\frac{49}{10^6 k^3}\lt 1,
```

a contradiction. This proves the theorem.

---

The argument is analytic. The [finite checks](verify.py) are supplementary. This is an author-checked partial result for [Erdős 554](https://www.erdosproblems.com/554), without independent review. The bound is [proved in Lean](FORMALIZATION.md).
