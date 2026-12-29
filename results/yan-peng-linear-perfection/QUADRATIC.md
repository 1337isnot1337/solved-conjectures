# A quadratic edge bound with bounded pair degrees

[Overview](README.md) · [Sources and checks](AUDIT.md)

## 1. Statement

Fix integers $`r\ge3`$ and $`k\ge1`$. There are constants $`c=c(r,k)>0`$ and $`t_0=t_0(r,k)`$ with the following property. Suppose a simple $`r`$-graph $`F`$ on $`t\ge t_0`$ vertices satisfies

```math
m=|E(F)|\le c t^2,\qquad
|\{e\in E(F): u,v\in e\}|\le k\quad (u\ne v).
```

Then $`F`$ is Lagrangian-perfect. In particular this applies to every **linear** $`F`$ in this edge range, by taking $`k=1`$.

We prove the link criterion from the [sparse perfection proof](https://github.com/1337isnot1337/solved-conjectures/blob/51c0780f7fec0b31152f4ca7630132cce845cf6e/research/yan-peng-sparse-perfection/PROOF.md) in this new range. Write $`d_q=(q)_r/q^r`$, where $`(a)_b=a(a-1)\cdots(a-b+1)`$. Let $`x`$ be a probability distribution on the vertices of a finite simple $`r`$-graph $`G`$ with at least $`t`$ positive entries. For every $`i`$ of positive mass suppose that $`i`$ and $`r-1`$ independent draws from $`x`$ form an edge with probability at least $`d_{t-1}-t^{-2}`$. We show that $`G`$ contains $`F`$ as a subgraph, including images for isolated vertices.

The idea is to expose all high-degree vertices of the pattern together. There can be a linear number of them. Instead of requiring their images to span a clique, we control the conditional failure probabilities of the edges through each remaining vertex. Bounded pair degree allows those edges to be split into a bounded number of groups, within each of which the exposed vertex sets are disjoint.

## 2. Preparing the host

By [Section 1 of the sparse proof](https://github.com/1337isnot1337/solved-conjectures/blob/51c0780f7fec0b31152f4ca7630132cce845cf6e/research/yan-peng-sparse-perfection/PROOF.md), which uses only the link assumption, we may take a host on $`N_0=t+D_0\le5t`$ vertices, $`D_0\ge0`$, with missing fraction $`\rho_0\le A(D_0+1)/t^2`$ for a constant $`A`$ depending only on $`r`$. If $`m\rho_0\lt1`$, a uniform random injection works with positive probability. Assume otherwise. We will take $`c`$ sufficiently small in terms of $`r,k`$, so in particular $`cA\lt1`$ and $`D_0\ge1`$.

For a host and a subset $`S`$ of at most $`r`$ vertices define $`p(S)`$ to be the fraction of its $`r`$-sets containing $`S`$ that are missing. Write $`p_0`$ for this function on the current host. Delete the vertices $`y`$ with $`p_0(\{y\})>40A/t`$. Since the singleton fractions average to $`\rho_0`$, this deletes at most

```math
N_0\rho_0 t/(40A)\le(D_0+1)/8\le D_0/4
```

vertices. In the remaining host $`J`$ on $`N=t+D`$ vertices, write $`p`$ for the new fractions and $`\rho=p(\varnothing)`$. Since $`D\ge3D_0/4`$ and $`t\le N\le N_0\le5t`$, the denominators for both the empty set and singletons have changed by bounded factors. For some $`C=C(r)\ge1`$ we have

```math
1\le D\le4t,\qquad
\rho\le CD/t^2,\qquad
\rho\le C/t,\qquad
p(\{y\})\le C/t\quad(y\in V(J)).
\qquad (1)
```

Increasing $`C`$ accommodates all four inequalities.

## 3. A conditional bound for injections

Consider a uniform random injection from a specified set into $`N`$ images. An assignment event $`E`$ specifies an injection on $`\ell(E)`$ distinct positions, so $`\Pr(E)=1/(N)_{\ell(E)}`$. Two assignment events meet if they share a position or an image. For a finite indexed family of forbidden assignments, each of positive length, put

```math
w_E=2^{\ell(E)}\Pr(E).
```

Suppose the sum of $`w_E`$ over events using any one position or any one image is at most $`1/16`$. Then the probability of avoiding all forbidden assignments is positive. Moreover, given this avoidance, any assignment event $`B`$ has probability at most $`2^{\ell(B)}\Pr(B)`$.

Indeed by the [switching argument for injections](https://github.com/1337isnot1337/solved-conjectures/blob/51c0780f7fec0b31152f4ca7630132cce845cf6e/research/yan-peng-sparse-perfection/PACKING.md), the probability of $`B`$ does not increase when we condition on avoiding events that do not meet it. We prove the stated bound conditioned on avoidance of any subfamily, inducting on its size. Smaller conditioning sets give positive avoidance probability at the next size since every $`w_E\le1/16`$. Condition first on avoidance of nonmeeting events. If meeting events remain, avoid them successively. By induction their simultaneous avoidance has conditional probability at least

```math
\prod_{E\text{ remaining}}(1-w_E)
\ge\exp\left(-2\sum_{E\text{ remaining}}w_E\right)
\ge\exp(-\ell(B)/4)\ge2^{-\ell(B)}.
```

Here the remaining events use at least one of $`2\ell(B)`$ specified positions and images. Dividing the nonmeeting bound by this probability proves the induction. The test assignment $`B`$ may be outside the forbidden family. Empty test assignments are immediate.

## 4. What to forbid on the high-degree vertices

Let $`\varepsilon=1/(64r)`$, $`B_0=4^r`$, $`M=16 B_0`$, $`L=rk+1`$. Choose small positive $`\eta,\delta`$ such that

```math
(1+2M)\delta C+2L\eta\le\varepsilon .
\qquad (2)
```

Let $`H`$ be the vertices of degree greater than $`\delta t`$ in $`F`$, and $`h=|H|\le rm/(\delta t)\le rc t/\delta`$. We may insist $`h\le t/2`$. Choose a uniform injection $`f:H\to V(J)`$. For every edge $`e`$, let

```math
U_e=e\cap H,\qquad p_e=p(f(U_e)).
```

This fraction is always computed in the whole $`J`$. Averaging over all completions gives $`\mathbb E p_e=\rho`$. Conditional on the image of one vertex of $`U_e`$ being $`y`$, the average is $`p(\{y\})`$.

For every $`e\subseteq H`$ forbid each assignment on $`e`$ giving a missing edge. For the other edges the requirement will be

```math
\sum_{e\ni v} p_e\le\varepsilon\quad(v\notin H).
\qquad (3)
```

The edges through $`v`$ with $`|U_e|\le1`$ contribute at most $`\delta C`$ by (1). Divide its remaining edges into at most $`L`$ groups so that within each group the sets $`U_e`$ are disjoint. This is possible by greedy coloring. Each high vertex of such an edge is in at most $`k-1`$ other edges through $`v`$.

For one group $`g`$ and integer $`j\ge0`$, put

```math
I_j=(2^{-j-1},2^{-j}],\quad
\beta_{ej}=\Pr(p_e\in I_j),\quad
a_{gj}=\sum_{e\in g}\beta_{ej},\quad
s_{gj}=\left\lceil M a_{gj}+\eta\frac{2^j}{(j+1)^2}\right\rceil .
```

For each choice of $`s_{gj}`$ distinct edges in $`g`$, forbid all assignments on the union of their $`U_e`$ which put every chosen $`p_e`$ in $`I_j`$. Only finitely many levels are relevant, since the list of possible positive fractions is finite. Forbidding these assignments puts the number of edges in this level strictly below the real number inside the ceiling. Thus the contribution of the group is at most

```math
\sum_{j\ge0} 2^{-j} M a_{gj}+\eta\sum_{j\ge0}(j+1)^{-2}
\le 2M |g|\rho+2\eta,
```

using $`2^{-j}\lt 2p_e`$ on level $`j`$. Summing over the groups and using (2) yields (3).

## 5. Bounding the weights of forbidden assignments

For one group and level abbreviate $`s=s_{gj}`$ and $`a=a_{gj}`$. Take $`s`$ particular edges. The sum of weights of their forbidden assignments is at most

```math
\prod_{e\text{ chosen}} B_0\beta_{ej}.
\qquad (4)
```

Indeed the $`U_e`$ are disjoint. Ignoring possible image collisions between them bounds the number of assignments above by the product of $`(N)_{|U_e|}\beta_{ej}`$. Each assignment of total length $`\ell\le h\le N/2`$ has weight at most $`(4/N)^\ell`$, giving (4).

To sum over choices containing one particular edge $`e`$, the factors for the other $`s-1`$ edges cost at most

```math
\frac{(B_0 a)^{s-1}}{(s-1)!}\le 2^{-(s-1)}.
\qquad (5)
```

For $`s=1`$ use the empty product. For $`s\ge2`$, use $`a\le s/M`$ and $`u!\ge(u/\exp(1))^u`$ at $`u=s-1`$. The factorial in the denominator comes from summing over unordered choices of distinct edges.

By Markov's inequality the factor for $`e`$ itself is bounded by

```math
B_0\beta_{ej}\le B_0 2^{j+1}\rho\le B_0 2^{j+1}C/t .
```

If counting only assignments using a specified image $`y`$ on this edge, we may replace that factor in (4) by

```math
B_0\Pr(p_e\in I_j,\ y\in f(U_e))
\le B_0\frac{|U_e|}{N}2^{j+1}p(\{y\})
\le B_0 r 2^{j+1}C/t^2.
```

This follows by fixing the position of $`y`$ and applying the conditional expectation from Section 4. Crucially,

```math
\sum_{j\ge0}2^j\,2^{-(s_{gj}-1)}
\le 2\sum_{j\ge0}2^j\,2^{-\eta 2^j/(j+1)^2}\lt\infty,
```

uniformly in the pattern, since $`2^j/(j+1)^2`$ eventually exceeds $`2^{j/2}`$.

For each edge in a group the sum over levels and choices containing that edge therefore costs $`O_{r,k}(1/t)`$ in weight, or $`O_{r,k}(1/t^2)`$ when a particular image must occur on the edge. Each edge participates in at most $`r`$ groups across all low-degree vertices. For edges entirely within $`H`$, the same bounds follow directly from the missing probability $`\rho`$ and the singleton bounds (1), multiplying by $`2^r`$ for the weight.

Every edge counted uses at least two vertices of $`H`$. A specified high vertex belongs to at most $`k(h-1)`$ such edges, and altogether there are at most $`k\binom h2`$ such edges. Hence, for $`h\ge1`$, the total forbidden weight through a given position is $`O_{r,k}(h/t)`$, and that through a given image is $`O_{r,k}((h/t)^2)`$. These sums may overcount, which is harmless. If $`h=0`$ there are no forbidden assignments. Taking $`c`$ small enough ensures the bounds of Section 3.

## 6. Finishing the embedding

Condition the injection of $`H`$ on avoiding the forbidden assignments. By Section 3 every specified map of $`U_e`$ now has probability at most $`2^r`$ times its original probability. Since $`p_e`$ depends only on this map and is nonnegative, some avoiding $`f`$ satisfies

```math
\sum_{e\in E(F)}p_e\le 2^r m\rho .
\qquad (6)
```

Fix this $`f`$. All fully mapped edges are present and (3) holds.

We give the counts for applying the [second and third steps of the injection argument](https://github.com/1337isnot1337/solved-conjectures/blob/51c0780f7fec0b31152f4ca7630132cce845cf6e/research/yan-peng-sparse-perfection/PACKING.md). Take a uniform injection of the remaining vertices to the $`N-h`$ unused images. For every edge with $`j\ge1`$ unmapped positions, forbid the assignments on them completing a missing edge. The number of such assignments is at most $`(N-r+j)_j p_e`$. Let

```math
R=\frac{r 2^r m\rho}{\varepsilon}.
```

By (1), $`R\le r 2^r c C D/\varepsilon`$. Choose $`c`$ small enough also to give $`R\le D`$ and $`h+R\le N/(4r)`$. These and all previous smallness conditions involve only $`r,k`$.

With $`n`$ available images, before and after up to $`R`$ additional deletions, $`n\ge t-h`$ and $`(n)_j/(N)_j\ge1-j(h+R)/(N-r+1)\ge1/2`$. The total probability of the assignments from an edge is thus at most $`2p_e`$. Before the deletions, each domain position has load at most $`2\varepsilon`$ by (3), where load sums the probabilities of assignments mentioning that position. Total image load is at most $`2r\sum_e p_e\le 2R\varepsilon`$ by (6). Delete all images of load greater than $`2\varepsilon`$. There are at most $`R`$. Remaining probabilities grow by a factor at most two. All loads are now at most $`4\varepsilon`$, precisely the bound used in [Section 3 of the packing proof](https://github.com/1337isnot1337/solved-conjectures/blob/51c0780f7fec0b31152f4ca7630132cce845cf6e/research/yan-peng-sparse-perfection/PACKING.md). Its switching and induction argument produces the required injection.

## 7. Consequences and remaining gap

Every maximizing weighting of an $`F`$-free host at normalized value at least $`d_{t-1}-t^{-2}`$ therefore has support of size at most $`t-1`$, by equal link probabilities on the support. This gives $`\pi_\lambda(F)=d_{t-1}`$, with equality precisely for hosts containing $`K_{t-1}^{(r)}`$, and the same second maximum as in [Sections 3 and 4 of the sparse proof](https://github.com/1337isnot1337/solved-conjectures/blob/51c0780f7fec0b31152f4ca7630132cce845cf6e/research/yan-peng-sparse-perfection/PROOF.md).

The [exact Turán result for extensions](https://github.com/1337isnot1337/solved-conjectures/blob/51c0780f7fec0b31152f4ca7630132cce845cf6e/research/yan-peng-sparse-perfection/EXTENSIONS.md) also applies after a further decrease of $`c`$. In its proof, replace the estimate on the minimum pattern degree by $`d_F(a)\le rc t`$. This still leaves an uncovered pair through $`a`$ and keeps the sum of the failure probabilities for edges through $`a`$ below $`1/2`$ for large $`t`$ and then large host order, provided $`5^{r-1}r(r-1)c\lt1/4`$. The rest uses only these properties and the link criterion proved here.

This establishes a positive fraction of the quadratic edge range, with no bound on vertex degree beyond what the pair condition implies. The [general theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/yan-peng-linear-perfection/GENERAL.md) treats the full linear case for sufficiently large orders at each fixed rank at least three. That result covers the remaining cases of [Yan–Peng Conjecture 1.5(1)](https://arxiv.org/pdf/1810.13077v1#page=4), including systems in which every pair is covered and $`m=t(t-1)/(r(r-1))`$. $`\square`$
