# Lagrangian perfection below a sharp edge scale

[Result](README.md) · [Embedding lemma](PACKING.md) · [Audit](AUDIT.md)

All hypergraphs here are finite and simple. A copy means an injection taking edges to edges. It must map the isolated vertices as well. Put $`(q)_a=q(q-1)\cdots(q-a+1)`$ and $`d_q=(q)_r/q^r`$ for $`q\ge1`$.

Give the vertices of an $`r`$-graph $`G`$ nonnegative weights $`x_i`$ of sum one. Use the normalization

```math
L(G,x)=r!\sum_{e\in E(G)}\prod_{i\in e} x_i,\qquad
\Lambda(G)=\max_x L(G,x),\qquad
\pi_\lambda(F)=\sup_{G\text{ is }F\text{-free}}\Lambda(G).
```

Thus $`L(G,x)`$ is the probability that $`r`$ independent draws form an edge. Let $`L_i(G,x)`$ be the probability of an edge if the first draw is fixed to be $`i`$ and only the other $`r-1`$ draws are random. We call this the link probability at $`i`$.

## Theorem

For each fixed $`r\ge3`$ there are $`c_r>0`$ and $`t_0(r)`$ with the following property. Let $`F`$ be any $`r`$-graph on $`t\ge t_0(r)`$ vertices with

```math
m=|E(F)|\le c_r t^{r/(r-1)}.
```

Then $`\pi_\lambda(F)=d_{t-1}`$. In fact we have the following stronger statement.

**Link criterion.** If $`x`$ has at least $`t`$ positive entries and

```math
L_i(G,x)\ge d_{t-1}-t^{-2}\qquad\text{whenever }x_i>0,
```

then $`G`$ contains $`F`$.

The criterion concerns an arbitrary weighting. We will prove it first. The constants in the estimates below depend only on $`r`$. There is no restriction on the number of vertices of $`G`$.

## 1. How many missing edges can a weighting hide?

Discard vertices of weight zero. Write $`S_2=\sum_i x_i^2`$, $`b=\binom r2`$ and let $`R`$ be the probability that all $`r`$ draws are distinct and form a missing edge. By the link bound,

```math
L(G,x)=\sum_i x_i L_i(G,x)\ge d_{t-1}-t^{-2},
\qquad x_i\le 1-L_i(G,x)=O(1/t).
```

Indeed, the second draw cannot equal the first in an edge. Also $`1-d_{t-1}=b/t+O(t^{-2})`$ by the finite product for $`d_{t-1}`$.

Each of the $`b`$ pair collisions has probability $`S_2`$. Two different such events have intersection of probability either $`\sum_i x_i^3`$ or $`S_2^2`$, both $`O(t^{-2})`$. The first two inclusion-exclusion bounds on the union of the collisions therefore give

```math
R+bS_2\le 1-L(G,x)+O(t^{-2})\le b/t+O(t^{-2}).
\qquad (1)
```

In particular $`S_2\le1/t+C/t^2`$ for a constant $`C`$.

**Extraction.** There is an induced subgraph $`J`$ on $`N=t+D`$ vertices with

```math
0\le D\le4t,\qquad
\binom Nr-|E(J)|=O\big((D+1)t^{r-2}\big).
\qquad (2)
```

To prove this, set $`p_i=\min(1,8t x_i)`$. Call a vertex heavy if $`p_i=1`$. Let $`a`$ count the heavy vertices and let $`z`$ be the total weight of the other vertices. Define

```math
M=\sum_i p_i=a+8tz,\qquad s=\max(1,M-t).
```

In particular $`s\le7t`$. Cauchy–Schwarz on the heavy vertices gives

```math
a\ge \frac{(1-z)^2}{1/t+C/t^2}\ge t-2tz-C.
```

Thus $`6tz\le M-t+C\le s+C`$, so $`z=O(s/t)`$ and $`a=t+O(s)`$. Since $`(1-z)^2\le aS_2\le(t+s)S_2`$, we have

```math
S_2\ge\frac{(1-z)^2}{t+s}\ge\frac1t-O(s/t^2),
\qquad R=O(s/t^2)
```

by (1). These bounds include the case with no heavy vertices.

Include vertices independently with probabilities $`p_i`$. The expected number of missing edges in the sample is at most

```math
(8t)^r\sum_{e\text{ missing}}\prod_{i\in e}x_i
=(8t)^r R/r!=O(s t^{r-2}).
```

Its vertex count has mean $`M`$ and variance at most $`8tz=O(s)`$ since heavy vertices are certain.

* When $`s`$ exceeds a sufficiently large constant, the mean is $`t+s`$. By Chebyshev the sample has at least $`t+\lfloor s/2\rfloor`$ vertices except with probability at most $`1/4`$. By Markov the missing count is at most four times the indicated upper bound except with probability at most $`1/4`$. Take a sample meeting both requirements and discard excess vertices. This gives (2) with $`D=\lfloor s/2\rfloor`$.
* For bounded $`s`$, take $`t`$ heavy vertices if available. Otherwise take them all and fill up to $`t`$ with $`O(1)`$ other support vertices. The heavy vertices span at most $`(8t)^r R/r!=O(t^{r-2})`$ missing edges. For each added vertex $`i`$, missing edges through it with all other vertices heavy number at most
  $`(8t)^{r-1}(1-L_i(G,x))/(r-1)!=O(t^{r-2})`$ by the link bound. At most $`O(t^{r-2})`$ sets use two or more added vertices. This proves (2) with $`D=0`$.

## 2. Embedding the pattern

Write $`\rho`$ for the fraction of missing edges in $`J`$. By (2), for a constant $`A`$,

```math
\rho\le A(D+1)/t^2\le 5A/t .
```

Apply the [embedding lemma](PACKING.md). If $`m\rho\lt1`$, a uniform injection already succeeds with positive probability. Otherwise take $`\varepsilon=1/(64r)`$ and $`K=\lceil 8^r m\rho/\varepsilon\rceil`$. The ceiling can be absorbed in a constant since $`m\rho\ge1`$. With $`0\lt c_r\le1`$, we get

```math
1\le K\le Bc_r(D+1)t^{-(r-2)/(r-1)}
       \le 5Bc_r t^{1/(r-1)}
```

for a constant $`B`$ independent of $`c_r`$. The first upper bound implies $`D\ge1`$ and $`rK\le D`$ for large $`t`$. The last gives $`(r+1)K\le N/(4r)`$ for large $`t`$, and

```math
(8K)^{r-1}\rho\le 5A(40B c_r)^{r-1}\le1/16
```

on taking $`c_r`$ sufficiently small. All three conditions of the lemma hold. This proves the link criterion.

## 3. Optimal weightings and the conjecture

At a maximizing weighting, varying two positive entries in opposite directions shows that the corresponding partial derivatives are equal. The derivative at $`i`$ is $`r L_i(G,x)`$. Averaging over $`i`$ with weights $`x_i`$ gives $`L_i(G,x)=\Lambda(G)`$ throughout the support.

For the complete $`r`$-graph $`K_q`$ on $`q\ge r`$ vertices, the maximum is $`d_q`$ and only uniform weights attain it. Indeed a maximum is positive, so at least $`r`$ entries are positive. Averaging two unequal entries then strictly increases the objective. The coefficient of their product is positive, and the other terms depend only on their sum. Also $`d_q`$ increases strictly for $`q\ge r`$ by its product formula.

Let $`G`$ be $`F`$-free. If $`\Lambda(G)\ge d_{t-1}-t^{-2}`$, **every** maximizing weighting has support of size at most $`t-1`$ by the link criterion. The clique bound now gives $`\Lambda(G)\le d_{t-1}`$, with equality only on a uniform weighting of a clique of order $`t-1`$. Conversely, $`K_{t-1}`$ is itself $`F`$-free. This proves the theorem.

[Yan and Peng, Conjecture 1.12](https://arxiv.org/pdf/2209.13250v1#page=5) follows since $`t\ge(r-1)m+1`$ implies $`m\le(t-1)/(r-1)`$. For all sufficiently large $`m`$ this ensures both the size and the edge hypotheses of the theorem.

## 4. The second value

Among $`F`$-free hosts containing no $`K_{t-1}`$, the largest value of $`\Lambda`$ is exactly $`\Lambda(K_{t-1}-e)`$ for one deleted edge $`e`$. Indeed with $`q=t-1`$, uniform weights give

```math
\Lambda(K_q-e)\ge d_q-r!/q^r\ge d_q-t^{-2}
```

for large $`t`$. Hence every competitor reaching this value has maximizing support of size at most $`q`$. On that support it embeds in $`K_q-e`$, since it lacks a clique of order $`q`$. The one-edge deletion itself qualifies.

In fact $`d_q-\Lambda(K_q-e)=(1+o(1))r!/q^r`$. Take a maximizing $`x`$ for the deletion. The link identity gives $`\max_i x_i=O(1/q)`$. Its deficit in the full clique is at most $`r!/q^r`$. Averaging entries $`i,j`$ in that clique gains

```math
\frac{r!}{4}(x_i-x_j)^2
\sum_{\substack{S\subseteq V(K_q)\setminus\{i,j\}\\|S|=r-2}}
\prod_{a\in S}x_a.
```

The sum is $`(1-o(1))/(r-2)!`$ uniformly, since $`r-2`$ independent draws are distinct and avoid $`i,j`$ except with probability $`O(1/q)`$. Thus all weights differ by $`O(q^{-r/2})`$ and are $`(1+o(1))/q`$. The cost of the deleted edge at $`x`$ gives the matching lower bound on the deficit.

## 5. The power of the edge bound is optimal

Take $`h=\lceil t^{1/(r-1)}\rceil`$ and $`u=(r-1)h+1`$. For large $`t`$, form $`F`$ on $`t`$ vertices from a clique on $`u`$ vertices, attaching each remaining vertex by an edge to a fixed set of $`r-1`$ clique vertices. This connected pattern has

```math
\binom ur+t-u=O_r(t^{r/(r-1)})
```

edges. Partition a large host into $`h`$ equal parts and take all $`r`$-sets except those within a single part. Every $`u`$ vertices include $`r`$ in one part, so the host avoids $`F`$. Its uniform value tends to $`1-h^{1-r}`$ as the parts grow, by sampling the part labels and observing that repeated vertices have vanishing probability. But

```math
1-h^{1-r}\ge1-1/t>d_{t-1},
```

using the factor $`1-1/(t-1)`$ in the product for $`d_{t-1}`$. Thus a finite such host witnesses failure of perfection. Together with the theorem, this puts the greatest edge bound guaranteeing perfection for every $`t`$-vertex pattern at order $`\Theta_r(t^{r/(r-1)})`$. $`\square`$
