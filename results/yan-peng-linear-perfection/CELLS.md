# Concentration in cells

[Exact reduction](EXACT.md) · [Sampling representatives](ROUNDING.md)

Work along a purported sequence of counterexamples as in [the reduction](EXACT.md), in fixed uniformity $`r\ge3`$. Write $`B=\binom r2`$. All constants in $`O_r(\cdot)`$ may depend on $`r`$ only. Pass to an optimal probability measure on each finite host. On its support let $`w_v=t x_v`$ be the scaled mass, with sum $`t`$. Let $`P`$ be the probability of an edge on independent draws from $`x`$. We have

```math
P>d_{t-1},\qquad d_n=(n)_r/n^r,\qquad
1-P\le B/t+O_r(1/t^2).
```

Write $`h(u,v)`$ for the edge probability with two draws fixed to $`u,v`$, in particular $`h(v,v)=0`$.

## 1. Geometry

The edge probability with any one draw fixed at a support point is $`P`$, by first variation and averaging. Consequently

```math
\sum_u w_u(1-h(u,v))=t(1-P)\le B+O_r(1/t).
\qquad (1)
```

In particular every mass is bounded. On the space of zero-sum directions the matrix $`h`$ is negative semidefinite, by second variation of the polynomial for $`P`$, whose Hessian is $`r(r-1)h`$. The matrix with entries $`1-h(u,v)`$ is positive semidefinite on the whole space. Indeed it is so on those directions, its product with $`x`$ is constant and its quadratic form on $`x`$ is $`1-P`$. Its diagonal is one. A Gram representation by unit vectors shows that

```math
\mathrm{dist}(u,v)=\sqrt{h(u,v)}
```

is a pseudometric, being Euclidean distance divided by $`\sqrt 2`$.

## 2. Small neighborhoods must have enough mass

For $`0\lt\tau<1/2`$ let $`N_\tau(v)=\{u:h(u,v)\le\tau\}`$ include $`v`$, and write

```math
b_v(\tau)=\sum_{u\in N_\tau(v)} w_u,\qquad
Q_\tau=\sum_v w_v b_v(\tau).
```

All $`b_v(\tau)`$ are at most $`M=4B`$ for large $`t`$, by (1). We claim that for every fixed such $`\tau`$,

```math
Q_\tau\ge (1-o(1))t.
\qquad (2)
```

This is where we use the embedding hypothesis with spare vertices in [the reduction](EXACT.md). Suppose instead $`Q_\tau\le(1-\zeta)t`$ on a subsequence, with $`\zeta>0`$. Take $`m=\lceil L t\rceil`$ independent draws from $`x`$ for a sufficiently large constant $`L`$. Keep the draw at index $`i`$ if no earlier draw is in its neighborhood. The retained vertices are distinct and no two have $`h\le\tau`$. The expected count is

```math
\sum_v w_v\frac{1-(1-b_v(\tau)/t)^m}{b_v(\tau)}
\ge \sum_v w_v\int_0^L \exp(-s b_v(\tau))\,ds
\ge t\int_0^L\exp(-s(1-\zeta))\,ds.
```

The last inequality is Jensen's. The right side exceeds $`(1+\xi)t`$ for some constant $`\xi>0`$. As the count is bounded by $`m`$, it exceeds $`(1+\xi/2)t`$ with probability bounded below by a positive constant.

Here are details ensuring that retained pairs still have many completions. Condition on the values $`u,v`$ at any two distinct sample indices, with $`h(u,v)>\tau`$. Count ordered $`r-2`$ tuples of other sample indices completing their values to an edge, with each of the completing draws **isolated**, meaning that no other draw lies in its neighborhood. Isolated draws are kept. For each tuple of distinct indices the probability of an edge with all completing values outside the neighborhoods of $`u,v`$ and of each other is at least $`\tau-O_r(M/t)`$. Conditional on these values, avoiding their neighborhoods in all remaining draws costs a factor at least $`(1-(r-2)M/t)^m`$. Thus the expectation of the count is at least $`c_0 t^{r-2}`$ for some constant $`c_0>0`$.

Uniformly in the two fixed values the probability of a count below half that bound is smaller than every inverse power of $`t`$. Indeed with this same high probability every sampled point has at most $`(\log t)^2`$ sample indices in its neighborhood, by the binomial tail bound conditional on each value, allowing two fixed draws. Between two such inputs differing at $`j`$ indices, at most $`O(j(\log t)^2)`$ indices can change value or isolation status. For an unchanged index losing or gaining isolation, a changed draw in one of the inputs is a neighbor. The count is therefore Lipschitz in Hamming distance on this typical set, with constant $`H=O_{r,L}(t^{r-3}(\log t)^2)`$. Extend to the whole space by taking the infimum of the value on a typical input plus $`H`$ times distance to that input, then clipping to $`[0,m^{r-2}]`$. The expectation changes by $`o(1)`$. Bounded differences on the independent unfixed coordinates gives the claimed tail, since $`t^{2r-4}/(m H^2)`$ grows at least as a positive constant times $`t/(\log t)^4`$. A union bound over index pairs suffices, regardless of the support size.

The expected number of missing $`r`$-sets among retained vertices is $`O_{r,L}(t^{r-1})`$ by counting all sampled index sets and using $`1-P`$. Markov's inequality thus gives an outcome with both previous guarantees and at most a constant times $`t^{r-1}`$ missing sets. Delete vertices in more than $`C_0 t^{r-2}`$ such sets. With $`C_0`$ large enough only a sufficiently small constant times $`t`$ are deleted, costing at most $`(r-2)m^{r-3}`$ ordered completions per pair per deletion. This leaves a host meeting the spare-vertex hypothesis, a contradiction proving (2).

## 3. Nearly all points have a large small ball

For every fixed $`0\lt\beta<1/2`$ and $`a>0`$, the total mass of points with $`b_v(\beta)<1-a`$ is $`o(t)`$. To prove this take any fixed $`0\lt\tau<\beta`$. With first draw fixed at $`v`$, consider events that a pair of draws are neighbors at threshold $`\tau`$ and the tuple fails to be an edge. For a pair incident to the first draw the probability is at least $`(1-\tau)b_v(\tau)/t`$. For a pair not incident to it, the neighborhood event alone has probability $`Q_\tau/t^2`$. Let $`e_v/t`$ be the sum over these latter pairs of probabilities of the neighborhood event **and** success. Averaging $`e_v`$ with distribution $`x`$ gives at most $`\binom{r-1}2\tau Q_\tau/t=O_r(\tau)`$.

Any two distinct neighborhood events intersect with probability $`O_r(t^{-2})`$, including with one draw fixed, by the uniform ball bound. The first two inclusion-exclusion terms, followed by (2), yield

```math
B+O_r(1/t)\ge t(1-P)
\ge (r-1)(1-\tau)b_v(\tau)+\binom{r-1}2(1-o(1))-e_v-O_r(1/t).
```

Hence the mean positive part of $`b_v(\tau)-1`$ is $`O_r(\tau)+o(1)`$. By (2) the mean negative part satisfies the same bound. Use $`b_v(\beta)\ge b_v(\tau)`$ and let $`\tau`$ tend to zero after $`t`$. This proves the assertion.

## 4. The partition

Fix $`a=1/10`$. For any sufficiently small **fixed** $`\delta>0`$ we obtain disjoint cells $`C_1,\ldots,C_n`$, with a remainder $`E`$, and a fixed $`\beta>0`$ having these properties.

1. Each cell has mass $`W_i\in[1-a,M]`$ and $`h\le\delta`$ internally. Between distinct cells $`h\ge\beta`$. Each cell contains a core of mass at least $`1-a`$ with $`h\ge\beta`$ to every point of $`E`$. A point of $`E`$ can have $`h<\beta`$ to points of at most one cell.
2. Each point of $`E`$ has $`b_v(\beta)<1-a`$. Write $`s=\sum_{v\in E}w_v`$. We have $`s=o(t)`$, $`n=t+o(t)`$ and
   $`D=\sum_i\sum_{u,v\in C_i} w_u w_v h(u,v)=o(t)`$.

For the construction use balls in the pseudometric of radius $`z>0`$ and set $`\beta=z^2`$. Choose a maximal disjoint family of these closed balls of mass at least $`1-a`$. Join centers at distance at most $`10z`$. Each connected component has bounded size. Indeed choose an integer $`m_0>M/(1-a)`$. If there were a connected set of $`m_0`$ centers then all their disjoint balls would be contained in a ball of radius $`(10m_0+1)z<1/\sqrt 2`$ for small enough $`z`$, contradicting the mass bound. Take the union of the radius-$`3z`$ balls of the centers of each component as one cell. Choose $`z`$ small enough in terms of $`r,\delta`$ that its diameter is at most $`\sqrt\delta`$. Different cells have distance greater than $`4z`$. Use one original radius-$`z`$ ball as core. Any point with $`b_v(\beta)\ge1-a`$ is at distance at most $`2z`$ from a center by maximality. This proves the separation properties and $`s=o(t)`$.

For the remaining assertions take any fixed $`0\lt\tau<\beta`$. Define a pair event by either membership in a common cell or being neighbors at threshold $`\tau`$. Its neighborhoods have bounded mass. The sum of the weights $`w_u w_v(1-h(u,v))`$ over this relation is at most $`t+O_r(1)`$, by the same two-term inclusion-exclusion bound on the $`B`$ pairs, now without fixed draws. The neighborhood pairs alone contribute at least $`(1-\tau)Q_\tau`$. Thus pairs within cells outside the smaller relation have total weight $`O_r(\tau)t+o(t)`$ before the factor $`1-h`$, since $`1-\delta\ge1/2`$. This proves $`D=o(t)`$ on letting $`\tau`$ decrease to zero.

Also, for $`v`$ in a cell, $`b_v(\tau)`$ and its cell mass differ in mean absolute value by at most $`O_r(\tau)+o(1)`$, since the extra neighborhood pairs reaching $`E`$ have weight at most $`Ms`$. Combining with Section 3 and letting $`\tau`$ decrease shows $`\sum_i W_i |W_i-1|=o(t)`$. The lower bound on $`W_i`$ and $`\sum_i W_i=t-s`$ imply $`n=t+o(t)`$.
