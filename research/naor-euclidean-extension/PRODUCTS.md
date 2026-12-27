# Lipschitz extension from Cartesian products

Research for https://github.com/1337isnot1337/solved-conjectures/issues/3040.
The target is the Euclidean part of Naor's Question 16 at https://arxiv.org/pdf/2112.11523v5#page=11. This **partial upper bound** allows arbitrary gaps in each factor.

**Theorem.** Let $`d_1,\ldots,d_m`$ be positive integers with sum $`d`$, let $`A_i\subseteq\mathbb R^{d_i}`$ be arbitrary nonempty subsets and put $`A=\prod_i A_i\subseteq\mathbb R^d`$ with the ordinary Euclidean metric. Every 1-Lipschitz map $`f:A\to Y`$ to any Banach space has an extension to $`\mathbb R^d`$ with Lipschitz constant at most

```math
 C L,\qquad L=\left(\sum_{i=1}^m d_i^2\right)^{1/4}. \qquad (1)
```

Here $`C`$ is universal. The construction is linear in $`f`$. In particular a product of $`d`$ arbitrary subsets of the line admits the bound $`C d^{1/4}`$. This includes finite grids with unequal spacings, unbounded products and products of perfect nowhere dense sets. No covering or separation assumption is needed.

The proof controls the variance of any scalar Lipschitz function of the rounded Gaussian. The displacement of the rounding itself can be much larger. This distinction matters already for products with finitely many points.

## A variance bound

Consider independent random variables $`X_i`$ in metric spaces with distances $`r_i`$, and write $`X'`$ for an independent copy of $`X=(X_1,\ldots,X_m)`$. If $`h`$ is real and 1-Lipschitz for the square-sum product metric, then

```math
 \mathop{\mathrm{Var}}(h(X))
 \le 2\left(\sum_i\mathbb E\, r_i(X_i,X_i')^4\right)^{1/2}. \qquad (2)
```

It suffices here to take separable metric spaces and finite fourth moments. To prove (2), fix both samples. Independently in each pair of entries choose one by a fair bit $`\varepsilon_i`$, obtaining $`X^\varepsilon`$. Put $`w_i=r_i(X_i,X_i')^2`$ and $`b(\varepsilon)=h(X^\varepsilon)`$. Two bit strings satisfy

```math
 |b(\varepsilon)-b(\xi)|^2\le\sum_{i:\varepsilon_i\ne\xi_i}w_i.
```

Take a median $`M`$ of $`b`$ on the uniform cube. Let $`D`$ be weighted Hamming distance with weights $`w_i`$ to the set where $`b\le M`$. Then $`D`$ vanishes on at least half the cube, and flipping bit $`i`$ changes $`D`$ by at most $`w_i`$. The Doob martingale revealing the bits in order thus gives

```math
 \mathop{\mathrm{Var}}_\varepsilon D\le \frac14\sum_i w_i^2 .
```

Indeed the two conditional means after revealing a bit differ by at most its weight. Also $`(\mathbb E_\varepsilon D)^2\le \frac12\mathbb E_\varepsilon D^2`$ by Cauchy–Schwarz on the support. It follows that $`\mathbb E_\varepsilon D\le(\mathop{\mathrm{Var}}_\varepsilon D)^{1/2}`$. Since $`(b-M)_+^2\le D`$, applying the same argument on the other side of the median yields

```math
 \mathbb E_\varepsilon (b-M)^2\le \left(\sum_i w_i^2\right)^{1/2}.
```

The complementary string $`\bar\varepsilon`$ is also uniform, so the conditional average of $`|b(\varepsilon)-b(\bar\varepsilon)|^2`$ is at most four times this last bound. After averaging over the samples the two complementary selections have the original joint law of $`X,X'`$, by independence of the pairs and their symmetry under swapping. Divide by two and apply Jensen to obtain (2).

## Smoothing

Pass to the closures of the factors using the unique continuous extension of $`f`$. This preserves the Lipschitz constant and is linear in $`f`$. For each factor take a Borel nearest-point map $`q_i`$. Such a selection can be made by taking nested closed dyadic cubes meeting the set of minimizers, breaking ties by fixed enumerations. Each intersection test compares distances to the closed set and to its intersection with a cube. Put $`q=(q_i)_i`$, which is nearest-point selection onto the closed product. For the rest of the proof write $`A`$ for that product, $`\delta_i=\mathop{\mathrm{dist}}(x_i,A_i)`$ for the distance in the closed factor and $`\delta(x)^2=\sum_i\delta_i^2`$.

Let $`G=(G_i)_i`$ be standard Gaussian with independent blocks, and let

```math
 F_s(x)=\mathbb E f(q(x+sG)),\qquad s>0 .
```

These are Bochner integrals of functions with separable range and at most linear growth. If $`a=q(x)`$, comparison to $`a`$ gives

```math
 \|F_s(x)-f(a)\|\le 2\delta(x)+2s\sqrt d . \qquad (3)
```

For $`X_i=q_i(x_i+sG_i)`$, we have $`|X_i-a_i|\le 2(\delta_i+s|G_i|)`$. Thus for independent copies

```math
 \sum_i\mathbb E |X_i-X_i'|^4
 \le C\sum_i\big(\delta_i^4+s^4d_i(d_i+2)\big)
 \le C\big(\delta(x)^4+s^4 L^4\big). \qquad (4)
```

By (2), every scalar 1-Lipschitz function of this rounded vector has standard deviation at most $`C(\delta(x)+sL)`$. For a norm-one real linear functional $`\phi`$ on $`Y`$ and a unit vector $`v`$, differentiate the Gaussian kernel. Subtracting the mean and applying Cauchy–Schwarz gives

```math
 \big|\phi(D_v F_s(x))\big|
 =\frac1s\left|\mathbb E\left[\langle v,G\rangle\left(
       \phi(f(X))-\mathbb E\phi(f(X))\right)\right]\right|
 \le C\left(\frac{\delta(x)}s+L\right).
```

The differentiation is justified by linear growth against the Gaussian kernel. Taking the supremum over $`\phi`$ gives the same bound in norm. The underlying real space suffices for complex targets.

## Interpolation

For $`x\notin A`$ choose a dyadic $`u`$ with $`u\le\delta(x)\le 2u`$. Put $`s=u/L`$ and $`\theta=\delta(x)/u-1`$. Define

```math
 F(x)=(1-\theta)F_s(x)+\theta F_{2s}(x),\qquad
 F|_A=f .
```

The expressions agree at dyadic endpoints. On the layer in question both fixed-scale derivatives are bounded by $`CL`$. By (3) the difference of the fixed-scale values is bounded by $`4\delta(x)+6s\sqrt d\le 14Lu`$ since $`\sqrt d\le L^2`$. The interpolation coefficient has Lipschitz constant at most $`1/u`$. These facts give a local Lipschitz bound $`CL`$ throughout the complement.

For precision, work in a ball where the positive distance varies by a factor less than two. For two points in the same layer, their chord stays at distance at most $`4u`$ from $`A`$ and the derivative bound above still applies up to an absolute factor. For points in adjacent layers, split the chord at any point with the common dyadic distance. This proves the local assertion even at a layer boundary. Estimate (3) gives continuity at the trace. A compact segment avoiding $`A`$ inherits the local bound, while a segment meeting $`A`$ can be split at the first and last contact and the trace bound used between them. This proves (1).

## Scope

For a single factor of dimension $`d`$ the bound in (1) is only $`C\sqrt d`$. For $`d`$ line factors it gives a fourth root uniformly over the factors. We do not claim sharpness for particular grids. For example, a sixth-root estimate for the integer grid is reported at https://arxiv.org/pdf/2112.11523v5#page=141. General Euclidean nets have fourth-root order by the same source. The Gaussian smoothing of nets in Y. Ma's https://doi.org/10.5281/zenodo.24771428 uses a bound on the covering radius. Here (2) and (4) let independent blocks replace that requirement.

OpenAI Codex developed this argument for Cinna Davis. A separate Codex session checked the proof at SHA256 `d957950370affb901077b771715d4419baaa8349a7a069a39027283939a02d94` on 27 December 2026. The review covered the variance estimate, derivative, dyadic interpolation and linearity. It did not assess priority or the historical claims. There is no formal verification.
