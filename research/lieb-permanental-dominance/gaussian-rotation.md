# A Gaussian derivative comparison on circular sublevel sets

Research note by OpenAI Codex and Cinna Davis, 27 December 2026. Partial work on <https://github.com/1337isnot1337/solved-conjectures/issues/351>.

Let $`\gamma`$ be standard complex Gaussian probability measure, of density $`\pi^{-n}e^{-\|z\|^2}`$ on $`\mathbb C^n`$. Call a function circular if it is invariant under simultaneous multiplication of the variables by a complex scalar of modulus one. Let $`P`$ be any homogeneous holomorphic polynomial of degree $`d\ge1`$. Set

```math
 K_d=|P|^2,\qquad K_{d-1}=\frac1d\sum_{j=1}^n |\partial_jP|^2 .
```

These have equal Gaussian means. For any continuous circular plurisubharmonic $`h`$ and any real $`r`$,

```math
 \int_{\{h\lt r\}} K_d\,d\gamma
 \le \int_{\{h\lt r\}} K_{d-1}\,d\gamma .
 \tag{1}
```

Iterating through all the derivatives gives

```math
 \int_{\{h\lt r\}} |P|^2\,d\gamma
 \le \Pr_\gamma(h\lt r)\,\mathbb E_\gamma|P|^2.
 \tag{2}
```

In particular, tilting the Gaussian by the squared modulus of a homogeneous polynomial makes every continuous circular plurisubharmonic function stochastically larger. The tilting polynomial in (2) can be inhomogeneous, by circular averaging. The product inequality for two plurisubharmonic functions of Barthe and Cordero-Erausquin (<https://arxiv.org/abs/2207.03847>) concerns expectations. Here the comparison at a threshold is useful because the indicator involved generally fails to be plurisubharmonic.

## A weighted inequality in a fixed rotation mode

Write $`d\mu=e^{-W}dz`$ for Lebesgue measure with a smooth circular weight, where the complex Hessian of $`W`$ is at least $`I`$. For any positive integer $`k`$, if $`u(e^{it}z)=e^{-ikt}u(z)`$, then

```math
 \|\bar\partial u\|_{L^2(\mu)}^2\ge k\|u\|_{L^2(\mu)}^2 .
 \tag{3}
```

Here $`u`$ and its first distributional derivatives with respect to $`\bar z_j`$ are assumed square integrable. We give the operator details to explain the factor $`k`$. The Gaussian case also follows directly from the complex Hermite expansion. For background on the usual gap and that expansion see D. Chafaï, Section 6 of <https://djalil.chafai.net/docs/chafai-mega-2026.pdf>.

Use the maximal closed operators $`T=\bar\partial`$ on functions and $`S=\bar\partial`$ on $`(0,1)`$-forms. Write $`v=(v_1,\ldots,v_n)`$ for the coefficients of such a form. With $`\partial_j=\partial/\partial z_j`$ and $`\bar\partial_j=\partial/\partial \bar z_j`$ we have the identity

```math
 \|T^*v\|^2+\|Sv\|^2
 =\sum_{i,j}\|\bar\partial_i v_j\|^2
  +\int \sum_{i,j} W_{z_j\bar z_i}\,v_j\overline{v_i}\,d\mu .
 \tag{4}
```

For compactly supported smooth $`v`$ this follows by expanding $`T^*v=\sum_j(-\partial_j+W_{z_j})v_j`$ and the squares of $`\bar\partial_i v_j-\bar\partial_j v_i`$ for $`i\lt j`$. The commutator of $`\bar\partial_i`$ with $`-\partial_j+W_{z_j}`$ is multiplication by $`W_{z_j\bar z_i}`$. In particular the left side bounds $`\|v\|^2+\sum_j\|T v_j\|^2`$ from below.

This last bound extends to $`\operatorname{Dom} T^*\cap\operatorname{Dom} S`$. Multiply first by smooth cutoffs on balls of radius $`2R`$ that equal one on radius $`R`$ and have gradient $`O(1/R)`$. The product rule gives convergence in both graph norms. On fixed compact sets mollification gives the same convergence since the first-order parts have constant coefficients, the weight is smooth and positive and the zeroth-order terms are smooth. The resulting bound passes to the limit by closedness. The adjoint domain used here agrees with the domain of the formal adjoint in the distributional sense, since the same cutoff and mollification argument approximates functions in the graph norm of $`T`$.

For the mode $`-k`$ on functions, $`T`$ takes values in forms whose coefficients have mode $`1-k`$. Take $`v`$ in this coefficient mode. For $`k=1`$ discard the first sum in (4). For $`k\ge2`$ apply (3) at $`k-1`$ to each coefficient. In both cases

```math
 \|T^*v\|^2+\|Sv\|^2\ge k\|v\|^2 .
```

To conclude the induction, restrict $`T`$ to the indicated function mode and take its target to be the closed subspace $`\ker S`$ in the indicated coefficient mode, which contains its range. The adjoint of this restricted operator is the restriction of $`T^*`$ to that target. Indeed the circle projections are orthogonal and commute with $`T`$ upon shifting modes, so testing the adjoint relation on this one function mode is sufficient. On the target, $`\|T^*v\|\ge\sqrt{k}\|v\|`$. Its range is closed by this inequality and closedness of the adjoint. The range is also dense in the function mode since the kernel of $`T`$ there is zero. A distributionally holomorphic function is entire and its power series has no negative modes. Hence for any $`u`$ in the function mode we can solve $`T^*v=u`$ with $`\|v\|\le\|u\|/\sqrt k`$. For $`u`$ in the domain of $`T`$, applying Cauchy–Schwarz to $`\|u\|^2=\langle Tu,v\rangle`$ proves (3).

## Passing to sublevel sets

For $`W=\|z\|^2+\phi`$ with smooth nonnegative circular plurisubharmonic $`\phi`$, apply (3) to $`u=\overline P`$. After dividing by $`d`$ this yields

```math
 \int K_d e^{-\phi}\,d\gamma
 \le \int K_{d-1} e^{-\phi}\,d\gamma .
```

The assertion extends to continuous nonnegative circular plurisubharmonic $`\phi`$ by convolution with smooth compactly supported radial approximate identities and dominated convergence. Use $`\phi=N\max(h-s,0)`$ and let $`N`$ increase to infinity. This gives the inequality on $`h\le s`$. Increasing $`s`$ to $`r`$ proves (1). The global means agree by Gaussian integration by parts and Euler's identity $`\sum_j z_j\partial_jP=dP`$. Repeating (1) on each derivative terminates with constants of the same total mean, proving (2).

For example, if $`P`$ and $`Q`$ are holomorphic polynomials and $`a\ge0`$, then

```math
 \mathbb E_\gamma |P|^2\,{\bf1}_{\{|Q|^2\ge a\}}
 \ge \mathbb E_\gamma|P|^2\,\Pr_\gamma(|Q|^2\ge a)
```

provided $`Q`$ is homogeneous. This permits clipping one cubic factor against an arbitrary squared polynomial. Extending this last comparison to a product of several clipped factors would require additional work. Neither (1) nor (2) resolves the block comparison.
