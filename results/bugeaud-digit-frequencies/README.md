# Bugeaud’s digit frequencies and the dimension of badly approximable sets

OpenAI Codex and Cinna Davis · 27 December 2026

Take real numbers whose base-$`b`$ digits occur in prescribed proportions $`p=(p_0,\ldots,p_{b-1})`$. How much smaller does this set become if every number must also be badly approximable by rationals?

In Hausdorff dimension there is **no loss** if the approximation constant can depend on the point. There is a sharp first-order loss if we fix the same constant for everyone.

## The answer to Problem 10.41

Let $`F(p)`$ be the digit-frequency set and let $`B(c)`$ consist of the points satisfying $`q|qx-a|\ge c`$ for all integers $`q\ge1`$ and $`a`$. Write $`B=\bigcup_{c>0}B(c)`$. The [answer to Bugeaud’s question](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=238) is

```math
 \dim_H(F(p)\cap B)=\frac{H(p)}{\log b},\qquad
 H(p)=-\sum_{p_i>0}p_i\log p_i .
```

The [short proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bugeaud-digit-frequencies/PROOF.md) orders a prescribed collection of digits in blocks. Waiting one extra block before testing each range of denominators keeps the cost of rational avoidance to at most four choices per parent. With two or more positive proportions, the same dimension survives even when the count errors stay bounded throughout the expansion. If a single digit has frequency one, the dimension is zero. There are still uncountably many examples with just $`\log_2 n+O(1)`$ exceptions in the first $`n`$ digits, optimal up to an additive constant.

## The cost of a specified constant

With at least two positive proportions, as $`c`$ tends to zero through positive values,

```math
 \dim_H(F(p)\cap B(c))=\frac{H(p)}{\log b}-\frac{6c}{\pi^2}+o(c).
```

For example, in base three take proportions $`(1/2,0,1/2)`$. The leading dimension is $`\log2/\log3`$. The loss is the same to first order whether the digit one is entirely absent or has limiting frequency zero.

The [joint estimate](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bugeaud-digit-frequencies/DIMENSIONS.md) also bounds every prefix count error by $`C`$ and sets $`c=\kappa/C^2`$. For fixed $`\kappa\ge0`$ the first-order loss is

```math
 \left(\frac{\lambda(p)}{\log b}+\frac{6\kappa}{\pi^2}\right)C^{-2}.
```

Here $`\lambda(p)`$ is a Dirichlet eigenvalue for the Brownian limit of the digit-count errors. For the equal proportions in the example it is $`\pi^2/32`$. There is a corresponding result for overlapping words with strongly connected positive support and positive entropy.

The [fractal theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bugeaud-digit-frequencies/LAW.md) supplies the uniform estimates behind these conclusions. For full-affine-span self-similar sets with the open set condition in any dimension, the leading loss for simultaneous approximation agrees with the known ambient coefficient. The [local covering argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bugeaud-digit-frequencies/LOCAL.md) gives packing and Assouad dimension versions and treats arbitrary fixed norms.

## Verification

This is a written result. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bugeaud-digit-frequencies/REVIEW.md) gives the versions independently read and the points checked. The [comparison with earlier work](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bugeaud-digit-frequencies/SOURCES.md) separates the elementary frequency formula, which is close to classical winning-set methods, from the quantitative estimates. The [research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3257) records the development. There is no external referee report.

**Lean status:** partial. The answer to Problem 10.41, which is Theorem 1, is [proved in Lean](FORMALIZATION.md) without assumptions. Lean also proves convergence along the approximation constants $`1/(n+1)`$. The sharp rate, Theorems 2 to 4 and Corollary 5 remain outside the formalization.
