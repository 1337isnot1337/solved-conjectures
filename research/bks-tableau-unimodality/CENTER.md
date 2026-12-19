# Bounded tilt on the size scale

Here $`m\to\infty`$ and $`0\le nt\le A`$. We verify [the tilted test](PROOF.md) with $`N=m`$ and $`u=1/n`$. Constants in this section may depend on $`A`$.

## Variance and expansion

Write $`v_j(t)`$ for the variance of the distribution on $`0,\ldots,j-1`$ with weights proportional to $`e^{-t\ell}`$ at $`\ell`$. Logarithmic differentiation gives

```math
 v_j(t)=\frac1{4\sinh^2(t/2)}-\frac{j^2}{4\sinh^2(jt/2)},\qquad
 V(t)=\sum_{j=1}^n v_j(t)-\sum_{h\in\lambda}v_h(t)
```

by continuity at zero. As a function of $`j^2`$ the first variance has derivative bounded above and below by positive constants for $`0\le jt\le A+1`$. Indeed the derivative equals minus the derivative of $`x/(4\sinh^2(\sqrt x/2))`$ at $`x=(jt)^2`$, by scaling. The latter function has derivative $`-1/12`$ at zero and strictly negative derivative for $`x\gt0`$ since $`y\cosh y\gt\sinh y`$ for $`y\gt0`$. Pair hooks with the integers dominating them by labeling the cells in row order and matching label $`i`$ with $`n+1-i`$. Hence for $`0\le nt\le A+1`$,

```math
 V(t)\asymp \sum_{j=1}^n j^2-\sum_{h\in\lambda} h^2\asymp mn^2.
```

The last comparison is [estimate (3) for the local limit problem](https://github.com/1337isnot1337/solved-conjectures/blob/4c73dca64b8c596456217a779c5ec05a4c0a077b/research/bks-tableau-local-limit/PROOF.md). Its proof only uses the size of the first row and the same hook matching.

Let $`G_j(\theta)`$ be the characteristic function of the indicated geometric distribution. For $`|\theta|\le1/(2n)`$, $`|G_j(\theta)-1|\le j|\theta|\le1/2`$ and its first three derivatives in modulus are at most $`j,j^2,j^3`$. Thus $`|(\log G_j)'''|\le C j^3`$. In the quotient (1), the factors $`1-q`$ cancel and there are only $`2m`$ geometric sums. Taylor expansion of the centered logarithm proves (3) of the tilted test. In particular at $`|\theta|=\delta/n`$ the normalized modulus is at most $`e^{-c\delta^2m}`$ uniformly for $`0\le nt\le A+1`$.

## A weighted bound at positive height

Let $`s=a/n`$ with $`0\lt a\le A+1`$ **fixed**, and put

```math
 Q_s(\theta)=|F(e^{-s+\mathrm i\theta})|/F(e^{-s}).
```

Passing to a subsequence with $`L/n\to\alpha`$, we have for some $`b\gt0`$ independent of $`0\lt a\le1`$

```math
 \int_{\delta/n\le|\theta|\le\pi}
       (|\theta|+1/n)^2 Q_s(\theta)\,d\theta
 \le n^{-3} e^{-bm}
 \tag{5}
```

eventually, with starting index allowed to depend on $`a`$. The same estimate holds for a varying $`a`$ tending to a positive limit up to $`A+1`$, allowing $`b`$ to depend on $`A`$.

Here are the exact changes to the estimates established for the local limit problem.

* For $`0\lt\alpha\lt1`$ the [Gaussian binomial estimate](https://github.com/1337isnot1337/solved-conjectures/blob/4c73dca64b8c596456217a779c5ec05a4c0a077b/research/bks-tableau-local-limit/ROWS.md) gives a **pointwise** bound $`e^{-c n}`$ on this arc. In its conditioning argument the component lower bound $`e^{-1}`$ can be replaced throughout by $`e^{-A-1}`$, and the additional logarithm from the exchanged factors is $`O(\sqrt m\log(C_A n/a))=o(n)`$. This proves (5).
* For $`\alpha=0`$ use the [hook and content estimate](https://github.com/1337isnot1337/solved-conjectures/blob/4c73dca64b8c596456217a779c5ec05a4c0a077b/research/bks-tableau-local-limit/HOOKS.md), again pointwise $`e^{-cn}`$. In the bounded-frequency part replace the lower bound $`(n\theta/a)^2\ge\delta^2`$ by $`\delta^2/(A+1)^2`$ in the loss for $`j\ge n/2`$. The short-hook approximation there is uniform for bounded $`n\theta`$ because the ratios $`\sin x/x`$ and $`\sinh x/x`$ both tend uniformly to one on the relevant hook arguments. In the diverging-frequency part the numerator sum is $`O_A(n(1+|\log a|))`$ while the denominator sum divided by $`n`$ diverges for each fixed positive $`a`$ or each sequence with a positive limit. This proves (5) in this case too.
* For $`\alpha=1`$ the [thin-diagram estimate](https://github.com/1337isnot1337/solved-conjectures/blob/4c73dca64b8c596456217a779c5ec05a4c0a077b/research/bks-tableau-local-limit/ROWS.md) on $`\delta/n\le|\theta|\le\xi/m`$ gives
```math
 Q_s(\theta)\le\min(\rho,C/(n|\theta|))^m
```
  for some $`\rho\lt1`$ and fixed small $`\xi\gt0`$. Again use $`e^{-A-1}`$ for the uniform component. After substituting $`x=n|\theta|`$, bound four powers by $`(C/x)^4`$ and the rest by $`\rho^{m-4}`$. Since $`(1+x)^2 x^{-4}`$ is integrable from $`\delta`$ to infinity this gives (5) on the first interval. On $`\xi/m\le|\theta|\le\pi`$ the cited argument gives
```math
 \log Q_s(\theta)\le O_{A,a}(m)-c_\xi m\log(n/m).
```
  The constant is bounded on positive compact ranges of $`a`$. The negative term dominates $`m+\log n`$ by a divergent factor. In particular this takes care of all three powers of $`n`$ in (5), even for arbitrarily slow growth of $`m`$.

The exponential rates in these arguments can all be reduced by a fixed factor to absorb constant or polynomial prefactors in their respective ranges.

## Moving the contour if needed

Take a further subsequence with $`nt\to\tau\in[0,A]`$. If $`\tau\gt0`$ then (5) immediately gives the required $`o(\sigma^{-3})`$ for the part of (2) off the small arc. For $`\tau=0`$ choose a small fixed $`0\lt a\le1`$ and move the outer arcs of the entire periodic integrand up to height $`a/n-t`$, eventually positive. The two sides at $`\pm\pi`$ cancel. For $`0\le y\le a/n-t`$ the integrand at $`\theta+\mathrm i y`$ has modulus

```math
 |W(\theta+\mathrm i y)|\,
 \frac{e^{ky}F(e^{-t-y})}{F(e^{-t})} Q_{t+y}(\theta)
 \le C(|\theta|+1/n)^2 e^{Cma^2}Q_{t+y}(\theta).
```

Indeed the log of the middle factor has value and first derivative zero at zero and second derivative $`V(t+y)\le Cmn^2`$. The weight estimate follows from its double zero. On the connectors at $`\pm\delta/n`$ use the uniform endpoint estimate above, and on the displaced arcs use (5). Choose $`a`$ small enough that $`Ca^2\lt\min(b,c\delta^2)/2`$. The total is $`O(n^{-3}e^{-c'm})=o(\sigma^{-3})`$ as required.
