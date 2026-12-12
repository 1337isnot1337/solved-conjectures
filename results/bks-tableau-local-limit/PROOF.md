# A uniform local limit theorem for the tableau major index

**Proposed solution to [Billey–Konvalinka–Swanson, Conjecture 8.5](https://arxiv.org/pdf/1905.00975#page=25).** Choose a standard Young tableau uniformly among those of a fixed straight shape $`\lambda\vdash n`$. Its major index $`X`$ sums the labels $`j`$ for which $`j+1`$ is in a lower row. Put

```math
 \mu=\mathbb E X,\qquad \sigma^2=\mathop{\mathrm{Var}} X,\qquad
 m=\mathop{\mathrm{aft}}(\lambda)=n-\max(\lambda_1,\lambda'_1).
```

**Theorem.** For an absolute constant $`C`$, all shapes with $`m\ge1`$ and all integers $`k`$,

```math
 \left|\Pr(X=k)-\frac{1}{\sqrt{2\pi}\sigma}
       \exp\left(-\frac{(k-\mu)^2}{2\sigma^2}\right)\right|
 \le \frac{C}{\sigma m}.
 \tag{1}
```

This is the uniform big-O assertion. In the excluded row and column shapes the law is a point mass, $`\sigma=m=0`$, and the formula comparing it with a Gaussian density is undefined. No particular numerical constant is asserted.

## Normalization and cancellation

Use [Stanley’s formula (1) as recorded by Billey, Konvalinka and Swanson](https://arxiv.org/pdf/1905.00975#page=3). Writing $`b=\sum_i(i-1)\lambda_i`$ and $`h`$ for hook lengths with multiplicities, we have

```math
 F_\lambda(q)=\sum_{P\in\mathrm{SYT}(\lambda)}q^{\mathrm{maj}(P)-b}
   =\frac{\prod_{j=1}^n(1-q^j)}{\prod_{h}(1-q^h)}.
```

This polynomial has nonnegative coefficients, constant term one, and by reciprocity symmetric coefficients of degree $`D=\sum_{j=1}^n j-\sum_h h`$. Shifting by $`b`$ has no effect on the centered law. Transposition preserves the hook multiset, so take the first row to have length $`L=n-m\ge\lambda'_1`$. From now on use $`k`$ for the shifted integer and $`\mu_0=D/2`$ for the shifted mean. Symmetry allows $`k\le\mu_0`$. The degree counts pairs of cells in distinct rows and distinct columns, since the sum of $`h-1`$ counts pairs in the same row or the same column. Thus $`D\gt0`$ when $`m\ge1`$, as also follows from the cells $`(1,2),(2,1)`$.

Delete the first row, leaving the diagram $`\nu`$ of size $`m`$. All hooks there stay unchanged. The first-row hooks $`L-j+1+\nu'_j`$ are distinct in $`[1,n]`$. Removing them from $`1,\ldots,n`$ leaves a set $`S`$ of size $`m`$. We have

```math
 F_\lambda(q)=
 \frac{\prod_{s\in S}(1-q^s)}{\prod_{h\in\nu}(1-q^h)}
 =F_\nu(q)\frac{\prod_{s\in S}(1-q^s)}{\prod_{j=1}^m(1-q^j)}.
 \tag{2}
```

Here $`h\in\nu`$ is shorthand for the hook multiset of $`\nu`$. We have $`D\le mn`$. Moreover every $`s\in S`$ exceeds $`n-2m`$, since $`\nu'_j=0`$ for $`j\gt m`$ and the corresponding row hooks cover $`1,\ldots,L-m`$ if $`L\gt m`$.

## Uniformity and the case of bounded $`m`$

Suppose the error in (1) times $`\sigma m`$ were unbounded. Choose a sequence along which it tends to infinity. Necessarily $`n\to\infty`$ since for bounded $`n`$ there are only finitely many shapes and both terms are bounded uniformly in $`k`$.

For each fixed positive $`m`$, the coefficients of $`F_\lambda`$ in its support are $`O_m(n^{m-1})`$. Indeed in the first quotient of (2) expand the numerator into $`2^m`$ terms. For a coefficient through degree $`mn`$ in the reciprocal denominator the first $`m-1`$ multiplicities in a weighted sum have at most $`(mn+1)^{m-1}`$ choices, and the last is then determined. Also $`F_\lambda(1)=\prod_{s\in S}s/\prod_{h\in\nu}h\gg_m n^m`$. Thus every point probability is $`O_m(1/n)`$. Since $`\sigma\le mn`$ and the Gaussian term is $`O(1/\sigma)`$ this rules out bounded $`m`$ on a subsequence. Hence $`m\to\infty`$.

## Variance and complex expansion

For all sufficiently large $`n`$,

```math
 12\sigma^2=\Delta=\sum_{s\in S}s^2-\sum_{h\in\nu}h^2
 =\sum_{j=1}^n j^2-\sum_{h\in\lambda}h^2,\qquad
 mn^2/8\le\Delta\le mn^2.
 \tag{3}
```

The identity follows from the expansion below. The upper bound is immediate. If $`L\le n/4`$ then every hook is at most $`2L`$, so $`\sum_{h\in\lambda}h^2\le2L\sum_{h\in\lambda}h\le2nL^2`$. Here the sum of hook lengths is half the sum of the squares of all row and column lengths. This gives $`\Delta\ge n^3/3-n^3/8`$. If $`L\ge n/4`$,

```math
 \Delta\ge\sum_{j=1}^m\big((L+j)^2-j^2\big)-2nm
 = mL(n+1)-2nm.
```

Indeed the sum of squares for $`\nu`$ is at most $`\sum_{j=1}^m j^2`$. Label its cells consecutively along rows, beginning at the top. The hook at label $`i`$ contains only labels at least $`i`$, so has length at most $`m+1-i`$. And increasing the baseline first-row hooks $`L-j+1`$ by $`\nu'_j`$ increases their squared sum by at most $`2n\sum_j\nu'_j=2nm`$. This proves (3) for $`n\ge16`$.

For the centered characteristic function $`\phi(z)=e^{-\mathrm i\mu_0 z}F_\lambda(e^{\mathrm i z})/F_\lambda(1)`$, with $`\mathrm i^2=-1`$, use the branch

```math
 g(w)=\log\left(\frac{\sin(w/2)}{w/2}\right)
      =-w^2/24+O(|w|^4)
```

vanishing at zero, analytic for $`|w|\le1`$. By (2) the linear phases cancel and

```math
 \log\phi(z)=\sum_{s\in S}g(sz)-\sum_{h\in\nu}g(hz)
 =-\Delta z^2/24+O(mn^4|z|^4)\qquad(|z|\le1/n).
 \tag{4}
```

The second derivative gives (3). The error involves only $`2m`$ factors even for very thin diagrams.

## The small arc and contour reduction

By Fourier inversion we need to compare

```math
 \frac1{2\pi}\int_{-\pi}^\pi e^{-\mathrm i(k-\mu_0)\theta}\phi(\theta)\,d\theta
 \quad\text{and}\quad
 \frac1{2\pi}\int_{\mathbb R}e^{-\mathrm i(k-\mu_0)\theta}e^{-\sigma^2\theta^2/2}\,d\theta.
```

Choose a sufficiently small absolute $`\delta\in(0,1/4)`$. On $`|\theta|\le\delta/n`$, (3) and (4) show that the difference of the two characteristic functions has modulus bounded by

```math
 Cmn^4\theta^4e^{-c mn^2\theta^2}.
```

Indeed the remainder is at most a quarter of $`\sigma^2\theta^2`$ and $`|e^w-1|\le |w|e^{|w|}`$. Integration costs $`O(1/(nm^{3/2}))=O(1/(\sigma m))`$. The Gaussian integral outside this interval has absolute tail $`O(e^{-c_\delta m}/\sigma)`$.

Move both outer arcs $`\delta/n\le|\theta|\le\pi`$ to height $`T/n`$ in the complex $`z`$-plane for a fixed $`0\lt T\le\delta/2`$ to be chosen. The product in the first integral is entire and $`2\pi`$-periodic since the coefficient index $`k`$ is integral. The sides at $`\pm\pi`$ cancel. On the vertical connectors $`z=\pm\delta/n+\mathrm i y`$, $`0\le y\le T/n`$, we have $`\Re z^2\ge3\delta^2/(4n^2)`$, so (3) and (4), shrinking $`\delta`$ at the outset if necessary, give $`|\phi(z)|\le e^{-c_\delta m}`$. The other factor has modulus at most one since $`k\le\mu_0`$. The connectors therefore cost $`O(e^{-c_\delta m}/n)`$.

Write $`r=e^{-T/n}`$, and define

```math
 Q_\lambda(\theta)=\frac{|F_\lambda(re^{\mathrm i\theta})|}{F_\lambda(r)}\le 1.
```

On the translated arcs the integrand has modulus at most

```math
 \phi(\mathrm i T/n)Q_\lambda(\theta)
 \le e^{C_0 mT^2} Q_\lambda(\theta)
 \tag{5}
```

by (4), for an absolute $`C_0`$.

## Completing the estimate

Pass to a subsequence with $`L/n\to\alpha\in[0,1]`$. On each such subsequence there are constants $`c_1,C_1\gt0`$, independent of sufficiently small fixed $`T\gt0`$, such that eventually

```math
 \int_{\delta/n\le|\theta|\le\pi} Q_\lambda(\theta)\,d\theta
 \le C_1 n^{-1} e^{-c_1m}.
 \tag{6}
```

The point from which the estimate holds may depend on $`T`$.

- For $`0\lt\alpha\lt1`$ the [first-row estimate](ROWS.md) compares (2) with a Gaussian binomial.
- For $`\alpha=1`$ the [thin-diagram estimate](ROWS.md) retains the factor $`1/n`$ even when $`m`$ grows arbitrarily slowly.
- For $`\alpha=0`$ the [short-hook estimate](HOOKS.md) rules out concentrations of phases using the contents of the cells.

Choose $`T`$ small enough that $`C_0 T^2\lt c_1/2`$. Then (5) and (6) give $`O(e^{-c_1m/2}/n)`$, which more than suffices. Along the chosen subsequence the scaled error stays bounded. This contradicts its divergence, proving the absolute bound (1).

[Sources, checks and scope](AUDIT.md) · [Tracking issue #1705](https://github.com/1337isnot1337/solved-conjectures/issues/1705)
