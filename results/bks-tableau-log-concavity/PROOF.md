# Log-concavity of the major index for almost all shapes

**Proposed solution of [Billey–Konvalinka–Swanson, Conjecture 8.4](https://arxiv.org/pdf/1905.00975#page=25).** For a partition $`\lambda`$ of $`n`$, let $`a_j(\lambda)`$ count standard Young tableaux of shape $`\lambda`$ and major index $`j`$. The major index sums the integers $`i`$ for which $`i+1`$ is in a lower row than $`i`$. Choose $`\lambda`$ uniformly among the partitions of $`n`$, as in the authors’ Figure 8.

**Theorem.** There are constants $`C\gt c\gt0`$ such that for all sufficiently large $`n`$,

```math
 e^{-C\sqrt n}
 \le \Pr\big(\text{some }j\text{ has }a_j^2\lt a_{j-1}a_{j+1}\big)
 \le e^{-c\sqrt n}.
```

Outside a set of probability at most $`e^{-c\sqrt n}`$, the coefficients are positive throughout the interval from the first to last nonzero coefficient and all interior comparisons are **strict**. In particular the probability of log-concavity tends to one. This is a simultaneous assertion about all degrees of the same polynomial.

## A deterministic test

Write $`M=\lfloor\sqrt n\rfloor`$, $`H`$ for the maximum hook length and $`m_h`$ for the multiplicity of hook length $`h`$.

**Shape test.** Fix $`a\gt0`$. There are $`\eta\gt0`$ and $`n_0`$, depending only on $`a`$, such that strictness and positivity as above hold whenever

```math
 n\ge n_0,\qquad H\le\eta n,\qquad
 m_h\ge aM\quad(1\le h\le M).
```

To see how this implies the theorem, choose $`a`$ from the [short-hook lemma](SHAPES.md), then take $`\eta`$ from the shape test. The lemma gives the upper bound. For the lower bound take $`\lambda=(n-2,2)`$, $`n\ge6`$. It has two hooks of length one and two of length two. By the formula below the first three coefficients after removing the initial power are $`1,1,2`$. This single failure has probability $`1/p(n)\ge e^{-C\sqrt n}`$ by the partition asymptotic used in the lemma.

## Reduction to one moving coefficient

Suppose the shape test fails for some fixed $`a`$. Taking successively $`\eta=1/\ell`$ and $`n_0=\ell`$ produces a sequence with $`n\to\infty`$, $`H=o(n)`$, the stated multiplicity bounds, and a failure in each row. All estimates below are along this sequence or a subsequence. There is also an absolute upper bound $`m_h\le\sqrt{2n}`$. Equal hooks form an antichain of cells because hook lengths strictly decrease along rows and columns. Hence $`m_h`$ such cells force at least $`1+2+\cdots+m_h`$ cells in the diagram.

By [Stanley’s hook formula, as given in (1) of the source](https://arxiv.org/pdf/1905.00975#page=3), write $`b=\sum_i(i-1)\lambda_i`$ and

```math
 F(q)=q^{-b}\sum_j a_j q^j=\sum_{j=0}^D f_jq^j
     =\frac{\prod_{j=1}^n(1-q^j)}
            {\prod_{h\ge1}(1-q^h)^{m_h}}.
```

This is a polynomial with nonnegative coefficients and constant coefficient one. Since $`\sum m_h=n`$, inversion of $`q`$ gives symmetry, with $`D=\sum_{j=1}^n j-\sum_h hm_h\le n^2`$. A failure of positivity at an interior index would itself violate strict log-concavity there. By symmetry choose a failing index $`1\le k\le D/2`$, so $`f_k^2\le f_{k-1}f_{k+1}`$.

For each fixed $`j\ge1`$,

```math
 f_j=\frac{m_1^j}{j!}+O_j(M^{j-1}).
```

Indeed the factor $`(1-q)^{1-m_1}`$ gives that leading term. A contribution involving some $`q^h`$ with $`h\ge2`$ uses at most $`j-1`$ parts, and the factors for each fixed length have coefficients in part count $`d`$ bounded by $`O_j(M^d)`$. Since $`m_1\ge aM`$, for each fixed $`k`$ the ratio $`f_k^2/(f_{k-1}f_{k+1})`$ tends to $`(k+1)/k`$. We can therefore assume $`k\to\infty`$.

## Tilt and second difference

Choose $`t\ge0`$ so that with $`r=e^{-t}`$ the probabilities

```math
 p_j=f_jr^j/F(r)
```

have mean $`k`$. The mean starts at $`D/2`$ at $`t=0`$, has derivative minus the variance $`V`$, and tends to zero. Let $`\sigma=\sqrt V`$. Write $`\mathrm i=\sqrt{-1}`$, and set

```math
 \phi(\theta)=e^{-\mathrm i k\theta}F(re^{\mathrm i\theta})/F(r),
 \qquad W(\theta)=2-2\cos\theta.
```

We will show

```math
 2p_k-p_{k-1}-p_{k+1}
 =\frac1{2\pi}\int_{-\pi}^{\pi}W(\theta)\phi(\theta)\,d\theta
 \sim \frac{1}{\sqrt{2\pi}\,\sigma^3}.
 \tag{1}
```

The equality is Fourier inversion. Positivity suffices, because it gives $`p_k\gt\sqrt{p_{k-1}p_{k+1}}`$ and the weights cancel. This contradicts failure at $`k`$.

Here is the integral argument used in each range. We find scales $`K\to\infty`$ and $`0\lt u\le1`$ such that $`V\asymp K/u^2`$ and, near zero,

```math
 \log\phi(\theta)=-V\theta^2/2+O(K|\theta|^3/u^3)
 \qquad (|\theta|\le \delta u)
 \tag{2}
```

using the branch vanishing at zero. Constants are independent of the sequence index after fixing the range. For sufficiently small fixed $`\delta\gt0`$ this implies $`|\phi(\theta)|\le e^{-V\theta^2/4}`$ there, and $`\phi(x/\sigma)\to e^{-x^2/2}`$ for each fixed real $`x`$. Substitution $`x=\sigma\theta`$ and dominated convergence show that the integral on this interval, including the factor $`1/(2\pi)`$ and multiplied by $`\sigma^3`$, tends to

```math
 \frac1{2\pi}\int_{\mathbb R}x^2e^{-x^2/2}\,dx
 =\frac1{\sqrt{2\pi}}.
```

Indeed $`\delta u\sigma\to\infty`$ and $`0\le\sigma^2 W(x/\sigma)\le x^2`$, with limit $`x^2`$. Thus we need the rest of the integral to be $`o(\sigma^{-3})`$.

Pass to a subsequence on which one of the following alternatives holds.

1. [Central case](CENTER.md), with $`nt`$ bounded. The numerator in the hook formula supplies the variance. Near the real axis we estimate normalized geometric sums. On the outer arcs we move the contour to gain a uniform estimate from the short hooks, even when $`r=1`$.
2. [Tail case](TAILS.md), with $`nt\to\infty`$. The short hooks supply the variance and control all larger frequencies on the original circle. This includes arbitrarily slow growth of $`k`$.

The linked estimates prove (2) and the required bound on the remaining integral in each case. Consequently (1) gives the contradiction, proving the shape test and the theorem.

[Source and audit](AUDIT.md) · [Tracking issue #1700](https://github.com/1337isnot1337/solved-conjectures/issues/1700)
