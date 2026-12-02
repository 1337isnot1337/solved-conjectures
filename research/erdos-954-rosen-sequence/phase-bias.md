# How a periodic bias in Rosen's terms reaches the pair count

Write $D(n)=R(n)-n$ in the [zero-pair convention of Erdős #954](PROOF.md). At a scale $X$, look at the phases $a/P$ modulo one for a period $P$. The period can be a real number. A bias among terms in a fixed portion of the prefix forces a surplus by twice the end of that portion. The statement below locates where the bias first appears in the pair sums.

## Propagation to doubled time

Take any sequence of scales $X\to\infty$ and periods $P\to\infty$ with $P=o(X)$. Fix a nonzero integer $k$ and write $e(t)=\exp(2\pi i t)$. Introduce two complex measures on the nonnegative time axis,

```math
 \lambda_X=X^{-1/2}\sum_{a>0}e(ka/P)\delta_{a/X},
 \qquad
 \rho_X=X^{-1}\sum_{n\ge1}r(n)e(kn/P)\delta_{n/X},
```

where the first sum runs over selected terms and $r(n)=R(n)-R(n-1)$. By the counting bound in [Theorem A](PROOF.md), $\lambda_X$ has uniformly bounded variation on compact intervals. Pass to a subsequence on which it converges vaguely to $\lambda$. Then

```math
 \rho_X\longrightarrow\tfrac12\lambda*\lambda.
```

Indeed the phase weights multiply under addition. The zero-pairs and the correction for diagonal pairs have total variation $O_T(X^{-1/2})$ through any fixed rescaled time $T$. The remaining ordered convolution converges against compactly supported continuous tests by uniform approximation by finite sums of product tests on a compact square. Nonnegative time ensures that terms outside that square cannot affect the test.

Suppose $\lambda$ is nonzero and its support begins at $b$. Then the support of the limit of $\rho_X$ begins at exactly $2b$. This is the one-dimensional Titchmarsh support theorem applied to the convolution square. One may cut off $\lambda$ past any time exceeding $2b+1$ before applying the compact-support theorem. The cut has no effect up to that time. [L. Hörmander, *Supports and singular supports of convolutions*, Theorem 4.2](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/5966-11511_2006_Article_BF02391861.pdf)

For every fixed relative neighborhood $I$ of $2b$ in the nonnegative axis, along the same subsequence one has

```math
 \liminf_{X\to\infty}\frac{1}{XP}\sum_{n/X\in I}D(n)>0.
```

To see this, choose a smooth compactly supported test $f$ inside $I$ on which the limiting pair measure is nonzero. The contribution of the constant sequence $1$ to $\rho_X(f)$ is $O_f(P/X)$ by summing the geometric progression by parts, for fixed $k$. Write $r(n)-1=D(n)-D(n-1)$ and sum by parts again. The difference of consecutive values of $f(n/X)e(kn/P)$ is $O_{f,k}(X^{-1}+P^{-1})$. Because $f$ has support strictly inside $I$ relative to the half-line and $D(0)=0$, only $n/X\in I$ contribute for large $X$. Nonnegativity of $D$ gives the lower bound on its sum.

In particular, fix $c>0$. If the surplus has mean $o(P)$ up to $2cX$, then for every continuous test compactly supported in $[0,c)$ the weighted sum of any fixed nonzero phase harmonic, divided by $\sqrt X$, tends to zero. Otherwise a subsequence would have a nonzero limit starting strictly before $c$. Under the full conjecture this vanishing is necessary whenever $X^{1/4+\eta}\le P=o(X)$ for a fixed $\eta>0$. Thus a persistent bias measurable strictly before $cX$ would already supply contradictory surplus before $2cX$.

## An explicit test on the real radius

Set $s=1/X$, $r=e^{-s}$, $z=r e(1/P)$ and $F(z)=1+\sum_{a>0}z^a$. Positivity and the [representation identity](PROOF.md) imply

```math
 |F(z)|^2\le \frac{2}{|1-z|}+F(r^2)
                    +2|1-z|\sum_{n\ge0} D(n)r^n.
```

For $P\to\infty$ with $P=o(X)$ one has $|1-z|\asymp1/P$ and $F(r^2)=O(\sqrt X)$. Hence $|F(z)|\ge\gamma\sqrt X$ along such a sequence, for fixed $\gamma>0$, forces $(1-r)\sum_n D(n)r^n\gg_\gamma P$. This global test gives an explicit inequality. The support argument above also bounds the time at which the discrepancy must occur.

## Finite diagnostics and the unresolved step

The [period probe](src/phase_probe.py) computes the normalized magnitude of the exponentially weighted phase sum for positive terms below $16X$. A finite Fourier scan supplied the candidate periods in the table. The amplitudes are rounded diagnostics for the truncated sums. [Released term list](https://github.com/cubres/erdos-954-computations/releases/tag/v1.2.0)

| $X$ | Period | Normalized magnitude |
| ---: | ---: | ---: |
| $10^6$ | 257.422 | 0.646 |
| $10^7$ | 2,792.454 | 0.571 |
| $10^8$ | 21,272.249 | 0.602 |
| $10^9$ | 207,451.012 | 0.476 |
| $10^{10}$ | 1,974,322.822 | 0.501 |
| $10^{11}$ | 17,146,697.396 | 0.354 |
| $10^{12}$ | 449,342,636.277 | 0.235 |

The propagation theorem starts with a specified bias along an unbounded sequence of scales. Deriving that bias from the greedy selection rule remains open. The finite scan and the [short-pair counts](short-pairs.md) provide two diagnostics for that missing step.
