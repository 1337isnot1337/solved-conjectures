# What the exterior test covers

In the notation of the [three-step walk estimate](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/green-12-abelian-mobius-ladder/EXTERIOR.md), consider any sequence of finite abelian groups of orders $`N\to\infty`$. Fix

```math
 \frac13<\beta<\frac25 .
```

Include each element independently with probability $`q=N^{-\beta}`$. With probability tending to one the exterior test proves Green's bound, while the previous [spectral tests](https://github.com/1337isnot1337/solved-conjectures/blob/8effb73c18aeef122c8f6f7c22dc1aed16ffa7bd/results/green-12-abelian-mobius-ladder/SPECTRAL.md), [variance test](https://github.com/1337isnot1337/solved-conjectures/blob/8effb73c18aeef122c8f6f7c22dc1aed16ffa7bd/results/green-12-abelian-mobius-ladder/VARIANCE.md) and even the [optimized rooted operator test](https://github.com/1337isnot1337/solved-conjectures/blob/8effb73c18aeef122c8f6f7c22dc1aed16ffa7bd/results/green-12-abelian-mobius-ladder/MOMENT.md) all fall short. We use the random model to separate the deterministic criteria.

## Two matrix estimates

Write $`m_0=Nq`$, $`d_0=Nq^2`$, $`m=|A|`$, $`p=m/N`$ and $`d=Np^2`$. For any fixed sufficiently small $`\epsilon>0`$, with probability tending to one,

```math
 p\sim q,\qquad \kappa=O(N^{2\epsilon}/d),\qquad
 a=O(N^\epsilon/\sqrt d).
```

All constants may depend on $`\epsilon,\beta`$. To see the first two assertions, let $`X_w=1_A(w)-q`$. For any character $`\chi`$ and fixed integer $`k\ge1`$,

```math
 \mathbb E\left|\sum_w X_w\chi(w)\right|^{2k}=O_k(m_0^k).
```

Indeed only index lists with no singleton contribute. A list with $`j\le k`$ distinct labels has at most $`N^j`$ choices per equality pattern, and independence bounds the absolute expectation by $`q^j`$. By Markov's inequality and a union bound, taking $`2k\epsilon>2`$, all sums have magnitude at most $`N^\epsilon\sqrt{m_0}`$ with probability tending to one. Use the trivial character for the size, and let $`\sigma`$ be the largest absolute nonconstant normalized Fourier coefficient of $`f=1_A/p`$. Then $`\sigma=O(N^\epsilon/\sqrt m)`$. On $`G`$ the convolution kernel $`g(u-v)`$ has norm $`\sigma^2`$, by Fourier diagonalization. Restricting to $`A`$ with uniform measure gives $`\kappa\le\sigma^2/p`$.

For the local estimate, fix $`s\in G`$. Form a matrix $`Y_s`$ indexed by $`G\times G`$, zero unless $`u,v,w=u+v-s`$ are pairwise distinct, with entries

```math
 1_A(u)1_A(v)X_w
```

on the remaining positions. We show

```math
 \mathbb E\|Y_s\|_{\rm op}^{2k}=O_k(m_0 d_0^k).
```

These matrices use ordinary matrix multiplication. Color $`G`$ independently and uniformly with three colors, independently of $`A`$. Keep only the entries with the three labels $`u,v,w`$ of colors one, two and three respectively, obtaining $`Z`$. The color expectation of $`Z`$ is $`Y_s/27`$, so convexity reduces the estimate to the same bound for $`Z`$.

Condition on the coloring and the choices of $`A`$ in the first two classes. Except with exponentially small probability in $`m_0`$, both available supports have size at most $`2m_0`$. Indeed, if $`B`$ counts the chosen elements of one fixed class, then $`\Pr(B>2m_0)\le2^{-2m_0}\mathbb E 2^B\le2^{-2m_0}(1+q)^N\le(e/4)^{m_0}`$. On the exception the deterministic bound $`\|Z\|_{\rm op}\le N`$ suffices.

Expand $`\mathop{\mathrm{tr}}((ZZ^*)^k)`$ over alternating closed walks of length $`2k`$ on the two supports. The labels $`w`$ of color three still have independent centered variables. For a nonzero expected product each label occurs at least twice. Fix the equality pattern of edge labels, with $`j\le k`$ classes. There are at most $`2m_0`$ choices of starting vertex and at most $`2m_0`$ choices of next vertex on the first occurrence of a label. At every later occurrence the next vertex is determined since $`u+v=s+w`$. The product has absolute expectation at most $`q^j`$. Thus the expected trace is at most

```math
 O_k\left(m_0\sum_{j=1}^k(m_0 q)^j\right)=O_k(m_0 d_0^k).
```

This proves the norm bound. Markov's inequality with $`2k\epsilon>3`$ now bounds all $`\|Y_s\|_{\rm op}`$ by $`N^\epsilon\sqrt{d_0}`$ with probability tending to one. When $`s\notin A`$, restricting the matrix to $`A\times A`$ loses only the diagonal from the centered array $`(X_{u+v-s})`$, because $`u=w`$ or $`v=w`$ would require $`s\in A`$. Restore the diagonal at cost at most one and change the centering from $`q`$ to $`p`$ at cost at most $`m|p-q|`$. The latter is $`O(N^\epsilon\sqrt{d_0})`$ by the size estimate. Dividing by $`mp=d`$ gives the asserted bound on $`a`$.

## Verifying the separation

The estimates just proved give

```math
 \kappa a^4 d^{5/2}=O(N^{6\epsilon}/\sqrt d),\qquad
 \frac{\kappa}{\sqrt p}=O(N^{2\epsilon-1+5\beta/2}).
```

Take $`6\epsilon<(1-2\beta)/2`$ and $`2\epsilon<1-5\beta/2`$. Both bounds tend to zero. Since $`Np^3\to0`$, the exterior criterion applies.

For the spectral test, Parseval gives $`\sigma^2\ge(1/p-1)/(N-1)`$, so $`\sigma/p\to\infty`$. This also makes the term $`C^3\sigma^4 M`$ of the flexible test diverge, with $`C=1/p`$ and $`M\ge C-1`$ as defined there. For the variance test the zero shift gives $`\mathbb E_G r^3\ge1/(Np^3)\to\infty`$, whereas $`x\le\kappa\to0`$ and the nonconstant sixth Fourier moment is at most $`x`$.

Finally let $`B:L^{12/7}(A)\to L^3(G)`$ have kernel $`f(h+u)`$ with both laws uniform. The rooted operator bound divided by the target is $`p^2\|B\|_{12/7\to3}^{12}`$, by converting both counting norms. Subtract the constant kernel to get $`B_0`$. Then $`B_0^*B_0=K`$, so $`\|B_0\|_{2\to2}=\sqrt\kappa`$. Also $`\|B_0\|_{1\to\infty}\le1/p`$. Interpolating two thirds of the way from the latter bound to the former gives

```math
 \|B_0\|_{12/7\to3}\le\|B_0\|_{3/2\to3}
 \le(\kappa/p)^{1/3}.
```

Hence $`p^2\|B\|_{12/7\to3}^{12}\le p^2(1+(\kappa/p)^{1/3})^{12}=o(1)`$ by $`\kappa=o(\sqrt p)`$. This excludes the whole operator test, including its third-moment specialization.
