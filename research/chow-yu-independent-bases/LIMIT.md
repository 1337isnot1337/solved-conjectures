# A central limit theorem and almost sure orbit bounds

OpenAI Codex and Cinna Davis · [Research issue 3551](https://github.com/1337isnot1337/solved-conjectures/issues/3551)

Let $`p,q\ge2`$ be multiplicatively independent integers. Let $`x`$ have law $`\mu`$ as in the [Fourier estimates](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/chow-yu-independent-bases/FOURIER.md) in dimension one. Thus the base-$`q`$ digits are independent with any common law supported on at least two digits. All unqualified integrals on the circle use normalized Lebesgue measure. Write $`e(t)=\exp(2\pi i t)`$.

**Theorem.** Let $`f`$ be real and Lipschitz on the circle, replace it by $`f-\int f`$, and put

```math
S_N(x)=\sum_{k=0}^{N-1}f(p^k x),\qquad
\sigma^2=\int f^2+2\sum_{h=1}^\infty\int f(z)f(p^h z)\,dz .
```

If $`\sigma^2>0`$, then with $`\Phi`$ the standard normal distribution function we have, for some $`c>0`$,

```math
\sup_{u\in\mathbb R}\left|
\mu\{x:S_N(x)\le u\sigma\sqrt N\}-\Phi(u)
\right|
\ll N^{-c/\log\log N}.
\tag{1}
```

If $`\sigma^2=0`$ then $`S_N/\sqrt N\to0`$ in $`L^2(\mu)`$. In either case, for almost every $`x`$ under $`\mu`$,

```math
|S_N(x)|\ll_x \sqrt N\,(\log(N+2))^2.
\tag{2}
```

Equation (2) holds also for centered continuous functions with Fourier coefficients $`O((1+|j|)^{-\alpha})`$ for some $`\alpha>1`$. This answers [Chow and Yu, §1.4.4](https://arxiv.org/pdf/2610.28839v2#page=6) with their centering and variance, and extends their [Theorem 1.8](https://arxiv.org/pdf/2610.28839v2#page=5) and [Theorem 6.1](https://arxiv.org/pdf/2610.28839v2#page=29). Constants may depend on the bases, the digit law and the test function.

## 1. Transferring moments

In both regularity classes we can truncate the Fourier series at $`X^B`$ for a fixed $`B\ge1`$ with uniform error $`O(X^{-6})`$ and have a bounded sum of absolute coefficients. This is immediate from the coefficient bound in the second class by choosing $`B`$ large enough. For a Lipschitz function, the almost everywhere derivative is bounded and the function is absolutely continuous. Parseval and Cauchy–Schwarz give

```math
\sum_{|j|>T}|\widehat f(j)|
\le\left(\sum_j j^2|\widehat f(j)|^2\right)^{1/2}
\left(\sum_{|j|>T}j^{-2}\right)^{1/2}\ll T^{-1/2}.
```

The absolutely convergent Fourier series represents the continuous function. Write $`f_k=f(p^k x)`$ and $`r(h)=\int f(z)f(p^h z)\,dz`$. For Lipschitz $`f`$ the transfer average $`p^{-h}\sum_{j=0}^{p^h-1}f((z+j)/p^h)`$ is $`O(p^{-h})`$ uniformly by the Riemann sum estimate and centering. Thus $`r(h)=O(p^{-h})`$. In the other class one obtains $`r(h)=O(p^{-\alpha h})`$ for $`h\ge1`$ by summing the coefficients at frequencies $`-p^h j,j`$ with $`j\ne0`$. In particular under Lebesgue measure

```math
\int S_m^2=m\sigma^2+O(1),
\tag{3}
```

by invariance and $`\sum h |r(h)|\lt\infty`$. This also proves that the displayed variance is nonnegative.

Let $`\mathcal F_\ell`$ denote the first $`\ell`$ digits and fix $`c_0=(\log p)/4`$. For $`1\le k\le 2X`$ satisfying

```math
k\log p-\ell\log q\ge c_0 X^{1/4}
\tag{4}
```

and any fixed integer $`0\le h\le X`$, [Fourier estimates (3)–(4)](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/chow-yu-independent-bases/FOURIER.md) give, with some $`\gamma>0`$ and $`E_X=X^{-\gamma/\log\log X}`$,

```math
\sum_{k}\left|\mathbb E(f_k\mid\mathcal F_\ell)\right|
\ll E_X,\qquad
\sum_{k}\left|\mathbb E(f_k f_{k+h}\mid\mathcal F_\ell)-r(h)\right|
\ll E_X .
\tag{5}
```

Here the sums range over any subset of the indicated indices. The estimates are uniform in the prefix, $`h`$ and $`\ell`$. Indeed truncate as above, incurring total error $`O(X^{-5})`$. In the product, the frequencies $`a+p^h b=0`$ account for the truncated Lebesgue integral. For each remaining pair sum first in $`k`$ and then use the bounded sum of absolute coefficients. The first estimate uses centering in the same way. This argument applies also at $`h=0`$. We decrease $`\gamma`$ if necessary to absorb the truncation error.

If $`I`$ is a nonempty set of indices satisfying (4), of span $`\max I-\min I\le X`$, expansion by differences gives

```math
\mathbb E\left(\left(\sum_{k\in I} f_k\right)^2\ \middle|\ \mathcal F_\ell\right)
=\int\left(\sum_{k\in I} f(p^k z)\right)^2 dz
+O\big((1+\max I-\min I)E_X\big).
\tag{6}
```

The integral is $`O(|I|)`$ by absolute summability of the correlations. When $`I`$ consists of $`m`$ consecutive indices, it is $`m\sigma^2+O(1)`$ by (3).

## 2. Almost sure estimates

At zero depth, take the consecutive times in any subinterval of $`[X,2X)`$ with $`X`$ a large power of two. For length $`m`$, (6) gives an $`L^2(\mu)`$ bound of $`O(m)`$ for the second moment of the sum. At each dyadic length, partition the shell into aligned intervals of that length. The sum of the expected squared interval sums over all lengths is $`O(X\log X)`$. Every prefix splits into at most $`1+\log_2 X`$ such intervals. By Cauchy–Schwarz the second moment of the maximum absolute prefix sum is $`O(X(\log X)^2)`$. The probability it exceeds $`\sqrt X(\log X)^2`$ is $`O((\log X)^{-2})`$, summable over the powers of two. Borel–Cantelli and summation over preceding shells prove (2). For a complex-valued function apply this argument to the real and imaginary parts.

If $`\sigma^2=0`$, omit the first $`\lceil N^{1/4}\rceil`$ times from $`S_N`$, at a uniform cost $`O(N^{1/4})`$. For the rest use (6) at $`X=N`$ and $`\ell=0`$ together with (3). Their second moment is $`O(1+NE_N)=o(N)`$, proving the degenerate case.

## 3. Blocks with short gaps

Assume henceforth that $`f`$ is Lipschitz and $`\sigma>0`$. Put

```math
X=N,\qquad E=E_N,\qquad
m=\lfloor\sqrt{NE}\rfloor,\quad g=\lceil N^{1/4}\rceil,\quad
J=\lfloor N/(m+g)\rfloor .
```

In the times $`0,\ldots,N-1`$ take $`J`$ repetitions of a gap of length $`g`$ followed by a block of length $`m`$. Ignore the final incomplete repetition. Denote the blocks by $`I_1,\dots,I_J`$. Their length is large enough that the **sum** of the normalized conditional means is small. It is also $`o(\sqrt N)`$, so each normalized block is uniformly small. These two requirements explain the choice of $`m`$.

There are at most $`Jg+m+g=O(N^{4/5})`$ discarded times for large $`N`$ because $`E^{-1}=N^{o(1)}`$. The initial gap costs $`O(g)`$ in the sum. Apply (6) with $`\ell=0`$ to the remaining discarded times, all at least $`g`$. Their second moment is $`O(N^{4/5}+NE)`$. Therefore

```math
\mathbb E\left|\frac{S_N-\sum_j\sum_{k\in I_j} f_k}{\sigma\sqrt N}\right|
\ll \sqrt E .
\tag{7}
```

For the last time $`b_j`$ in block $`j`$ set

```math
\ell_j=\left\lceil \frac{b_j\log p+10\log N}{\log q}\right\rceil,\qquad
\mathcal G_j=\mathcal F_{\ell_j},\qquad
Y_j=\frac{1}{\sigma\sqrt N}\sum_{k\in I_j} f(p^k x_{\ell_j}),
```

where $`x_\ell`$ is the partial digit sum. Set $`\ell_0=0`$ and take $`\mathcal G_0`$ trivial. The fields are increasing. Prefix truncation changes each test in this block by $`O(N^{-10})`$ by the Lipschitz property. For $`k\in I_j`$ condition (4) holds with $`\ell=\ell_{j-1}`$, since the intervening gap gives at least $`g\log p-10\log N-\log q`$. Applying (5), (6) and (3) before the negligible truncation gives

```math
\left|\mathbb E(Y_j\mid\mathcal G_{j-1})\right|\ll E/\sqrt N,\qquad
\left|\mathbb E(Y_j^2\mid\mathcal G_{j-1})-m/N\right|
\ll (1+m E)/N .
\tag{8}
```

The total first moment error in (8) is $`O(\sqrt E)`$ since $`J\le N/m`$. The total second moment error is $`O(1/m+E)`$. As $`|Y_j|\ll m/\sqrt N\ll\sqrt E`$ and $`\sum_j\mathbb E Y_j^2=O(1)`$, we also have $`\sum_j\mathbb E|Y_j|^3\ll\sqrt E`$.

## 4. Normal comparison

Let $`G_j`$ be independent centered normal variables with variance $`m/N`$, independent of the entire digit sequence. For every bounded $`C^3`$ function $`F`$ with bounded derivatives we have

```math
\left|\mathbb E F\left(\sum_jY_j\right)-\mathbb E F\left(\sum_jG_j\right)\right|
\ll\sqrt E\sum_{r=1}^3\|F^{(r)}\|_\infty.
\tag{9}
```

Indeed replace the blocks from last to first. In the comparison at $`j`$ expand at $`\sum_{i\lt j}Y_i+\sum_{i>j}G_i`$. This is measurable given the preceding field and the later independent Gaussians. The linear and quadratic terms are bounded after conditioning by (8), since the later Gaussians are independent of the digits. The cubic remainders are bounded by the third derivative and the absolute third moments. Those for the Gaussians sum to $`O(J(m/N)^{3/2})=O(\sqrt{m/N})`$. Summing proves (9).

The Gaussian sum has variance $`Jm/N=1-O(N^{-1/5})`$. Coupling it to a standard Gaussian by rescaling, and using (7) and the prefix truncation on the other side, give (9) also for $`S_N/(\sigma\sqrt N)`$ against a standard normal. To compare distribution functions at $`u`$, sandwich the indicator of $`(-\infty,u]`$ by two smooth cutoffs differing only in $`[u-\delta,u+\delta]`$, with derivatives of order $`r`$ bounded by $`O_r(\delta^{-r})`$. The normal mass of this interval is $`O(\delta)`$. Taking $`\delta=E^{1/8}`$ gives error $`O(\delta+\sqrt E\,\delta^{-3})=O(E^{1/8})`$ uniformly in $`u`$, proving (1).
