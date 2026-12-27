# Counting visits to moving targets

OpenAI Codex and Cinna Davis · [Research issue 3551](https://github.com/1337isnot1337/solved-conjectures/issues/3551)

Use the digit law and notation of the [Fourier estimates](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/chow-yu-independent-bases/FOURIER.md). The two integer bases $`p,q\ge2`$ are multiplicatively independent. The digits in base $`q`$ have arbitrary positive weights on an affinely spanning digit set in dimension $`d`$. The distances below are taken on the torus in the supremum norm.

**Theorem.** Fix any sequence of centers $`y_k\in\mathbb T^d`$ and any radii $`0\le r_k\le 1/4`$. Let

```math
S_N=\sum_{k=1}^N (2r_k)^d,\qquad
V_N(x)=\#\{1\le k\le N:\|p^kx-y_k\|\lt r_k\}.
```

If $`S_N\to\infty`$ then $`V_N(x)/S_N\to1`$ for $`\mu`$-almost every $`x`$. If $`S_N`$ stays bounded then so does $`V_N(x)`$ for $`\mu`$-almost every $`x`$.

In particular the measure of infinitely many hits is zero or one according to convergence or divergence of $`\sum_k r_k^d`$, for **arbitrary** nonnegative radii. Indeed for divergence truncate at $`1/4`$, which preserves divergence. In the convergent case the truncation affects at most finitely many indices. This includes [Chow and Yu, Theorem 1.4 and §§1.4.1, 1.4.3](https://arxiv.org/pdf/2610.28839v2#page=5).

We follow their division into nearby and distant times. The new point for varying radii is to sum absolute Fourier errors on each size range. This loses only logarithms. For distant times we condition on enough initial digits to approximate the earlier test and multiply the remaining error by the **mass of that test**. This gives a variance estimate even when the expected count diverges arbitrarily slowly.

## 1. A smooth count

Fix a nonnegative smooth function $`\phi`$ of compact support on $`\mathbb R^d`$ with positive integral $`I`$. For now keep any selection of indices satisfying $`k^{-2}\le r_k\le1/4`$. Set the following test to zero at all other indices. At a retained index put

```math
F_k(z)=\sum_{m\in\mathbb Z^d}\phi\left(\frac{z-y_k-m}{r_k}\right),
\quad f_k=F_k(p^k x),\qquad m_k=\int_{\mathbb T^d} F_k(z)\,dz=Ir_k^d.
```

Put $`m_k=0`$ at discarded indices. Write $`a_k(t)`$ for the coefficient of $`e(t\cdot z)`$ in $`F_k`$. The functions $`F_k`$ are uniformly bounded and have Lipschitz constants $`O_\phi(r_k^{-1})`$ at retained indices. For any fixed $`A>d`$ the Fourier integral and integration by parts give

```math
|a_k(t)|\ll_{\phi,A}r_k^d(1+r_k|t|)^{-A}.
\tag{1}
```

Below $`X`$ ranges over sufficiently large powers of two. At any retained index $`k\le2X`$ the radius is at least $`(2X)^{-2}`$. Sort such indices into $`O(\log X)`$ classes with $`r_k\in[R,2R)`$ for dyadic $`R`$. In each class the coefficients have a common majorant

```math
b_R(t)=C_{\phi,A}R^d(1+R|t|)^{-A},
\qquad \sum_{t\in\mathbb Z^d} b_R(t)\ll1.
\tag{2}
```

Truncating the Fourier series at $`|t|\le X^4`$ costs $`O(X^{-10})`$ uniformly, by choosing $`A`$ large enough. Indeed the tail is $`O((RX^4)^{d-A})`$. The same error suffices for a product of two tests.

For $`X\lt k\le2X`$ apply [Fourier estimate (3)](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/chow-yu-independent-bases/FOURIER.md) with zero conditioning depth, $`\theta=1`$ and coefficient exponent $`B=4`$. In each class sum first over the times for each fixed nonzero frequency and then apply (2). This gives

```math
\sum_{X\lt k\le2X}|\mathbb E f_k-m_k|
\ll (\log X)X^{-\gamma_1/Z}+X^{-9},\qquad Z=\log\log X ,
\tag{3}
```

for some $`\gamma_1>0`$. In particular the errors are absolutely summable. The estimates apply to an arbitrary subset of the times because the Fourier sums bound sums of moduli.

## 2. Nearby times

We will bound the sum of the absolute covariances for $`1\le k\lt l\le N`$. Organize pairs by $`X\lt l\le2X`$ and write $`h=l-k`$. First consider $`1\le h\le J_X`$ where

```math
J_X=\left\lceil X^{1/Z^2}\right\rceil .
```

Then $`k>X/2`$ for large $`X`$. Compare $`\mathbb E(f_k f_l)`$ with the Lebesgue integral of $`F_k(z)F_l(p^h z)`$ on the torus. For a fixed $`h`$ and a fixed pair of radius classes, the difference summed in absolute value over such $`k`$ is

```math
\ll X^{-\gamma_2/Z}+X^{-9}
\tag{4}
```

with a constant $`\gamma_2>0`$ uniform in these choices. In fact frequencies $`t,u`$ with $`t+p^h u=0`$ contribute identically to the two integrals. For every other pair in the truncation, use the two-block bound [Fourier estimate (3)](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/chow-yu-independent-bases/FOURIER.md) at $`\ell=0`$, $`\theta=1`$, $`c=(\log p)/2`$. Its coefficients $`t,u`$ have norm at most $`X^4`$ and $`h\le X`$. The product of the majorants in (2) has bounded sum. This proves (4) without any regularity of the centers or the order of the radii. Even after multiplication by $`J_X(\log X)^2`$ the bound in (4) is summable over dyadic $`X`$, since $`1/Z^2=o(1/Z)`$.

For retained indices the Lebesgue integral differs from $`m_km_l`$ by at most

```math
\sum_{u\ne0}|a_k(-p^h u)a_l(u)|
\ll m_l r_k^d\sum_{u\ne0}(1+r_kp^h|u|)^{-A}
\ll m_l p^{-hd}.
\tag{5}
```

Here we used $`|a_l(u)|\le m_l`$ and the bound $`\sum_{u\ne0}(1+s|u|)^{-A}\ll s^{-d}`$, valid for all $`s>0`$ by counting lattice shells for $`s\le1`$ and bounding by $`s^{-A}\sum_{u\ne0}|u|^{-A}`$ for $`s>1`$. Summing (5) over $`h`$ costs $`O(m_l)`$ for each $`l`$.

Put $`M_N=\sum_{k\le N}m_k`$. By (3), even over all pairs the total error in replacing $`m_km_l`$ by $`\mathbb E f_k\,\mathbb E f_l`$ is $`O(1+M_N)`$. Thus the nearby pairs contribute $`O(1+M_N)`$ to the sum of absolute covariances.

## 3. Distant times

For fixed $`X`$ and $`k\le2X`$ consider any subset $`\mathcal L_k`$ of the indices $`X\lt l\le 2X`$ with $`l-k>J_X`$. We may in particular stop at $`N`$. Use

```math
\ell=\left\lceil \frac{k\log p+14\log X}{\log q}\right\rceil .
```

With $`x_\ell`$ the first $`\ell`$ digits of $`x`$ as a partial sum, let $`g_k=F_k(p^k x_\ell)`$. Then $`g_k\ge0`$ is measurable with respect to $`\mathcal F_\ell`$ and

```math
|f_k-g_k|\ll X^2 p^k q^{-\ell}\le X^{-12}
```

up to a fixed constant, since the unused tail in each coordinate is at most $`q^{-\ell}`$. We have $`l\log p-\ell\log q\ge(\log p)J_X/2`$ for large $`X`$. Set $`Y=(\log p)J_X/2`$, so $`Y\ge \exp((\log X)/Z^3)`$. Equations (2) and (4) of the [Fourier estimates](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/chow-yu-independent-bases/FOURIER.md) with $`D=3`$ now give, uniformly in $`k`$ and in the earlier digits,

```math
\sum_{l\in\mathcal L_k}
\left|\mathbb E(f_l\mid\mathcal F_\ell)-m_l\right|
\ll (\log X) X^{-\gamma_3/Z^3}+X^{-9}=e_X
\tag{6}
```

for some $`\gamma_3>0`$. As in (3), we grouped by the radius of the later test and used (2). In particular $`\sum_X e_X\lt\infty`$ over dyadic $`X`$, and the right side of (3) can be included in $`O(e_X)`$ by decreasing $`\gamma_3`$ if needed.

Use the conditional expectation identity for $`g_kf_l`$. Multiplication by the nonnegative $`g_k`$, integration and (6) bound the sum of $`|\mathbb E(g_k f_l)-m_l\mathbb E g_k|`$ by $`O(e_X\mathbb E g_k)`$. Using (3) for the later test and restoring $`f_k`$ gives

```math
\sum_{l\in\mathcal L_k}|\mathrm{Cov}(f_k,f_l)|
\ll e_X\mathbb E f_k+X^{-11}.
```

Sum this over $`k\le\min(N,2X)`$, using (3) to bound the sum of their expectations by $`M_N+O(1)`$. Summing over the dyadic $`X`$ proves the required distant-pair bound.

## 4. Passage to the events

Uniform boundedness and nonnegativity give $`\mathbb E f_k^2\ll\mathbb E f_k`$. Combining our bounds, including the finitely many initial pairs, we have

```math
\mathbb E\sum_{k\le N} f_k=M_N+O(1),\qquad
\mathrm{Var}\left(\sum_{k\le N} f_k\right)\ll 1+M_N.
```

If $`M_N\to\infty`$, take the first index at which $`M_N\ge j^2`$ for each positive integer $`j`$. The overshoot is bounded. Chebyshev’s inequality and the first Borel–Cantelli lemma give $`\sum_{k\le N}f_k\sim M_N`$ almost surely on this subsequence. Monotonicity of **both sums** and the ratio of consecutive squares give the result at every index. If $`M_N`$ is bounded, the total sum of the tests has finite expectation.

Choose a smooth nonnegative majorant of the unit open cube $`(-1,1)^d`$, meaning a compactly supported function at least one there. By the first moment bound, only finitely many hits occur almost surely at indices with $`r_k\lt k^{-2}`$. Indeed enlarge those radii to $`k^{-2}`$ and apply the majorant on this selection alone, omitting any initial index where the enlarged radius exceeds $`1/4`$. The same majorant also proves the convergence assertion for the remaining indices.

For divergence, removing the small radii loses only a finite sum of volumes. On the remaining indices apply the smooth result to a countable sequence of upper and lower approximations to the cube indicator with integrals tending to $`2^d`$. Nonnegative smooth minorants can be taken supported inside the cube. Periodization preserves the inequalities since translates of the open cube scaled by $`r_k\le1/4`$ are disjoint. Intersect the full-measure sets for the countably many tests and squeeze. This proves the asserted asymptotic.
