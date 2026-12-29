# Many separated peaks are necessary for failure of the heat maximal bound

**Source update, 29 December.** [Theorem B in the 22 December version](https://arxiv.org/pdf/2612.15441v4#page=5) claims a dimension-free estimate that would exclude the failure scenario below. The [source comparison](SOURCE-UPDATE.md) explains the effect on these 14 December notes.

[Issue 2452](https://github.com/1337isnot1337/solved-conjectures/issues/2452) · [ProofAtlas 451](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w045049-dimension-free-ball-maximal-weak-11) · 14 December 2026 · worker 11 of afeee1e96e

**Research result.** Theorem 1 below is a necessary condition for a counterexample, with a converse. This argument alone does not decide existence. This is a written argument without independent review or Lean verification.

[Stein and Strömberg, Problem (1)](https://doi.org/10.1007/BF02384314) ask whether the centered Euclidean ball maximal operator on Lebesgue measure has a weak $(1,1)$ bound uniform in the dimension. Write $H_t$ for convolution with the centered Gaussian of covariance $tI$. The [December preprint of Wang, Yu, Zhang, Zhang and Zhao](https://arxiv.org/pdf/2612.15441v1#page=5), Theorem B, claims equivalence with the same bound for the supremum of $H_t$ over $1\le t\le2$. We use that comparison **only** for the conclusion about balls. The heat result below is self-contained apart from standard facts about Gaussian measure, Fourier series and Brownian motion.

## 1. Statement

Use probability Haar measure on a flat torus $T=(\mathbb R/a\mathbb Z)^d$ of arbitrary side $a$. Use the periodized Gaussian for $H_t$. For a finite increasing grid $1\le t_1\lt\cdots\lt t_n\le2$ and a nonnegative integrable $f$, write

```math
m=\int_T f,\qquad F_i=H_{t_i} f,\qquad F=\max_i F_i .
```

For $0\lt m\lt1$, call indices $i_1\lt\cdots\lt i_k$ separated peaks at $x$ if each $F_{i_j}(x)\ge m^{1/4}$ and between each consecutive pair some grid value at $x$ is at most $m^{1/2}$. No local maximum convention is needed.

**Theorem 1.** The Euclidean heat maximal operator on $[1,2]$ fails to have a dimension-free weak $(1,1)$ bound if and only if there are tori, grids and functions as above with positive means tending to zero for which, on a set of probability at least $0.9$, there are at least

```math
k=\left\lfloor 10^{-10}\log^2(1/m)\right\rfloor
```

separated peaks. The examples in the forward implication can also satisfy

```math
\Pr(F>1)>0.99,\qquad \|\log^+ F\|_2\le 10. \tag{1}
```

In fact **every** example satisfying (1) with sufficiently small $m$ has the asserted peaks. The numerical constants are chosen for convenience.

The main point is to encode a small number of excursions by a short list of bits. The list will be sampled independently of the original winning time, conditional on a common starting point. A change of Gaussian increments produces an endpoint realizing that list. A semiconvexity estimate keeps the original winning time above the lower level at the new endpoint. This forces a contradiction unless the list is often long. The use of Gaussian coupling, the logarithmic supporting inequality and a second moment for a Brownian path builds on [Wang et al., `7](https://arxiv.org/pdf/2612.15441v1#page=118). Here the bits describe whole intervals of indices in the conditional distribution of winning times.

## 2. Normalization and transference

For fixed dimension and grid the Euclidean weak constant is at most $n$ by integration. Its supremum over torus sides equals the Euclidean constant. In one direction periodize compactly supported nonnegative data on a cube large enough to contain the support and an arbitrarily large part of the strict level set. The torus values dominate the original ones in that cube, and volume normalization cancels from the ratio. Truncation from below handles general data. In the other direction truncate periodic data to a large union of fundamental cubes. On cubes a distance at least $R$ from the boundary the missed tails tend to zero uniformly as $R$ tends to infinity, by bounding the Gaussian by its supremum on each translated cube and summing the tails for this fixed torus and finite grid. For fixed $R$ the boundary fraction tends to zero. Test first on a slightly higher level and then pass down to the strict level. The continuous interval can be exhausted by finite grids by continuity for positive times.

If uniformity fails, choose grids and tori with weak constants $G$ tending to infinity. For each take data scaled to level one, of mean $m_0$ and level probability $p>Gm_0/2$. Sum $J=\lceil6/p\rceil$ translates. With independent uniform shifts, the expected covered fraction is at least $1-(1-p)^J>0.99$. Choose shifts attaining more than $0.99$. Then $m=Jm_0\le14/G$ and $\Pr(F>u)\le14/u$. Integration of the tail of $\log^+ F$ gives squared norm at most $28$. This proves (1). Conversely even one peak on a set of probability $0.9$ gives a weak ratio at least $0.45m^{-3/4}$ by using half the peak threshold, which proves the reverse implication.

## 3. An independent endpoint estimate

Let $e_i$ be disjoint indicators on $T$ with sum at most one. For $0\lt h\le1$ set $g_i=H_{2h}e_i$. With an absolute constant,

```math
\sum_i\int_T g_i\,1_{\{F_i>r\}}\le C\sqrt{m/(hr)}\qquad(r>0). \tag{2}
```

Here and below the estimates do not depend on the time mesh. To see this, let $B$ be Brownian motion on the torus started uniformly and put $Z=\sum_i g_i(B_{t_i})$. We first show $\mathbb E Z^2\le C/h$. With $A=-\Delta/2$, Fourier multipliers give

```math
\|AH_u\|_{2\to2}\le C/u,\quad
\|\nabla H_u\|_{2\to2}\le C/\sqrt u,\quad
\|\nabla AH_u\|_{2\to2}\le C/u^{3/2}.
```

For any subset of indices and operator family $D_v$, expand $`D_{v_i}=D_b+\int_b^{v_i} D'_v\,dv`$ for $v_i\ge b$. The norm of $\sum D_{v_i}e_i$ is at most $`\|D_b\|+\int_b^{\max v_i}\|D'_v\|\,dv`$, since every subsum of the indicators has norm at most one. Empty sums are zero. Applying Itô's formula to each backwards heat solution gives

```math
Z=\sum_i H_{2h+t_i}e_i(B_0)
+\int_0^2\left\langle
\sum_{i:t_i\ge s}\nabla H_{2h+t_i-s}e_i(B_s),dB_s
\right\rangle .
```

The first term has norm bounded by an absolute constant by the expansion with $b=1$. The integrand has spatial norm at most $C/\sqrt h$ by taking $b=2h$. Stationarity and the Itô isometry prove the claim.

For $R=2^j r$, $j\ge0$, set $`v_i=g_i1_{\{R\lt F_i\le2R\}}`$, $S_R=\sum_i\int v_i$, and $V=\sum_i v_i(B_{t_i})$. Weight the Brownian law by $f(B_0)$ without normalizing, denoting integration by $\mathbb E_f$. Its total mass is $m$. The density at $t_i$ is $F_i$, so

```math
R S_R\le\mathbb E_f V,\qquad
\mathbb E_f V^2\le2R\,\mathbb E V^2\le2R\,\mathbb E Z^2.
```

Indeed in every product term condition on the earlier endpoint and use $F_i\le2R$ on the support of its factor. Cauchy–Schwarz and summation over $j$ give (2).

## 4. Realizing a finite message

Fix $0\lt h\le1$ and an integer $N\ge1$. Given $z\in T$, let $\gamma_z$ be the law of $z$ plus a Gaussian of covariance $hI$, reduced modulo the periods. For any measurable map $b(z,x)$ taking values in $N$ bits we construct $z,Y,X,M$ with the following properties.

* $z$ is uniform. Given $z$, both $Y$ and $X$ have law $\gamma_z$.
* $M=b(z,X)$ is independent of $Y$ given $z$.
* Let $W=\log^+ F$ for the current data, with positive mean. Use lifted increments from $z$ to evaluate the displacement $D=X-Y$ in Euclidean space. Then

```math
\mathbb E\left[W(X)-W(Y)-\langle\nabla W(Y),D\rangle+\tfrac12|D|^2\right]
\le (\|W\|_2+1)\sqrt{2N\log 2}+hN\log 2 . \tag{3}
```

Here $W$ is periodic and Lipschitz since every $F_i$ is smooth and strictly positive on this compact torus. In particular the gradient used at a uniform point exists almost surely.

For completeness, divide $h$ into $l$ equal steps of length $s=h/l$. Draw $M$ according to the bit probabilities under $\gamma_z$ and independently draw the original $l$ Gaussian increments of covariance $sI$, whose endpoint is $Y$. Transform these increments, given $z,M$, to obtain the law of $l$ such increments conditioned on their endpoint having message $M$. The transformation uses the increments in order, and the new increment at step $j$ depends only on the first $j$ old increments and $z,M$. Denoting new minus old increments by $D_j$, one can arrange

```math
\mathbb E \sum_{j=1}^l |D_j|^2/s
\le 2\mathbb E[-\log\Pr(M\mid z)]\le2N\log 2. \tag{4}
```

Indeed, transform scalar coordinates successively by increasing quantiles of their target laws given the preceding new coordinates. These kernels may be chosen measurably by integrating the conditioning indicator against the remaining Gaussian coordinates and taking generalized inverses. For a standard normal $U$ the increasing transport $T_0$ to a law $\nu$ of finite relative entropy costs

```math
\mathbb E|T_0(U)-U|^2\le2D_{\rm KL}(\nu\|\gamma),
```

where $\gamma$ is standard normal. This is the one-dimensional Gaussian transport inequality. For a smooth positive density ratio bounded above and away from zero, change variables and integrate by parts to obtain the difference of the right and left sides as $2\mathbb E[T_0'(U)-1-\log T_0'(U)]\ge0$. Gaussian tail comparison gives at most linear growth of the transport, so the boundary term vanishes. For general finite entropy, clip the density ratio to $[1/j,j]$, normalize and smooth by the Gaussian-preserving map $x\mapsto e^{-t}x+\sqrt{1-e^{-2t}}U$ with independent noise. Clipping and normalization converge in mass and entropy by dominated convergence. Smoothing cannot increase entropy by Jensen's inequality, and one can send $t$ to zero for each clipped law. Quantiles converge almost everywhere under weak convergence, so Fatou gives the inequality. After scaling, the entropy chain rule sums these scalar inequalities. The entropy of conditioning on a positive-probability event is the logarithm of the reciprocal probability. This proves (4) and the claimed marginal properties.

Now $D=\sum_j D_j$, so $\mathbb E|D|^2\le2hN\log 2$. In the expectation paired with $D_j$, replace $\nabla W(Y)$ by $\nabla H_{h-js}W(Y_j)$, where $Y_j$ is the old position after step $j$. This is valid because all later old increments are independent of the old past and the message given $z$. Each $Y_j$ is uniform. The absolute expectation of the gradient term in (3) is at most

```math
\sqrt{2N\log 2}\left(s\sum_{j=1}^l\|\nabla H_{h-js}W\|_2^2\right)^{1/2}.
```

The sum with factor $s$ converges to $`\int_0^h\|\nabla H_u W\|_2^2\,du=\|W\|_2^2-\|H_h W\|_2^2`$ by Fourier series, including continuity at zero for Lipschitz $W$. Choose $l$ large enough that the square root is at most $`\|W\|_2+1`$. The two unpaired values of $W$ have equal integrals. This proves (3).

## 5. Counting excursions

Take the first maximizing index $i(y)$ at each point. Set $`e_i=1_{\{i(y)=i\}}`$ as functions of $y$. Suppose (1) holds. Use $k$ from Theorem 1, $N=100k$, $h=1/N$, $r=\sqrt m$, and $L=\log(1/m)/4$. We work with $m$ sufficiently small that $k\ge1$.

At each starting point $z$, partition $[0,1)$ into successive half-open intervals $J_i(z)$ of lengths $p_i(z)=H_h e_i(z)$, in index order. Independently of this partition take the $N$ equal bins of $[0,1)$. The message $b(z,x)$ is defined as follows.

* If there are $k$ separated peaks at $x$, give the all-zero message.
* Otherwise take the maximal consecutive runs of indices with $F_i(x)>r$ that contain at least one index with $F_i(x)\ge e^{-L}$. There are fewer than $k$ such runs. Mark a bin by one if it meets the union of the intervals $J_i(z)$ belonging to these runs in positive length. All remaining bits are zero.

For the fraction $a(z,x)$ of marked bins, counting the two possible boundary bins of each run yields

```math
a(z,x)\le\frac{2k}{N}+\sum_i p_i(z)1_{\{F_i(x)>r\}} .
```

Use this message in (3). Let $U$ be uniform in $J_{i(Y)}(z)$ conditional on $z,Y$, sampled using fresh independent randomness. Zero-length intervals have zero probability of selection. Given $z$, $U$ is uniform on $[0,1)$ and independent of $M$. Consequently

```math
\begin{aligned}
\Pr(\text{the bin of } U\text{ is marked})
&=\mathbb E a(z,X)
\\ &\le 2k/N+\sum_i\int_T (H_{2h}e_i)1_{\{F_i>r\}}
\\ &\le 0.02+C\sqrt{N}\,m^{1/4}.
\end{aligned} \tag{5}
```

The second line uses self-adjointness and the two marginal laws given $z$. The last line is (2). In particular this probability is below $0.03$ for sufficiently small $m$.

For every lift of $x$, the function $\log F_i(x)+|x|^2/2$ is convex. Indeed $F_i=H_1 H_{t_i-1}f$ on the periodic extension, and after multiplication by $\exp(|x|^2/2)$ this is a Laplace transform of a positive measure. Hölder's inequality gives log convexity. The same convexity after quadratic addition holds for $W$ by taking the maximum with zero before adding the quadratic. Thus the random quantity on the left of (3) inside the expectation is nonnegative. When $F(Y)>1$ the maximizing log heat value touches $W$ at $Y$ and has its gradient there almost surely. The supporting inequality applied to that single index bounds the same quantity from below by

```math
W(X)-\log F_{i(Y)}(X).
```

In particular it is at least $L$ if $F_{i(Y)}(X)\lt e^{-L}$ and $F(Y)>1$. From (1), (3) and Markov's inequality,

```math
\Pr(F_{i(Y)}(X)\lt e^{-L})
\le 0.01+\frac{11\sqrt{2N\log 2}+\log 2}{L}\lt 0.03
```

for all sufficiently small $m$, since $\sqrt N\le10^{-4}\log(1/m)$. If $X$ lacks $k$ separated peaks and the selected value at $X$ is at least $e^{-L}$, the bin containing $U$ must be marked, almost surely. Combining with (5) gives failure probability below $0.06$. The endpoint $X$ is uniform. This proves Theorem 1.

## 6. Scope and remaining step

A single large value at a typical point would suffice to witness failure. The theorem forces many returns, with a ratio of at least $m^{-1/4}$ between each peak and the intervening low value. The same argument works with fewer bits when the excursions are easier to describe. It uses no bound on the number of time indices in a run.

One possible next step would bound the measure of these repeated excursions directly for positive heat solutions with small mean. For instance, a bound below $0.9$ for the probability in Theorem 1, for all sufficiently small $m$ uniformly over dimensions, periods and grids, would suffice. The second moment in (2) controls the overlap after an independent heat step. It does not by itself bound oscillations on an individual trajectory. There is no unconditional endpoint bound or diverging example here.
