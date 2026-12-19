# Ma's generalized Zalcman inequality with finitely many possible exceptional pairs

[Issue 1804](https://github.com/1337isnot1337/solved-conjectures/issues/1804) ·
[Sources and audit](audit.md) · [Kernel](kernel.md) ·
[Radial propagation](radial.md) · [Widely separated indices](arc.md) ·
[Failure of a proposed operator bound](block.md)

**Proposed partial theorem, 12 December 2026.** Let $`S`$ be the
class of univalent analytic functions
$`f(z)=z+\sum_{j\ge2}a_j z^j`$ on the open unit disk, with $`a_1=1`$.
There exists an absolute integer $`M_0`$ such that for every $`f\in S`$,
every $`m\ge M_0`$ and every $`2\le n\lt m`$,

```math
 |a_n a_m-a_{n+m-1}|\le(n-1)(m-1).
 \tag{1}
```

Equality in this range holds exactly for rotations of the Koebe
function $`K(z)=z/(1-z)^2`$. There is no restriction on $`m/n`$.
Only finitely many off-diagonal pairs can be exceptional.
The threshold is ineffective here. The unresolved finite set is
neither specified nor checked. See the [audit](audit.md) for the
published claim of the general inequality and the difficulty with
its stated proof.

There is no Lean formalization or independent mathematical review.

This page proves (1) when the **smaller** index is sufficiently
large. The [second part](bounded.md) then treats every fixed smaller
index as the larger one tends to infinity. It uses the
[kernel difference estimates](oscillation.md),
[single-frequency estimate](motion.md) and
[neighboring Milin sums](neighbors.md).

## Plan and dependencies

An apparent violation at large $`n`$ forces both normalized
coefficients close to modulus one. We use the larger index to choose
a rotation. When that coefficient is very close to extremal, we
transfer its deficit to a whole interval, using a comparison that
keeps track of parity. The smaller index supplies the potentially
missing parity. Otherwise the larger index is so large that a
short arc controls both its coefficient and the logarithmic
coefficients at the smaller scale.

We use the [de Branges theorem](https://doi.org/10.1007/BF02392821)
and analytic estimates from the diagonal Zalcman papers of
[Cheung, Hu and Tang](https://hexagonmath.org/pdf/2611.01232v1)
and [Teng Zhang](https://arxiv.org/pdf/2612.08910).
In particular, we use Zhang's lemmas on fitting, radial estimates
and Weinstein kernels. The proof here does not use the diagonal
conclusion or the large finite certificates in Zhang's paper.

Define

```math
 C=(f/z)^{1/2}=\sum_{j\ge0}c_j z^j,\qquad
 \log C=\sum_{k\ge1}t_k z^k/k,\qquad
 G=\log((1-z)C)=\sum_{k\ge1}g_k z^k .
```

Take constant terms $`1,0,0`$, respectively.
An input rotation replaces $`f(z)`$ by $`\bar\lambda f(\lambda z)`$,
$`|\lambda|=1`$. It preserves both sides of (1). Put

```math
 \begin{aligned}
 A_j&=\sum_{0\le i\lt j}|c_i|^2,
 &T_j&=\sum_{1\le k\lt j}(j-k)(1-|t_k|^2)/k,
 \\ L_j&=\log(j/A_j)-T_j/j,
 &\epsilon_j&=1-|a_j|/j.
 \end{aligned}
```

The Milin inequalities $`T_j\ge0`$ hold by de Branges.
The formal Lebedev–Milin inequality gives $`L_j\ge0`$ and the
sequence $`L_j`$ is nondecreasing
([Zhang, Lemmas 1.6 and 3.1](https://arxiv.org/pdf/2612.08910#page=3)).
The convolution for $`a_j`$ yields
$`|a_j|\le A_j\le j`$ by Cauchy–Schwarz.

## Reduction for large smaller index

Suppose that there are non-Koebe examples with $`n\to\infty`$ and
left side of (1) at least the right side. Here and below
non-Koebe excludes all rotations of $`K`$.
Write $`N=n+m-1`$, $`P=|a_n a_m|`$ and $`d=\epsilon_n+\epsilon_m`$.
Bieberbach and its equality statement imply

```math
 P\ge nm-2N,\qquad
 0\lt\epsilon_n,\epsilon_m\le\frac{2N}{nm}\le\frac4n .
 \tag{2}
```

For large $`n`$, set $`\omega=a_n a_m/P`$ and
$`Y=N-\Re(\bar\omega a_N)`$. Squaring the assumed inequality gives

```math
 (nm-N)^2\le(P-N)^2+2P Y,
 \qquad
 Y\ge\frac{(nm-P)(nm+P-2N)}{2P}\gtrsim nm d .
 \tag{3}
```

Here $`nm-P\ge nm d/2`$ and $`N/(nm)\to0`$.
We can pass to a subsequence in either of the following ranges.

## A. The nearly extremal range

Assume $`\epsilon_m\le(\log m)^{-3}`$.
Use the input rotation supplied by the [radial estimates](radial.md)
at $`L=m`$. Then

```math
 \sum_{1\le k\le2m} k|g_k|^2\lesssim\epsilon_m,\qquad
 T_N/N\lesssim d.
 \tag{4}
```

Indeed the radial weight is bounded below on these frequencies.
If $`m`$ is odd and $`N`$ even, $`n`$ is even. Apply the
even-index part of that argument separately at $`L=n`$, which
is allowed by (2). It gives $`1-|t_1|^2\lesssim\epsilon_n`$.
This bound is invariant under rotation, so it applies in the
rotation chosen at $`m`$ and proves (4) also in that case.

Put $`\mu_j=\sum_{1\le k\lt j}(1-k/j)g_k`$ and
$`\sigma_j=\sum_{1\le k\lt j}(1-k/j)k|g_k|^2`$.
For $`j=n,m,N`$,

```math
 -2\Re\mu_j=T_j/j+\sigma_j\lesssim d,\qquad
 a_j/j=e^{2\mu_j}(1+O(\sigma_j)).
 \tag{5}
```

The first relation follows by expanding $`|1+kg_k|^2`$ and using
(4), together with $`T_j/j\le-\log(1-\epsilon_j)`$ for $`j=n,m`$.
For the second, define the entire function

```math
 F_j(v)=e^{-2v\mu_j}\frac1j[z^{j-1}]
 (1-z)^{-2}e^{2vG(z)} .
```

We have $`F_j(0)=1`$ and $`F_j'(0)=0`$. Apply formal Lebedev–Milin
to $`(1-z)^{-1}e^{vG(z)}`$ and use the convolution for its square.
Expanding $`|1+vkg_k|^2`$ gives
$`|F_j(v)|\le e^{|v|^2\sigma_j}`$ as in
[Zhang, Lemma 5.5](https://arxiv.org/pdf/2612.08910#page=42).
The Cauchy estimate on $`|v|=\sigma_j^{-1/2}`$ bounds the sum of
degrees at least two at $`v=1`$ by $`O(\sigma_j)`$, since
$`\sigma_j=o(1)`$. The case $`\sigma_j=0`$ is immediate. This proves (5).

The large common phase need not be estimated separately. By
Cauchy–Schwarz and (4),

```math
 |\mu_n|^2\lesssim \epsilon_m\log n,\qquad
 |\mu_N-\mu_m|^2\lesssim\epsilon_m .
```

For the second bound the squared dual norm of the weight difference
is bounded by $`\sum_{k\lt m} k/m^2+\sum_{m\le k\lt2m}1/k`$.
Consequently (5) gives

```math
 \bar\omega a_N/N
 =\exp(2i\Im(\mu_N-\mu_m-\mu_n))+O(d),\qquad
 Y/N\lesssim d\log n .
```

Use $`1-\cos x\le x^2/2`$ in the last step.
This contradicts (3) since $`N\le2m`$.

## B. The remaining range

Suppose $`\epsilon_m\gt(\log m)^{-3}`$.
Then $`n\le4\log^3 m`$ by (2), so
[the arc estimates (1), (2) and (5)](arc.md) apply with
$`|a_m|\ge m/2`$. In their rotation we obtain

```math
 \begin{aligned}
 |a_N-a_m|&\lesssim m^{1-1/20},
 \\ |a_n-1|^2&\le(n-1)^2\left(1+
 O\left(\frac{\log n}{n}\epsilon_m\right)\right).
 \end{aligned}
```

Indeed the logarithmic energy in the arc estimate is at most
$`-\log(1-\epsilon_m)+O(m^{-1/20})=O(\epsilon_m)`$.
Use $`\sum_{j\lt n}(n-j)^2/j\le n^2(1+\log n)`$.
It follows that

```math
 \frac{|a_n a_m-a_N|}{m(n-1)}
 \le (1-\epsilon_m)(1+o(\epsilon_m))+o(\epsilon_m)
 \lt 1-1/m
```

eventually, again a contradiction. Thus there is an absolute
threshold on the smaller index. For each of the finitely many
smaller indices below that threshold, the [fixed-index argument](bounded.md)
supplies a threshold on the larger index. Taking the maximum suffices.
Finally $`a_j=j\lambda^{j-1}`$ for a Koebe rotation gives equality in (1).
