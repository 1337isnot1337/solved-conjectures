# Strict log-concavity away from the ends for tableau major indices

**Research result towards [Billey–Konvalinka–Swanson 8.1 and 8.3(1)](https://arxiv.org/pdf/1905.00975#page=24).** The following proposed theorem implies both conjectures for all sufficiently large sizes. It gives no numerical bound on the remaining sizes.

For a straight shape $`\lambda\vdash n`$, let $`F(q)=\sum_{j=0}^D f_jq^j`$ count standard Young tableaux by major index with its minimum subtracted. The major index adds the labels $`i`$ for which $`i+1`$ is in a lower row. Put $`m=n-\max(\lambda_1,\lambda'_1)`$.

**Theorem.** There exists an absolute integer $`K\ge2`$ such that, for **every** shape with $`m\ge5`$,

```math
 f_j^2\gt f_{j-1}f_{j+1}\qquad(K\le j\le D-K).
```

The threshold of five cells off a longest line is sharp. The family $`(L,2,2)`$ has a drop at its very center for arbitrarily large $`L`$ by Proposition 8.2 of the source. See also the [small cases](THIN.md).

Consequences proved [below](#consequences):

* All large nonrectangles with $`m\ge5`$ are unimodal. All large rectangles with both dimensions greater than one have a single drop by one in their first half, from degree zero to degree one, and recover immediately.
* There is a constant $`C`$ such that every shape with at least $`C`$ corners has strictly log-concave coefficients throughout the interior. In particular, **only polynomially many** partitions of $`n`$ can fail log-concavity, strengthening the [proportion estimate for 8.4](https://github.com/1337isnot1337/solved-conjectures/blob/4299ea4f700ac03abe90d1ebba55b4e41779eb52/research/bks-tableau-log-concavity/PROOF.md).
* Using a short [finite-difference certificate for the thin families](THIN.md) gives the full classification in 8.1 outside a finite set of sizes. This last step uses exact integer computation. The theorem itself and the first two consequences are analytic and combinatorial.

## Setup

By [Stanley’s formula (1) in the source](https://arxiv.org/pdf/1905.00975#page=3), the shift is $`\sum_i(i-1)\lambda_i`$ and

```math
 F(q)=\frac{\prod_{j=1}^n(1-q^j)}{\prod_{h\in\lambda}(1-q^h)},
 \qquad D=\sum_{j=1}^n j-\sum_{h\in\lambda}h,
 \qquad f_j=f_{D-j}.
```

Here $`h\in\lambda`$ ranges over the multiset of hook lengths. Transposition preserves it. Arrange that the first row has length $`L=n-m\ge\lambda'_1`$. Delete this row to obtain $`\nu\vdash m`$. The hooks in the first row are distinct, so

```math
 F(q)=\frac{\prod_{s\in S}(1-q^s)}{\prod_{h\in\nu}(1-q^h)},
 \qquad
 S=\{L+i-\nu_i:1\le i\le m\}.
 \tag{1}
```

Indeed $`S`$ is strictly increasing in the indicated order, lies in $`[1,n]`$ and avoids every first-row hook $`L+1-j+\nu'_j`$. Such a hook exceeds $`L+i-\nu_i`$ if $`j\le\nu_i`$ and is smaller otherwise. Pad $`\nu`$ by zeros here and below.

Suppose the theorem fails. Take a sequence of failing triples $`(\lambda,m,k)`$ with $`m\ge5`$ and $`\min(k,D-k)\to\infty`$. We may assume $`k\le D/2`$. Necessarily $`n\to\infty`$. Passing to a subsequence, either $`\nu`$ is fixed, or $`m\to\infty`$.

* For **fixed** $`\nu`$, [the spline argument](FIXED.md) proves strict log-concavity even at growing indices with $`k=o(n)`$. The contributions from the secondary poles of the reciprocal hook product become small enough precisely for $`m\ge5`$.
* For **growing** $`m`$, use the following common test.

## The tilted test

Choose $`t\ge0`$ so that the distribution

```math
 p_j=\frac{f_j r^j}{F(r)},\qquad r=e^{-t},
```

has mean $`k`$. Its mean starts at $`D/2`$, decreases at rate equal to the variance $`V=\sigma^2`$, and tends to zero. Put

```math
 \phi(\theta)=e^{-\mathrm i k\theta} F(re^{\mathrm i\theta})/F(r),
 \qquad W(\theta)=2-2\cos\theta .
```

We show

```math
 2p_k-p_{k-1}-p_{k+1}
 =\frac1{2\pi}\int_{-\pi}^{\pi} W(\theta)\phi(\theta)\,d\theta
 \sim \frac{1}{\sqrt{2\pi}\,\sigma^3}.
 \tag{2}
```

The identity is Fourier inversion. A positive left side implies $`p_k^2\gt p_{k-1}p_{k+1}`$ by the arithmetic-geometric mean inequality, and the weights cancel.

As in [the proof for typical shapes](https://github.com/1337isnot1337/solved-conjectures/blob/4299ea4f700ac03abe90d1ebba55b4e41779eb52/research/bks-tableau-log-concavity/PROOF.md), it suffices to exhibit scales $`N\to\infty`$ and $`0\lt u\le1`$ with $`V\asymp N/u^2`$, an expansion

```math
 \log\phi(\theta)=-V\theta^2/2+O(N|\theta|^3/u^3)
 \qquad (|\theta|\le\delta u),
 \tag{3}
```

and a contribution $`o(\sigma^{-3})`$ outside that interval, for sufficiently small fixed $`\delta\gt0`$. Use the branch vanishing at zero. Indeed (3) gives $`|\phi(\theta)|\le e^{-V\theta^2/4}`$ there and $`\phi(x/\sigma)\to e^{-x^2/2}`$ for each fixed $`x`$. Since $`\sigma^2 W(x/\sigma)\to x^2`$ and is bounded by $`x^2`$, the substitution $`x=\sigma\theta`$ and dominated convergence give (2).

Pass to a subsequence on which one of three alternatives holds.

1. [Bounded tilt on the size scale](CENTER.md), $`nt=O(1)`$. Take $`N=m`$ and $`u=1/n`$. A displaced contour estimate retaining two powers of the angle is needed even for diagrams arbitrarily close to one row.
2. [Small positive tilt](HOOKS.md), $`t\to0`$ and $`nt\to\infty`$. Take $`u=t`$ and let $`N`$ count the hooks of $`\nu`$ of length at most $`1/t`$. Subadditivity of the hook multiplicities both controls the numerator in (1) and prevents the short hooks from concentrating at resonances.
3. [Tilt bounded away from zero](HOOKS.md), $`t\ge\epsilon\gt0`$. Here the length-one hooks alone give sufficient decay.

Each case gives (2), contradicting failure. This proves the theorem.

## Consequences

For $`m\ge5`$ and $`n\to\infty`$ the degree tends to infinity. Indeed it counts pairs of cells in distinct rows and columns, and the pairs meeting the first row alone give $`D\ge m(L-1)`$, where $`L\ge\sqrt n`$. The theorem and symmetry give strict increase from $`K-1`$ to $`\lfloor D/2\rfloor`$ for sufficiently large $`n`$. To see this, start at the middle, comparing the central term with its equal neighbors if $`D`$ is even and the two equal central terms with the next outer pair if $`D`$ is odd. Strict log-concavity propagates strict increase down to the indicated starting index.

For the bounded initial segment, write $`a_h`$ for the multiplicity of hook length $`h`$ in $`\lambda`$, and $`c=a_1`$ for the number of corners. By [subadditivity](HOOKS.md), $`a_h\le hc`$. For each fixed $`j\ge1`$, as $`c\to\infty`$,

```math
 f_j=\frac{c^j}{j!}+O_j(c^{j-1}).
```

Indeed the contribution of $`(1-q)^{1-c}`$ alone has this expansion, and using any factor of length at least two reduces the number of selected parts to at most $`j-1`$. This gives strict increase and strict log-concavity at all the finitely many initial indices for sufficiently large $`c`$. The leading constants in the latter comparison satisfy $`1/(j!)^2\gt1/((j-1)!(j+1)!)`$. Also $`c\le m+1`$, so the asserted absolute corner bound follows. Partitions with fewer than $`C`$ distinct parts are specified by fewer than $`C`$ pairs of integers at most $`n`$, giving the polynomial count.

For bounded $`c`$, each fixed hook length occurs for all sufficiently large $`n`$. Otherwise both the multiplicities of distinct row lengths and every step down in row length, including the last step to zero, are smaller than that missing length. In fact a block of equal rows gives all hooks up to the block height in its last column, and each step gives all lengths up to its size in the bottom row of that block. This would bound both dimensions. Thus for a nonrectangle, $`a_1\ge2`$ and $`a_h\ge1`$ for $`2\le h\le K`$. Through degree $`K`$, $`(1-q)F(q)`$ has nonnegative coefficients by direct expansion. The two cases on $`c`$ are exhaustive by subsequences.

For a rectangle of height $`d\ge2`$ and width $`L\ge d`$ the initial factors of $`F`$ through degree $`K`$, once $`L\ge K`$, are

```math
 \prod_{h=2}^K(1-q^h)^{-(\min(h,d)-1)} .
```

Here $`f_0=1,f_1=0,f_2=1`$. Starting at weight two these coefficients are weakly increasing. View them as counting partitions with colors numbered from one through $`\min(h,d)-1`$ on each part $`h`$. Increase one largest part by one, choosing the lowest color among the largest parts and keeping that color. There is now a unique largest part, so this is injective. The theorem supplies the rest up to the middle. This proves the asserted eventual near unimodality.

[Tracking issue #1709](https://github.com/1337isnot1337/solved-conjectures/issues/1709) · [Scope and checks](README.md)
