# An improved exponent for Erdős–Graham problem 312

**Proposed partial theorem, 11 December 2026.** The argument combines a bound for the number of resonant frequencies with a random subsum using several scales. It improves the exponent in [Korsky's Theorem 1](https://arxiv.org/pdf/2607.04157v2) by a factor of order $`\sqrt{\log K}`$ if correct. It does not reach order $`K`$.

Use the mass $`M`$ and gap $`\Delta`$ from the [composite estimate](frequency-count.md). There is an absolute $`c>0`$ such that every finite multiset of positive integers with $`M(A)>K`$, for large $`K`$, satisfies

```math
 \Delta(A)\le \exp(-c\sqrt K\log K).
 \tag{1}
```

The prime part of the argument below is independent of the composite estimate. It retains Korsky's activation and normal comparison. The two additions are the packing argument in Section 1 and the allocation of the mean in Section 2.

## 1. Packing almost simultaneous residues

Take $`x`$ large, $`D=x/\log x`$, $`N=e^x`$. Let $`\mathcal P`$ be a set of $`T`$ distinct primes $`p\ge x^{7/4}`$. For real $`z`$ let

```math
 r_p(z)=z-p\left\lfloor z/p+1/2\right\rfloor .
```

Fix constants $`A,B\ge1`$ and put $`s=AD`$. Suppose $`T\ge C_0 A D^2`$ with $`C_0`$ a sufficiently large absolute constant. For $`s\le H\le 2Bx`$ let

```math
 \mathcal B(H)=\left\{0\le z\le N^3:
   \#\{p\in\mathcal P:|r_p(z)|\le H\}\ge T/2\right\}.
```

Then its Lebesgue measure satisfies

```math
 |\mathcal B(H)|\le 4s\exp\big(C_1 D\log(2+H/s)\big).
 \tag{2}
```

Here $`C_1`$ is absolute and $`x`$ may be sufficiently large in terms of $`A,B`$.

**Separation.** Choose a maximal $`2s`$-separated subset of $`\mathcal B(H)`$, of size $`m`$. Its radius $`2s`$ neighborhoods cover the set. For any two different chosen points $`z,z'`$ the condition $`|r_p(z)-r_p(z')|\le s`$ forces $`p`$ to divide a positive integer within $`s`$ of $`|z-z'|`$. There are at most $`2s+1`$ such integers, each below $`2N^3`$ and divisible by at most $`3D`$ primes in $`\mathcal P`$. Thus the proportion of primes for which this pair is close is at most $`2^{-12}`$ on increasing $`C_0`$.

**Sampling.** Sample $`h=\lceil(\log_2 m)/3\rceil`$ primes independently and uniformly, with replacement. Keep points with all sampled residues in $`[-H,H]`$. Their expected number is at least $`m2^{-h}\ge m^{2/3}/2`$. The expected number of pairs of original points close in every sampled coordinate is at most $`m^2 2^{-12h}\le m^{-2}`$. Delete one point of each surviving close pair. Some sample therefore leaves at least $`m^{1/2}`$ points when $`m`$ is sufficiently large, with their residue columns more than $`s`$ apart in the sup norm. Bounded $`m`$ already gives (2).

**Rank.** Write the sampled rows and retained columns as a matrix $`R=(r_{p_i}(z_j))`$. The integral matrix $`Q`$ with entries $`(z_j-R_{ij})/p_i`$ has rank less than $`k=\lceil 32D\rceil`$. Indeed, in any $`k`$-rowed square minor multiply each row by its prime. The rows become a common row $`(z_j)`$ minus rows bounded by $`H`$ entrywise. By multilinearity at most one common row can be used. Hadamard's determinant bound gives

```math
 |\det Q_{\rm minor}|
 \le \frac{k^{k/2}(H^k+kN^3H^{k-1})}{x^{7k/4}}
 \le (1+kN^3)\left(\frac{\sqrt k\,2Bx}{x^{7/4}}\right)^k
 \lt 1
```

for large $`x`$, since the logarithm of the last bound is at most $`3x-(1/4+o(1))k\log x`$. Such a determinant is an integer, hence zero. As $`R`$ is a rank-one matrix minus a row scaling of $`Q`$, it has rank at most $`k`$.

**Volume.** In the column space of $`R`$ with its inherited sup norm, disjoint open balls of radius $`s/2`$ about the retained points lie in the ball of radius $`H+s/2`$. Comparing volumes gives $`m^{1/2}\le(1+2H/s)^k`$. This proves (2).

## 2. A subsum using several scales

We prove that if $`T\ge C_0 A D^2`$ and each $`p\in\mathcal P`$ occurs at least $`p/s`$ times, then some subsum is in $`(1-1/N,1)`$. We will fix $`A,B`$ as large absolute constants. Throughout, $`x`$ is sufficiently large for these choices.

Use $`s_j=2^j s`$, for $`0\le j\le J`$, stopping at the first $`s_J\ge Bx`$. Thus $`s_J\lt 2Bx`$. Allocate proportions $`b_j`$ of the mean by starting with $`(j+1)2^{-j}/8`$ at each scale, then adding all remaining mass to $`b_J`$. The series before truncation sums to $`1/2`$. In particular

```math
 \sum b_j=1,\qquad b_0\ge1/8,\qquad b_J\ge1/2,\qquad
 b_js_j\ge (j+1)s/8 .
 \tag{3}
```

For each $`p`$ choose exactly one scale or none. At scale $`j`$ choose a uniform number of copies in $`0,\ldots,u_{pj}`$, where

```math
 u_{pj}=\lfloor p/s_j\rfloor,\qquad
 G_j=\sum_{p\in\mathcal P}u_{pj}/p,\qquad
 \theta_j=2b_j/G_j .
```

Use probability $`\theta_j`$ for scale $`j`$, independently across primes. All remaining probability gives zero. This is valid since $`p\ge2s_J`$ for large $`x`$, so

```math
 \frac{2b_js_j}{T}\le\theta_j\le\frac{4b_js_j}{T},
 \qquad \sum_j\theta_j\le 4s_J/T\lt1/2 .
```

Every outcome is allowed because only one scale is used at each prime. The sum $`X`$ has expectation $`\sum_j\theta_j G_j/2=1`$. Every summand is between 0 and $`1/s`$. The variance $`\sigma^2`$ of $`X`$ is at most $`1/s`$ by the mean bound and at least a constant times $`T\theta_0/s^2\gg 1/s`$ by the conditional variance at scale zero.

Write $`\psi(t)=\mathbb E e^{it(X-1)}`$. The [small-frequency argument](frequency-count.md#a-weighted-frequency-test) applies verbatim with $`\ell=s`$, giving for an absolute $`\eta>0`$

```math
 |\psi(t)-e^{-\sigma^2 t^2/2}|
 \ll |t|^3s^{-2}e^{-c_1t^2/s}\qquad (|t|\le\eta s).
 \tag{4}
```

For larger frequencies put $`z=|t|/(2\pi)`$. The same single-factor estimate gives

```math
 |\psi(t)|\le
 \exp\left(-c_2\sum_{p\in\mathcal P}\sum_j
 \theta_j \min\left(1,\frac{|r_p(z)|^2}{s_j^2}\right)\right).
 \tag{5}
```

Indeed, writing $`F_j`$ for the characteristic function conditional on scale $`j`$ at this prime, the squared modulus of the mixture is at most $`1-2(1-\sum_j\theta_j)\sum_j\theta_j(1-\Re F_j)`$. This follows on expanding the square and using $`\Re(F_i\overline{F_j})\le1`$. Apply the uniform geometric-sum estimate of the linked proof to each scale. No independence between different scales of the same prime has been assumed.

## 3. Integrating the exceptional frequencies

Fix $`0<\kappa\lt\min(1,\eta/(4\pi))`$. At every $`\eta s\le|t|\le N^3`$, at least half the primes satisfy $`|r_p(z)|\ge\kappa s`$. In fact $`z\ge2\kappa s`$, and the primes with smaller residues divide one of at most $`2\kappa s+1`$ positive integers in that window. The counting bound in Section 1 suffices.

Let $`i`$ be the greatest index for which at least half the primes satisfy $`|r_p(z)|\ge\kappa s_i`$. If $`i=J`$, (5) bounds the modulus by $`\exp(-c_3 s_J)\le N^{-4}`$ by (3) and a sufficiently large choice of $`B`$.

If $`i\lt J`$, then $`z\in\mathcal B(s_{i+1})`$. By (5) and (3) the modulus is at most $`\exp(-c_4(i+1)s)`$. By (2) the measure of the corresponding frequencies $`t`$ is at most

```math
 16\pi s\exp(C_2(i+1)D).
```

All displayed $`c_j>0`$ and $`C_2`$ are independent of $`A,B`$. Choose $`A`$ sufficiently large that $`c_4 A>C_2+1`$. Summing the geometric series yields

```math
 \int_{\eta s\le |t|\le N^3}|\psi(t)|\,dt
 \ll N^{-1}+s e^{-D}=o(1).
```

For the tent $`g(y)=\max(0,1-2|y+1/2|)`$, Fourier inversion now gives

```math
 \mathbb E g(N(X-1))=\mathbb E g(N(Z-1))+O(1/N),
 \qquad Z\sim{\cal N}(1,\sigma^2).
```

As in the [weighted test](frequency-count.md#a-weighted-frequency-test), (4) has integral $`O(1)`$, the normal tail is negligible, and the tent transform beyond $`N^3`$ contributes $`O(N^{-2})`$ after normalization. The normal main term is $`\asymp\sqrt s/N`$, giving positive probability in the desired open interval.

## 4. Assembling the estimate

For $`\Delta(A)>0`$ use the compression and $`x=\max(x_0,\log(1/\Delta(A)))`$ of the [composite estimate](frequency-count.md#consequences-for-the-question). We have already accounted for $`O(x)`$ of the mass except for primes satisfying $`m_p/p>(\log p)/x`$. Those below $`x^{7/4}`$ cost at most $`x^{7/4}=o(D^2)`$, since each contributes less than 1. All the others have $`m_p/p\ge1/s`$. By Sections 1–3 there are fewer than $`C_0 A D^2`$ of them, since every compressed subsum lifts and a closer subsum is forbidden. Thus

```math
 M(A)\ll (x/\log x)^2.
```

For $`M(A)>K`$ large this forces $`x\gg\sqrt K\log K`$, first using $`x\gg\sqrt K`$ to bound $`\log x`$ below. This proves (1). The remaining interval between this exponent and the linear exponent in the original question is substantial.
