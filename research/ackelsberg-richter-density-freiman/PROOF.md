# Freiman’s theorem for natural density

## The question and the two conventions

In [Question 16.10, page 114](https://arxiv.org/pdf/2604.12864v1#page=114), Ethan Ackelsberg and Florian K. Richter ask for a density version of Freiman’s theorem. Let $`A\subseteq\mathbb N=\{1,2,\ldots\}`$ have natural density $`0\lt\alpha\lt1`$, with $`d(A+A)\le K\alpha\lt1`$ and $`K\ge1`$. Must **all** of $`A`$ lie in a Bohr set of dimension bounded in terms of $`K`$ and density at most $`C(K)\alpha`$?

Write $`\mathbb T=\mathbb R/\mathbb Z`$ and let $`\|t\|`$ be the distance to the nearest integer. We count dimension by the number of frequency conditions. Put

```math
 B(\theta;\rho)=\{n\in\mathbb N:\ \|n\theta_i\|\le\rho_i\text{ for }1\le i\le s\}.
```

The source uses arbitrary intervals for one frequency in [Section 5.2](https://arxiv.org/pdf/2604.12864v1#page=19) and does not specify widths for several frequencies in Question 16.10. The distinction changes the answer.

**Theorem.** It suffices to assume $`\underline d(A+A)\le K\alpha`$, with lower natural density on the left. The conclusions hold for either strict or weak inequalities in the definition of a Bohr set.

1. **Separate widths.** There is a centered $`B(\theta;\rho)`$ containing $`A`$, with $`s\ll_K1`$ and $`d(B)\ll_K\alpha`$. One can take $`s=O(K^4\log(2K))`$ and $`d(B)\le\exp(O(K^4\log^2(2K)))\alpha`$.
2. **One radius.** One can take every radius equal to $`1/8`$ and $`s\ll_K\log(2/\alpha)`$, still with $`d(B)\ll_K\alpha`$. The logarithmic order is necessary in the worst case, even at $`K=1`$ for centered sets and at $`K=3/2`$ if integer translates are allowed. The lower bounds let the radius depend on $`A`$.
3. **Integer translates below the threshold.** For $`K\lt3/2`$, one translate of a one-frequency Bohr set suffices, of density at most $`K\alpha`$.

An integer translate means imposing $`\|(n-t)\theta_i\|\le\rho`$ with the same integer $`t`$ in every condition. We discuss independently positioned intervals at the end.

Every finite intersection of these conditions has natural density. Indeed, describe each condition by an arc in one coordinate. A rational frequency visits a finite set, on which the arc indicator agrees with a continuous function taking values in $`[0,1]`$. For an irrational frequency one can sandwich the indicator between continuous functions with arbitrarily small mean difference by one-dimensional equidistribution. Products of continuous functions along the orbit have convergent averages by trigonometric approximation and the geometric sum formula, even with relations among frequencies. The error for a product is bounded by the sum of the coordinate errors.

## 1. Short characters on long prefixes

Choose integers $`N\to\infty`$ along which $`|(A+A)\cap[2N]|\le (K\alpha+o(1))2N`$, where $`[N]=\{1,\ldots,N\}`$. Rounding an endpoint to the nearest even integer costs at most one point. Set $`E_N=\{0\}\cup(A\cap[N])`$. For large $`N`$,

```math
 |E_N|=(\alpha+o(1))N,\qquad
 |E_N+E_N|\le |(A+A)\cap[2N]|+|E_N|\le 4K|E_N|.
```

Apply [Green–Ruzsa, Theorem 1.1](https://arxiv.org/pdf/math/0505198#page=2) in $`\mathbb Z`$. The finite subgroup is trivial. After deleting singleton directions there is a progression

```math
 E_N\subseteq b+\left\{\sum_{j=1}^r m_jv_j : 0\le m_j\lt L_j,\ m_j\in\mathbb Z\right\},
 \qquad \prod_{j=1}^r L_j\le F(K)|E_N|,
```

where $`r=O(K^4\log(2K))`$ and $`F(K)=\exp(O(K^4\log^2(2K)))`$. Pass to a subsequence with fixed $`r\ge1`$. Subtracting a representation of zero represents **every** $`a\in E_N`$ as $`\sum_j m_jv_j`$ with $`|m_j|\lt L_j`$.

Choose a prime $`N\lt p\lt 2N`$. Some step is nonzero modulo $`p`$, since $`E_N`$ contains distinct residues. Write $`D=\mathrm{diag}(L_1,\ldots,L_r)`$, $`v=(v_1,\ldots,v_r)`$. The lattice

```math
 \Lambda_N=D\left(\mathbb Z^r+\mathbb Z\,v/p\right)
 \quad\text{has}\quad
 \det\Lambda_N=\frac{\prod_j L_j}{p}\le 2F(K)\alpha .
```

Indeed, adjoining $`v/p`$ enlarges $`\mathbb Z^r`$ by index $`p`$. By Minkowski’s second theorem for the unit $`\ell^1`$ ball of volume $`2^r/r!`$, there are independent vectors $`w_{i,N}=D(z_i+k_i v/p)`$, with $`z_i\in\mathbb Z^r`$ and $`k_i\in\mathbb Z`$, whose lengths $`\lambda_{i,N}=\|w_{i,N}\|_1`$ satisfy

```math
 \prod_{i=1}^r\lambda_{i,N}\le r!\det\Lambda_N .
```

Here and below the finite data depend on $`N`$. For $`\theta_{i,N}=k_i/p\bmod1`$ the representations above give

```math
 \|a\theta_{i,N}\|\le\lambda_{i,N}\qquad(a\in E_N).
```

Keep the vectors of length at most $`\tau=1/(128r)`$. Pass to a subsequence with a fixed number $`s`$ retained, indexing these first. Each retained $`k_i`$ is nonzero modulo $`p`$, since nonzero vectors of $`D\mathbb Z^r`$ have length at least one. Multiplication by $`k_i`$ is injective on $`E_N`$ modulo $`p`$, so $`|E_N|\le 2p\lambda_{i,N}+1`$. After another subsequence we have limits

```math
 \theta_{i,N}\to\theta_i,\qquad
 \lambda_{i,N}\to\lambda_i\in[\alpha/4,\tau],\qquad
 \prod_{i=1}^s\lambda_i\le 2r! F(K)\tau^{-(r-s)}\alpha .
```

In particular $`\|a\theta_i\|\le\lambda_i`$ for each fixed $`a\in A`$ because it belongs to every sufficiently long prefix. An empty family gives all of $`\mathbb N`$ and satisfies the product estimate with empty product one.

## 2. Why a short relation cannot appear in the limit

We claim that there is no nonzero $`h\in\mathbb Z^s`$ with

```math
 \sum_i |h_i|\lambda_i\le 1/32
 \quad\text{and}\quad \sum_i h_i\theta_i=0\ \text{in }\mathbb T .
```

Otherwise the vector $`\sum_i h_iw_{i,N}`$ is nonzero by independence and has length below $`1/16`$ for large $`N`$. Its associated frequency is nonzero, since a zero frequency puts the vector in $`D\mathbb Z^r`$. Thus

```math
 \delta_N=\left\|\sum_i h_i\theta_{i,N}\right\|
 \ge 1/p\gt1/(2N),\qquad \delta_N\longrightarrow0 .
```

Every $`a\in E_N`$ satisfies $`\|a\delta_N\|\lt1/16`$. But the interval

```math
 \left[\frac1{5\delta_N},\frac2{5\delta_N}\right]
```

lies inside $`[1,N]`$ for large $`N`$ and contains $`(\alpha+o(1))/(5\delta_N)`$ elements of $`A`$ by subtraction of the two prefix counts. Each of these has $`\|a\delta_N\|\ge1/5`$. This contradiction proves the claim. It is here that the existence of the input density controls a relation which could otherwise appear only after taking limits.

## 3. Bounding the actual density

We bound even the box with widths $`2\lambda_i`$. Put $`M_i=\lfloor1/(32r\lambda_i)\rfloor\ge4`$ and use the nonnegative Fejér kernel

```math
 F_M(t)=\frac1M\left|\sum_{j=0}^{M-1}e^{2\pi ijt}\right|^2 .
```

Its constant coefficient is one and its other frequencies have absolute value below $`M`$. Consequently the mean of $`\prod_i F_{M_i}(n\theta_i)`$ over positive integers is **exactly one**. Indeed each nonconstant multi-index in the expansion has $`\sum_i |h_i|\lambda_i\le s/(32r)\le1/32`$ and hence nonzero frequency by Section 2.

For $`\|t\|\le2\lambda_i`$ we have $`M_i\|t\|\le 1/16`$. The sine quotient for the geometric sum gives $`F_{M_i}(t)\ge4M_i/\pi^2`$ by $`\sin(\pi u)\ge 2u`$ on $`[0,1/2]`$ and $`\sin(\pi u)\le\pi u`$ for $`u\ge0`$, with the value at zero taken by continuity. Hence

```math
 \begin{aligned}
 d(B(\theta;2\lambda))
 &\le \prod_{i=1}^s\frac{\pi^2}{4M_i}\\[2pt]
 &\le (16\pi^2 r)^s\prod_{i=1}^s\lambda_i\\[2pt]
 &\le 2r!F(K)(16\pi^2r)^s(128r)^{r-s}\alpha .
 \end{aligned}
```

This proves part 1, including the indicated dependence on $`K`$. The argument bounds density on the actual orbit, so it does not require rational independence.

## 4. Passing to a common radius

For each $`i`$ choose an integer $`m_i\ge0`$ with $`\lambda_i\lt 2^{-m_i}/8\le2\lambda_i`$. The conditions

```math
 \|2^j n\theta_i\|\le 1/8 \qquad (0\le j\le m_i)
```

are equivalent to $`\|n\theta_i\|\le2^{-m_i}/8`$. Indeed, doubling a representative in $`[-1/8,1/8]`$ never wraps past a half integer. The same argument works with strict inequalities. The resulting intersection contains all of $`A`$ and lies inside the box just bounded. Since $`\lambda_i\ge\alpha/4`$, the number of conditions is $`O_K(\log(2/\alpha))`$.

## 5. The obstructions and the sharp threshold

Any rank $`s`$ common-radius set of radius $`\rho\ge1/(2p)`$ has density at least $`(2p+1)^{-s}`$, for each positive integer $`p`$. Partition each circle into $`2p+1`$ equal half-open intervals. Among the first $`N`$ orbit points, some cell contains at least $`N/(2p+1)^s`$. Subtract the least index there from the others to get distinct positive indices up to $`N`$ satisfying the strict conditions. Integer translation preserves density.

Fix an arbitrary allowed density factor $`C\ge1`$ and an integer $`p\gt\max(2C,4)`$. Let $`Q`$ grow. Consider

```math
 A_Q=\{Qm:m\ge1,\ m\equiv0\text{ or }1\pmod p\}.
```

Its density is $`\alpha=2/(pQ)`$ and $`A_Q+A_Q`$ has density $`3/(pQ)`$, since the quotients cover the three output classes up to finitely many initial exceptions.

Suppose a translate of a common-radius set contains $`A_Q`$ and has density at most $`C\alpha`$. If $`\rho\lt1/(2p)`$, each frequency $`\theta`$ satisfies $`\|kpQ\theta\|\le2\rho`$ for all integers $`k`$, by taking differences within a class. A circle element whose multiples all have norm below $`1/4`$ is zero. Indeed, for any nonzero norm below $`1/4`$, take the first multiple reaching $`1/4`$ before any wrap. Thus $`pQ\theta=0`$ in $`\mathbb T`$. Comparing the two classes gives $`\|Q\theta\|\le2\rho\lt 1/p`$, hence $`Q\theta=0`$. The translate must then contain every multiple of $`Q`$, of density $`1/Q\gt C\alpha`$.

We conclude $`\rho\ge1/(2p)`$, so

```math
 s\ge\frac{\log(1/(C\alpha))}{\log(2p+1)} .
```

This proves logarithmic necessity for translates at doubling $`3/2`$. For centered sets, take just the class $`m\equiv1\pmod p`$. The input and sum densities both equal $`1/(pQ)`$. Call this one-class set $`A'_Q`$. The same small-radius argument applies, now using $`Q\in A'_Q`$ and centering to get $`\|Q\theta\|\le\rho`$. This proves necessity already at doubling one.

Finally, if $`K\lt3/2`$, then $`\underline d(A+A)\lt2\alpha`$. By [Kneser’s theorem for the integers, in the formulation of Theorem 1.3](https://arxiv.org/pdf/2604.12864v1#page=4), there is $`h\ge1`$ such that for the number $`u`$ of residue classes modulo $`h`$ met by $`A`$,

```math
 (2u-1)/h=d(A+A)\le K\alpha\le Ku/h .
```

Here $`A+h\mathbb N`$ eventually fills exactly those $`u`$ classes. Thus $`u=1`$ and the containing class has density $`1/h\le K\alpha`$. It is an integer translate of the one-frequency set with frequency $`1/h`$ and radius $`1/(2h)`$. This proves part 3.

## 6. Independently positioned intervals

If each frequency may use an arbitrary arc, part 1 already gives containment. Even if all the arcs must have the same length, a centered arc $`[-w,w]`$ with $`0\lt w\lt1/8`$ is the intersection of the two arcs $`[-w,1/4-w]`$ and $`[w-1/4,w]`$ on the circle. Thus two conditions on the same coordinate suffice per retained frequency, using $`w=2\lambda_i`$. Strict endpoints work as well. Independent positioning is essential here. The integer translates in part 2 move every arc by the same orbit shift.
