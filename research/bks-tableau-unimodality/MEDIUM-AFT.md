# Between five and 26 cells off the longest line

**Proposed computer-assisted theorem towards [Billey–Konvalinka–Swanson 8.1](https://arxiv.org/pdf/1905.00975#page=24).** Let $`\lambda=(L,\nu)`$ be a straight shape of size $`n`$ whose first row is at least as long as its first column, and let $`m=|\nu|`$. If

```math
 m\in\{5,6\},\ n\ge600\qquad\text{or}\qquad 7\le m\le26,\ n\ge300,
```

then the shifted coefficients satisfy $`f_{k-1}\le f_k`$ for every $`1\le k\le\lfloor D/2\rfloor`$.

The proof compares the differences with the derivative of a cardinal B-spline, as in [the argument for fixed $`\nu`$](FIXED.md), but with explicit errors. The remaining sizes are covered by [exact expansion](FINITE.md).

## Setup

[First-row cancellation](PROOF.md) gives

```math
 F(q)=\frac{\prod_{i=1}^m(1-q^{a_i})}{\prod_{h\in\nu}(1-q^h)},\qquad a_i=L+i-\nu_i .
```

Let $`H`$ be the multiset of hooks of $`\nu`$ with one 1 removed, so $`|H|=m-1`$. The hooks of $`\nu`$ in increasing order are termwise at most $`1,\ldots,m`$. Hence those of $`H`$ are at most $`2,\ldots,m`$. The mean of the $`a_i`$ is

```math
 N=n-\frac{m+1}2,
```

independent of $`\nu`$. With $`d_i=a_i-N=i-\nu_i-(m-1)/2`$ and the sum $`C`$ of contents of $`\nu`$ we have $`\sum d_i=0`$ and

```math
 \sum_id_i^2=\frac{m(m+1)(2m+1)}6+2C-m-\frac{m(m-1)^2}4\le\mathcal V,\qquad
 |d_i|\le\Delta=\tfrac32(m-1),
```

where $`\mathcal V`$ is the value for $`C=m(m-1)/2`$.

Put $`y=(D+1)/2-k\ge1/2`$ and $`\eta=y/N`$. We have $`D+1=mN-\sum_{h\in H}h`$. Since $`q^{-D/2}F(q)`$ is $`\prod\sinh(a_i\tau/2)/\prod\sinh(h\tau/2)`$ at $`q=e^{-\tau}`$, Cauchy's formula with $`\tau=\sigma/N`$ gives

```math
 \frac{2\pi\prod_{h\in H}h}{N^{m-2}}(f_k-f_{k-1})
 =\frac1{\mathrm i}\int\sigma\left(\frac2\sigma\right)^m
 \frac{\prod_i\sinh(a_i\tau/2)}{\prod_{h\in H}S(h\tau/2)}\,e^{-\sigma\eta}\,d\sigma,
 \qquad S(x)=\frac{\sinh x}x,
 \tag{A1}
```

along any path from $`-\pi\mathrm iN`$ to $`\pi\mathrm iN`$ with ends moved by the same real amount, since the integrand is entire and periodic up to that translation. We use paths symmetric under conjugation.

Let $`M_m`$ be the density of the sum of $`m`$ independent uniform variables on $`[-\frac12,\frac12]`$. Then

```math
 2\pi g(\eta)=\frac1{\mathrm i}\int_{s-\mathrm i\infty}^{s+\mathrm i\infty}\sigma S(\sigma/2)^me^{-\sigma\eta}\,d\sigma,
 \qquad g=-M_m'.
 \tag{A2}
```

This is (A1) with every $`a_i`$ replaced by $`N`$ and every $`S(h\tau/2)`$ by one. So we need an upper bound for the difference of the integrals that is less than $`2\pi g(\eta)`$.

## The beginning of the sequence

Let $`s_1`$ satisfy

```math
 m\,e^{1-s_1+s_1(m+6)/(2N)}\left(1+\frac{\mathcal Vs_1^2}{mN^2}\cdot\frac{e^x-1-x}{x^2}\right)\le1,
 \qquad x=\frac{s_1\Delta}N .
 \tag{A3}
```

Then $`f_{k-1}\le f_k`$ whenever $`k\le D_H(v)`$ for $`v=s_1/N`$, where $`D_H(v)=\sum_{h\in H}h/(e^{vh}-1)`$. Indeed $`H`$ contains 1 or contains both 2 and 3, so [the growth lemma (L2)](LONG-LINE.md) applies to $`P_j=[q^j]\prod_{h\in H}(1-q^h)^{-1}`$ and gives $`P_{j-b}\le e^{-v(b-R)}P_j`$ for $`j\le D_H(v)`$. Since $`x\le e^x-1`$ we have $`D_H(v)\le(m-1)/v`$. With $`\sum_{h\in H}h\le(m-1)(m+2)/2`$ and the value $`R=2+(\sum_{h\in H}h+D_H(v))/(m-1)`$ from that lemma, $`vR\le1+v(m+6)/2`$. Since $`(e^u-1-u)/u^2`$ increases and $`\sum d_i=0`$,

```math
 \sum_ie^{-v(a_i-R)}\le e^{vR-s_1}\sum_ie^{-s_1d_i/N}\le1 .
```

Let $`T_b`$ be the sum of $`P_{k-a_I}`$ over $`b`$-element sets $`I`$ of indices, with $`a_I=\sum_{i\in I}a_i`$. Adding an index gives $`(b+1)T_{b+1}\le T_b`$. So $`f_k-f_{k-1}=T_0-T_1+T_2-\cdots\ge0`$.

As $`x/(e^x-1)\ge1-x/2`$, we have $`D_H(v)\ge(m-1)N/s_1-\frac12\sum_{h\in H}h`$. Thus all remaining $`k`$ have

```math
 \eta\le\eta_1=\frac m2-\frac{m-1}{s_1}.
```

The left side of (A3) decreases in $`N`$, so $`s_1`$ and $`\eta_1`$ for the smallest $`N`$ serve all larger ones.

## Error on the inner arc

Let $`\sigma=s+\mathrm i\omega`$, $`T=|\sigma|/(2N)`$. Write $`x=\sinh(\sigma/2)`$, $`c=\cosh(\sigma/2)`$ and $`\varepsilon_i=d_i\sigma/(2N)`$. Then $`\sum\varepsilon_i=0`$, $`\sum|\varepsilon_i|^2\le\mathcal VT^2`$ and

```math
 \prod_i\sinh(a_i\tau/2)=\prod_i\cosh\varepsilon_i\cdot\sum_{j=0}^m e_j\,x^{m-j}c^j,
```

where $`e_j`$ are the elementary symmetric functions of the $`\tanh\varepsilon_i`$. Comparing Taylor coefficients in absolute value, with $`\delta=\Delta T\lt\pi/2`$ and $`\rho=\tan\delta/\delta`$,

```math
\begin{gathered}
 \left|\prod\cosh\varepsilon_i\right|\le\kappa=e^{\mathcal VT^2/2},\qquad
 \left|\prod\cosh\varepsilon_i-1\right|\le\kappa-1,\\
 \left|\sum\tanh\varepsilon_i\right|\le p_1=\mathcal VT^2\,\frac{\tan\delta-\delta}{\delta^2},\qquad
 \left|\sum\tanh^j\varepsilon_i\right|\le p_j=\mathcal VT^2\rho^2(\delta\rho)^{j-2}\quad(j\ge2).
\end{gathered}
```

By Newton's identities $`|e_j|\le E_j`$, where $`\sum E_jz^j=\exp(\sum_{j\ge1}p_jz^j/j)`$. Each $`p_j/T^j`$ is a power series in $`T`$ with nonnegative coefficients. Hence $`E_j/T^j`$ increases with $`T`$, and on a range of $`T`$ the products $`E_j(NT)^{-j}`$ below are largest at its upper end. For the denominators $`|1/S(w)|\le|w|/\sin|w|`$ and $`|1/S(w)-1|\le|w|/\sin|w|-1`$ for $`|w|\lt\pi`$, again by coefficients. With $`Q=\prod_{h=2}^mhT/\sin(hT)`$ the two integrands in (A1), (A2) differ by at most

```math
 |\sigma|e^{-s\eta}\left[Q\Big((\kappa-1)Y^m+\kappa\sum_{j=1}^mE_j(NT)^{-j}Y^{m-j}|c|^j\Big)+(Q-1)Y^m\right],
 \qquad Y=\left|\frac{2\sinh(\sigma/2)}\sigma\right| .
 \tag{A4}
```

Every term decreases in $`N`$ for fixed $`\sigma`$. We use (A4) for $`|\omega|\le\Omega=\theta_0N`$ with

```math
 \theta_0=2\min\left(\frac\pi{2m},\frac{0.9}\Delta\right).
```

If $`s=0`$ the integrands are combined with their conjugates. This replaces $`|\sigma|e^{-s\eta}`$ by $`\omega|\sin\omega\eta|\le\omega^2\eta`$.

## The other parts of the path

Fix $`s_*\gt0`$. For $`s\ge s_*`$ use the vertical line at $`s`$. For $`s=0`$ go from 0 to $`\mathrm i\Omega`$, then to $`s_*+\mathrm i\Omega`$ and up from there, and symmetrically below. Let $`Q_0`$ be the value of $`Q`$ at the end of the inner arc.

* On the horizontal pieces, and on vertical pieces that are inner for a larger $`N`$ but not for the smallest one, both integrands are at most $`|\sigma|(2/|\sigma|)^m\prod_i\cosh(a_it/2)`$ with $`t=\mathrm{Re}\,\sigma/N`$, times $`Q_0`$ and one respectively. On the latter pieces for $`s=0`$ use the extra factor $`\omega\eta`$.
* The integral (A2) beyond $`\Omega`$ is at most $`2^{m+1}\cosh(s/2)^m\Omega^{2-m}/(m-2)`$.
* For $`\theta=\omega/N\in[\theta_0,\pi]`$ the integral (A1) is at most

```math
 4N\prod_i\cosh\frac{a_it}2\int_{\theta_0}^\pi\prod_{h\in H}
 \frac h{\left((hs/2)^2+N^2\sin^2(h\theta/2)\right)^{1/2}}\,d\theta,\qquad t=\frac sN .
 \tag{A5}
```

This uses $`|\sinh(x+\mathrm iy)|^2=\sinh^2x+\sin^2y`$. As $`\log\cosh`$ has second derivative at most one, the product of hyperbolic cosines is at most $`\cosh(s/2)^me^{\mathcal Vt^2/8}`$.

In the calculation we drop $`(hs/2)^2`$ in the two factors of (A5) where this matters least. After multiplication by $`N^2`$ the integrand is then pointwise nonincreasing in $`N`$. The bound stays finite since at most $`\lfloor m/2\rfloor\le m-3`$ hooks in $`H`$ are divisible by the same $`b\ge2`$ when $`m\ge5`$, so at each angle at least two sines are nonzero.

For $`s=0`$ we have $`\eta\ge1/(2N)`$, so an error $`\epsilon`$ costs at most $`2N\epsilon`$ relative to $`\eta`$. For (A5) the resulting bound $`2N\cdot4N\int\cdots`$ decreases in $`N`$ by the last remark. The same holds for the horizontal pieces and the tail by their powers of $`\Omega`$, as $`m\ge5`$. For $`s\ge s_*`$ one dropped term is enough, and the integral in (A5) may be taken at $`s_*`$. So the smallest $`N`$ gives a bound for all.

## Lower bounds for the spline

For $`0\lt a\lt b`$ the identity $`-M_m''(x)=2M_{m-2}(x)-M_{m-2}(x-1)-M_{m-2}(x+1)`$ and the monotonicity of the even function $`M_{m-2}`$ on the positive axis give a lower bound for $`g'`$ on $`[a,b]`$, hence for $`g(\eta)`$ and $`g(\eta)/\eta`$ by summation from zero. For $`\eta\gt0.3`$ we also use that $`M_m`$ is log-concave. So $`-M_m'/M_m`$ increases and on $`[a,b]`$

```math
 g\ge\frac{M_{m-1}(a-\frac12)-M_{m-1}(a+\frac12)}{M_m(a)}\,M_m(b).
```

The spline values come from the recurrence with positive terms

```math
 (r-1)M_r(x)=\left(\tfrac r2+x\right)M_{r-1}(x+\tfrac12)+\left(\tfrac r2-x\right)M_{r-1}(x-\tfrac12).
```

## Calculation

[The program](medium_aft.cpp) uses cells of length $`1/512`$ in $`\eta`$ on $`[0,\eta_1]`$ and in each cell the best of $`s=0`$ and $`s=s_*,s_*+\frac14,\ldots`$. It computes (A5) for every one of the 11,720 partitions $`\nu`$ and takes the maximum for each $`m`$, while the other errors are uniform in $`\nu`$. In (A5) the angle is divided at the zeros $`2\pi j/h`$ of all $`\sin(h\theta/2)`$ with $`2\le h\le m`$, with geometric refinement next to them. Between two zeros $`|\sin(h\theta/2)|`$ is concave, so its minimum on a cell is at an end. In a cell that may touch a zero the program uses the minimum zero.

All numbers are [intervals with outward rounding](ivl.h), as in [the calculation for the other tilts](LARGE-TILT.md).
