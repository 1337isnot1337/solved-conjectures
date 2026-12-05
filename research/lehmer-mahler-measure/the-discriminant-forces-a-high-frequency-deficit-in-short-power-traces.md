# The discriminant forces a high-frequency deficit in short power traces

Let $`P`$ be a monic irreducible integer polynomial of degree $`N\ge64`$ and positive logarithmic Mahler measure $`h`$. Assume it is reduced, meaning distinct roots have nontorsion ratio. This includes every Salem minimal polynomial and suffices for the full Lehmer gap by the measure-preserving product over torsion-ratio classes. Write
```math
 D=\frac{\log|\mathop{\mathrm{disc}}(P)|}{2N},\qquad
 w_i=\frac{z_i}{\max(1,|z_i|)^2}
```
for its discriminant parameter and its roots reflected into the closed unit disk. For positive integers $`\ell`$ define
```math
 Y_\ell=\frac1{2N}\left(\sum_i |w_i|^{2\ell}
                              -\left|\sum_i w_i^\ell\right|^2\right).
```
The first term in parentheses is the expected squared trace after independently randomizing the phases at those same radii. The formula is computable from the actual conjugates. In particular for a Salem number $`\lambda`$ the trace being squared is exactly $`\mathop{\mathrm{Tr}}(\lambda^\ell)-\lambda^\ell+\lambda^{-\ell}`$. [Measure-preserving reduction](exact-mahler-measures-under-repeated-dyadic-substitution.md).

For $`K\ge1`$ and a set $`S`$ of frequency indices, put
```math
 T_K(S)=\frac1K\sum_{m=1}^K
           \sum_{\substack{1\le j\le16N\\ mj\notin S}}
             \frac{e^{-j/(4N)}}{j}\,Y_{mj}.
```
For **every** such polynomial, with no restriction on signature or Galois group,
```math
 Kh\le D/2,\quad |S|\le\frac{KD^2}{8\pi^2}
          \quad\Longrightarrow\quad T_K(S)\ge D/4.                    \tag{1}
```
The excluded frequencies can be chosen after seeing the roots. At $`K=\lfloor D/(2h)\rfloor`$ a sequence approaching measure one must therefore carry a positive deficit outside any $`o(D^3/h)`$ chosen frequencies. All frequencies used are at most $`16NK`$.

For one fixed $`h_0>0`$, it would suffice to prove that every sufficiently large reduced input with $`0<h<h_0`$ admits $`K\le A D`$ and an allowed $`S`$ with $`T_K(S)< D/4`$. Then $`h>1/(2A)`$ by (1), and bounded degrees give a gap separately. This crossing estimate remains open near measure one. At the ceiling given by the plastic number it fails: an infinite Salem family below that ceiling retains the deficit for times superlinear in $`D`$. [Persistence in the Coxeter family](long-discriminant-deficits-below-the-plastic-number.md).

## The power-order discriminant at the original radii

The powers $`z_i^m`$ remain distinct. Consequently $`\mathbb Q(z_1^m)=\mathbb Q(z_1)`$ and $`\mathbb Z[z_1^m]\subseteq\mathbb Z[z_1]`$ are full orders. Their discriminants differ by the square of a positive integer index. In particular
```math
 ND\le\sum_{i\lt j}\log|z_i^m-z_j^m|.
```
The discriminant of the polynomial also dominates the field discriminant in absolute value. Minkowski gives $`D\ge\log(N^N/N!)/N+\tfrac12\log(\pi/4)>3/4`$ for $`N\ge64`$, using $`\log(N!)\le N\log N-N+1+\log N`$. [Minkowski's discriminant bound](https://people.math.harvard.edu/~elkies/M229.19/disc.pdf#page=1).

For nonzero roots write $`a=\log|z_i|`$, $`b=\log|z_j|`$, and let $`x`$ be $`m`$ times their angular difference. The modulus of their powered difference is $`e^{m\max(a,b)}|1-Ae^{ix}|`$, where $`A=e^{-m|a-b|}`$. Put $`B=e^{-m(|a|+|b|)}\le A`$. For $`0<B\le A\le1`$ the quotient $`|1-Ae^{ix}|/|1-Be^{ix}|`$ is at most $`(1+A)/(1+B)\le\sqrt{A/B}`$. The first inequality follows by comparing the squared ratio as a function of $`\cos x`$, and the second by comparing $`(1+t)/\sqrt t`$ at $`A,B`$. The identical-kernel case can be canceled first. We obtain
```math
 \log|z_i^m-z_j^m|
 \le m(a^++b^+)+\log|1-(w_i\overline{w_j})^m|.
```
Summing gives the deterministic inequality
```math
 V_m:=\frac1N\sum_{i\lt j}\log|1-(w_i\overline{w_j})^m|
      \ \ge\ D-(1-1/N)mh.                                             \tag{2}
```
For $`Kh\le D/2`$, every $`V_m`$ with $`1\le m\le K`$ is at least $`D/2`$.

## Exact radial energy and the normalized discriminant of Salem powers

For a Salem number there is equality in the pairwise reflection step at every power. There is only one strictly positive and one strictly negative logarithmic radius. Thus for each distinct pair $`|a-b|=|a|+|b|`$ and $`\max(a,b)=a^++b^+`$. Write $`P_m`$ for the minimal polynomial of $`\lambda^m`$ and $`I_m=[\mathbb Z[\lambda]:\mathbb Z[\lambda^m]]`$. The native energy before harmonic smoothing is exactly
```math
 V_m+(1-1/N)mh
   =D+\frac{\log I_m}{N}
   =\frac12\log N-\frac12\log\delta_{P_m},
 \qquad \delta_{P_m}=\frac{N}{|\mathop{\mathrm{disc}}P_m|^{1/N}}.
```
In particular an initial run of large reflected energies cannot approach the maximal discriminant scale along a sequence $`h\to0`$. For every choice of integers $`K\ge1`$ with $`Kh\to0`$, let $`G(x)=x^{-1/3}\log(1/x)`$. Uniformly for $`1\le m\le K`$,
```math
 D\ \le\ V_m+(1-1/N)mh
 \ \le\frac12\log N-
       \left(\frac{2^{1/3}}6-o(1)\right)G(Kh).
```
Indeed Matveev's discriminant bound in its inverted form gives $`\log\delta_{P_m}\ge(2^{1/3}/3-o(1))G(mh)`$. Each power is still reduced of the same degree and $`G`$ is decreasing near zero. Uniformity follows by choosing a violating power on any violating subsequence. This upper bound concerns the exact Vandermonde energy. Smoothing the logarithm can increase it near collisions. [Inversion of Matveev's theorem](frobenius-and-cyclotomic-padding-in-an-integral-moment-certificate.md#counting-the-primes-in-the-torsion-orders).

This gives a measurable restriction on the remaining crossing question. Fix any constant $`B>0`$. It suffices to establish the short-time crossing after (1) for reduced inputs with $`\delta_P>B`$ and $`0<h<h_0`$, for some fixed $`h_0>0`$. The same discriminant theorem excludes every omitted input from any sequence with $`h\to0`$, in every signature. On the progression $`30\mid H`$ the explicit family with long deficits instead has $`\delta_{P_H}\to\vartheta^{-2}<1`$, where $`\vartheta`$ is the plastic number. Taking $`B=1`$ already excludes that family eventually. A five-term family with limiting normalized discriminant greater than one also retains its deficit on superlinear time scales at a positive limiting logarithmic measure. A uniform estimate as the measure approaches one and the normalized discriminant diverges remains open. [Five-term obstruction](long-power-trace-deficits-with-normalized-discriminant-above-one.md). [Discriminant asymptotic of the Coxeter family](the-natural-density-of-a-compact-discriminant-test-for-short-salem-geodesics.md#the-discriminant-time-scale-in-an-actual-infinite-salem-family). [Exact order indices, derivative resultants and numerical energy checks](verify_power_discriminant_deficit.gp).

## Keeping only finitely many harmonic terms

Take $`\rho=e^{-1/(4N)}`$. On the closed disk $`|1-u|\le\rho^{-1/2}|1-\rho u|`$, because the difference of the squared expressions after multiplication by $`\rho`$ is $`(1-\rho)(1-\rho|u|^2)\ge0`$. Replacing each kernel in $`V_m`$ by the one at radius $`\rho`$ decreases its normalized sum by at most $`1/16`$. The uniformly convergent logarithmic series for the resulting sum is
```math
                 \sum_{j\ge1}\frac{\rho^j}{j}Y_{mj}.
```
Indeed the off-diagonal terms of the squared sum defining $`Y_{mj}`$ count each pair twice with its real part. Since $`Y_\ell\le1/2`$, the part with $`j>16N`$ is at most $`\tfrac12\int_{16N}^\infty e^{-x/(4N)}\,dx/x\le e^{-4}/8`$. Thus $`T_K(\varnothing)\ge D/2-1/16-e^{-4}/8\ge2D/5`$ in the stated range.

The combined weight of a frequency $`\ell`$ in this finite series is bounded by
```math
 b_\ell=\frac1K\sum_{\substack{m\le K\\m\mid\ell}}\frac m\ell,
 \qquad
 \sum_{\ell\ge1}b_\ell^2
  = \frac{\zeta(2)}{K^2}\sum_{m,n\le K}\frac{\gcd(m,n)^2}{mn}
  \le\frac{\pi^2}{2K}.                                                  \tag{3}
```
For the identity, sum over multiples of the least common multiple. For the inequality put $`m=ga,n=gb`$ with $`a,b`$ coprime. There are at most $`K/\max(a,b)`$ common multipliers. The sum of $`1/(ab\max(a,b))`$ over coprime ordered pairs is exactly three. Without the coprimality restriction the sum is $`2\sum H_b/b^2-\zeta(3)=3\zeta(3)`$, where $`H_b`$ is the harmonic number. Grouping by the gcd supplies the factor $`\zeta(3)`$. [Euler's harmonic sum](https://arxiv.org/pdf/1602.03198#page=2). [GCD kernels for dilated functions](https://www.impan.pl/shop/publication/transaction/download/product/82044#page=9).

Erasing $`s`$ frequencies loses at most $`\tfrac12\sum_{\ell\in S}b_\ell\le \frac{\pi}{2\sqrt2}\sqrt{s/K}`$, regardless of the signs of the erased terms. Under (1) this is at most $`D/8`$, and $`2D/5-D/8>D/4`$.

Under independent Haar phases, at the same fixed radii, every $`Y_\ell`$ has mean zero. Distinct positive frequencies are orthogonal in mean square: expand in unordered pairs using the cosine of the phase difference. Distinct pairs have covariance zero even with one shared index. For any fixed retained subset the variance of the weighted sum is at most $`(N-1)/(4N)`$ times the squared coefficient norm, hence at most $`\pi^2/(8K)`$. This supplies a comparison of the arithmetic deficit and the volume of the exceptional set in the independent-phase model. It does not impose independence on conjugates. The compact Salem estimate instead takes the density along the actual powers of each input. [Rotation-density bound](the-natural-density-of-a-compact-discriminant-test-for-short-salem-geodesics.md).

For each fixed reduced polynomial the test $`T_K(\varnothing)`$ does eventually tend to zero. Its inner sum has just $`16N`$ terms. For each pair and each $`j`$, the Cesàro average of $`(w_i\overline{w_j})^{mj}`$ tends to zero, by damping inside the disk and by the nontorsion ratio for distinct roots on the boundary. This proves finiteness of the first crossing for each input. The gap requires a uniform bound at the discriminant time scale.
