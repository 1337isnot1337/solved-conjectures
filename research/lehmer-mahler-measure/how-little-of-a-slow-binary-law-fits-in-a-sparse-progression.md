# How little of a slow binary law fits in a sparse progression

Let $`Q=\ln p`$, $`n=\lceil\log_2p\rceil`$, and let $`x\in\mathbb F_p^\times`$ have order at least $`\kappa n`$, with $`\kappa>0`$ fixed. Write $`W=\sum_{i<n}B_i x^i`$ for independent fair bits, $`E=-\ln\Pr(W=W')`$ for an independent copy $`W'`$, and $`h=E/n`$. Put
```math
 L_n=\ln(2n),\qquad J_n(E)=L_n^{-1}\min\{Q,\ E\ln(\mathrm e n L_n/E)\}.
```
Fix a positive integer $`r`$ and $`0<\epsilon<1`$. For every sufficiently large prime and every such mark with $`h\le h_0(r,\epsilon,\kappa)`$, every translated rank-at-most-$`r`$ progression $`\mathcal G`$ of parameter volume at most $`p^{1-\epsilon}`$ satisfies
```math
              \Pr(W\in\mathcal G)\le \exp[-c J_n(E)] .                \tag{1}
```
Here $`c>0`$ may depend on the fixed parameters. A progression is a translate of $`\sum_{j=1}^r[0,L_j-1]_{\mathbb Z}g_j`$, its parameter volume is $`\prod_j L_j`$, and repeated values are allowed. The directions, lengths and translate can be chosen after seeing the law. The every-prime rank lower bound gives $`E\gg_\kappa n(\ln\ln n/\ln n)^3`$, by conditioning on the complement of a dissociated set in the first $`\min(n,\mathop{\mathrm{ord}}_p x)`$ sites. In particular the exponent in (1) is at least $`c n(\ln\ln n/\ln n)^4`$. A union of $`K`$ such progressions carries mass at most $`K\exp[-cJ_n(E)]`$. [Every-prime rank lower bound](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width)

For the binary difference walk let $`F_n(z)=\prod_{i<n}\cos^2(\pi z x^i/p)`$, its squared Fourier transmission. Fix $`0<\gamma\le1`$. Uniformly over $`b\ne0`$, all translates $`a`$ and integers $`p^\gamma\le T\le p`$, at every mark with $`h`$ sufficiently small in terms of $`\gamma,\kappa`$ one has
```math
             \frac1T\sum_{j=0}^{T-1}F_n(a+bj)\le e^{-c_\gamma J_n(E)}.
                                                                         \tag{2}
```
Thus the fraction above transmission $`e^{-u}`$ in any such progression is at most $`\exp(u-c_\gamma J_n(E))`$. At $`T=p`$ its mean is the original collision probability $`e^{-E}`$. The loss between $`J_n(E)`$ and $`n`$ leaves the uniform fixed-power growth question open.

## One narrow orbit through every site

Suppose $`\delta=\Pr(W\in\mathcal G)>0`$ and write $`\ell=1+\ln(1/\delta)`$. It suffices to treat $`\ell\le c_0Q/L_n`$ with sufficiently small $`c_0=c_0(r,\epsilon)`$, since $`J_n(E)\le Q/L_n`$. We first recover the entire binary equality partition on a marked nontorsion algebraic unit of degree $`d\ll_{r,\epsilon}\ell`$.

Put $`\tau=\epsilon/(4r)`$ and $`T_0=\lfloor p^\tau\rfloor`$. Pigeonholing the $`p`$ simultaneous multiples of the progression directions in circle partitions of sizes $`\lceil 8rL_jp^\tau\rceil`$ gives a nonzero scalar $`b`$ putting $`b\mathcal G/p`$ inside an arc of radius $`p^{-\tau}/8`$. Write $`\theta_i=bx^i/p\bmod1`$. The translated Fejér kernel of order $`T_0`$ gives at least $`c\delta T_0`$ integers $`1\le k<T_0`$ with $`\prod_{i<n}|\cos(\pi k\theta_i)|\ge c\delta`$. Indeed the kernel's Fourier coefficients have modulus at most one, its mean is one, and its value throughout the centered arc is at least $`cT_0`$. Here $`\delta T_0\to\infty`$ uniformly. On averaging over these selected integers, $`\sum_{i<n}\mathbb E_k\|k\theta_i\|^2=O(\ell)`$. Set aside the $`O(\ell)`$ sites whose summand exceeds a small fixed constant.

For any $`v=\lceil C\ell\rceil`$ remaining sites, Jensen's inequality on the selected integers and $`\ln(1+\tfrac12\cos 2\pi y)\ge\ln(3/2)-C'\|y\|^2`$ give a mean above two for the Riesz product $`\prod_i(1+\tfrac12\cos(2\pi k\theta_i))`$ over all $`1\le k\le T_0`$. The empty Fourier choice contributes one and the coefficient sum is $`(3/2)^v`$. The geometric-series bound supplies a nonempty signed combination within $`D=(3/2)^v/T_0`$ of an integer. A maximal subset of the remaining sites with no such combination has size below $`v`$. By maximality every remaining site outside it lies within $`D`$ of a signed sum of its coordinates. [Fejér and Riesz estimates for a progression](what-a-concentrated-binary-endpoint-forces-at-the-same-prime.md#from-a-progression-to-approximate-relations-between-phases)

**Include all the sites set aside as additional coordinates in the simultaneous approximation.** There are still $`s=O(\ell)`$ coordinates. Pigeonholing in $`s`$ dimensions gives an integer $`1\le z\le\sqrt{T_0}`$ making each distance at most $`2T_0^{-1/(2s)}`$. For $`s=0`$ take $`z=1`$. At all other sites use the signed expressions. For sufficiently small $`c_0`$, throughout the original window one has
```math
  \max_{i\lt n}\|zb x^i/p\|
       \le 2s T_0^{-1/(2\max(1,s))}+\sqrt{T_0}D
       \le \exp(-c_1 Q/\ell).                                          \tag{3}
```
Indeed $`s\ll\ell\le c_0Q/L_n`$ absorbs $`\ln(2s)`$ when $`s>0`$, and $`zb`$ is nonzero modulo $`p`$.

Take $`K=\exp(c_1 Q/(2\ell))`$, decreasing $`c_1`$ and then $`c_0`$ so that $`n^8\le K<p`$. With $`m=\lceil3Q/\ln K\rceil=O(\ell)`$, the integer digit box through $`\lfloor K/(2m)\rfloor`$ on the first $`m`$ sites has more than $`p`$ words. Subtract two equal reductions and trim to find a modular relation of degree below $`m`$ and coefficient one-norm at most $`K`$, with nonzero end coefficients. Its shifts annihilate the centered integer sequence from (3), since each evaluation is a multiple of $`p`$ of magnitude at most $`p/2`$. Extend the sequence bilaterally over the rationals. Its primitive minimal recurrence polynomial $`D_0`$ has degree $`1\le j<m`$, vanishes at $`x`$ modulo $`p`$, and the Hankel determinant at the two ends gives
```math
        M(D_0)^{n-2j+1}\le p(\sqrt j/K)^j.                             \tag{4}
```
Since $`n\ln2\ge Q`$ and $`K\gg\sqrt j`$, this forces $`M(D_0)<2`$. Choose an irreducible factor $`P`$ marked at $`x`$, normalized monic. It is a unit polynomial, and its degree $`d\le j\ll\ell\ll n/\ln n`$ excludes a cyclotomic mark of order at least $`\kappa n`$ by the totient lower bound. For any width-$`n`$ signed word $`G`$ not divisible by $`P`$, its nonzero resultant is bounded by
```math
    n^d M(P)^{n-1}
       \le p(n\sqrt j/K)^j M(D_0)^{2j-2}\lt p .
```
It cannot vanish modulo $`p`$ at $`x`$. Reduction gives the reverse implication for divisibility by $`P`$. This proves the asserted equality of the entire binary partition. [Two-end Hankel and full-width resultant](recovering-a-common-integer-recurrence-from-one-narrow-orbit.md#one-survivor-supplies-the-polynomial)

## The dimension and mass of the captured endpoints

Write $`H=\ln M(P)`$ and fix a root $`\alpha`$. The exact partition makes the native collision exponent equal to $`E`$. The native dissociation bound gives $`H\ll h`$, since $`H<\ln2`$ and conditioning on a largest dissociated mask bounds each atom by $`2^{-b_n(\alpha)}`$. As $`h_0`$ decreases, $`d`$ exceeds any prescribed fixed constant by finiteness at bounded degree and bounded measure. We take $`d\ge 8r/\epsilon`$. [Native dissociation bound](periodic-dissociated-powers-and-the-mahler-gap.md)

Let $`t`$ be the rational affine dimension of the native endpoints whose reductions belong to $`\mathcal G`$. The volume estimate and the projected independent bases give
```math
 (t-r)(Q-nH)/d\le\ln(\textstyle\prod_jL_j)+C d\ln(2dn),
 \qquad \ell\ge(d-t)\left[\tfrac12\ln\lfloor n/d\rfloor-C\right].
                                                                         \tag{5}
```
For the first bound, bounded combinations of $`t`$ independent differences from a common anchor inject modulo $`p`$ by the algebraic norm, yet fit in the dilated parameter box. For the second, quotient by the rational span of the differences. Every block of $`d`$ consecutive powers delivers $`d-t`$ independent directions there. Hölder across the blocks in Fourier inversion bounds the probability of a coset by $`(\int_0^1|\cos\pi y|^{\lfloor n/d\rfloor}dy)^{d-t}`$. [Finite rank and parameter-volume bounds](the-rank-and-volume-of-a-progression-capturing-binary-power-sums.md#how-much-of-the-native-dimension-survives-in-the-progression)

Choose $`c_0,h_0`$ small enough for $`Cd\ln(2dn)\le\epsilon Q/8`$ and $`nH\le\epsilon Q/8`$. From (5) and the volume cap, $`t\le(1-\epsilon/2)d`$. Consequently $`\ell\gg_\epsilon d\ln(\mathrm e n/d)`$, since $`n/d\to\infty`$ uniformly. If $`dL_n\ge\eta E`$ for a sufficiently small fixed $`\eta=\eta(\epsilon)>0`$, monotonicity of $`y\ln(\mathrm e n/y)`$ through $`n`$ gives
```math
             \ell\gg_{\epsilon} (E/L_n)\ln(\mathrm e nL_n/E).
```

In the remaining case $`dL_n<\eta E`$, divide each archimedean coordinate by $`\max(1,|\sigma\alpha|^{n-1})`$. The native endpoints then have Euclidean norm at most $`n\sqrt d`$, and distinct ones are separated by at least $`e^{-nH/d}`$ by their nonzero integral norm. Packing in the full space gives $`E\le\ln|\mathrm{supp}(W)|\le nH+CdL_n`$. Packing in the captured affine $`t`$-plane gives at most $`\exp[(t/d)nH+CdL_n]`$ native endpoints. The finite native peak estimate gives maximum mass at most $`\exp[-(1-\epsilon/8)nH]`$ upon decreasing $`h_0`$, independently of the degree. Thus
```math
         \ell\ge (3\epsilon/8)nH-CdL_n\gg_\epsilon E
```
for small enough $`\eta`$. This implies (1), since $`E\ge\ln2`$ gives $`J_n(E)\ll E`$. All choices depend only on the fixed parameters. [Degree-uniform native peak, equation (3)](what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md#a-finite-bound-retaining-the-rank-in-each-arithmetic-progression)

Finally expand $`F_n(z)=\mathbb E e^{2\pi i z(W-W')/p}`$ in the average (2). The geometric sum bounds the absolute contribution of any $`W-W'`$ by $`\min(1,(2T\|b(W-W')/p\|)^{-1})`$, interpreted as one at zero. Outside distance $`T^{-1/2}`$ it is at most $`T^{-1/2}`$. Inside that distance, conditioning on $`W'`$ puts $`W`$ in one translated rank-one progression of parameter length at most $`2p/\sqrt T+1\le p^{1-\gamma/3}`$ for large $`p`$. Apply (1) and absorb $`T^{-1/2}`$ into the claimed bound.
