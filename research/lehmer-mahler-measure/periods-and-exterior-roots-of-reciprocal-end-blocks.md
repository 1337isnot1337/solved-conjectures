# Periods and exterior roots of reciprocal end blocks

Let $`F\in\mathbb Z[X]`$ be monic of degree $`d`$ with $`F(0)\ne0`$. Write $`F^*(X)=X^dF(1/X)`$, let $`m\ge1`$, choose $`\epsilon\in\{1,-1\}`$, and set $`P=X^mF+\epsilon F^*`$. Write $`t`$ for the number of roots of $`F`$ outside the unit disk, counted with multiplicity, and $`M`$ for multiplicative Mahler measure. The bounds below allow the coefficients and degree of the seed $`F`$ to vary.

* If $`F\ne\pm F^*`$ and $`m\ge200(t+1)^2`$, then $`\log M(P)>1/6`$. More generally, $`\log M(P)-\log M(F)\to0`$ whenever $`m\to\infty`$ and $`t^2/m\to0`$.
* If $`P`$ has no root of unity and $`d^3\log(2d)\log(2m)=o(m)`$ with $`d\ge1`$, then its count at the single period $`2m`$ satisfies
```math
 \log\big|\mathop{\mathrm{Res}}(P,X^{2m}-1)\big|
 \ \ge\ (\log2-o(1))m.                                                \tag{EB1}
```
* For every irreducible monic reciprocal nontorsion polynomial $`S`$ of degree $`n`$ with $`\log M(S)\le1/6`$, the upper half of $`(X+1)S`$ has **more than** $`\sqrt{(n+2)/400}-1`$ roots outside the disk after removing its initial power of $`X`$. The bound is independent of the signature and Galois group.

In the first case, for nontorsion irreducible polynomials of bounded Mahler measure, the [degree-uniform period theorem](degree-uniform-average-of-cyclic-resultants.md#the-period-of-the-first-exponential-count) provides a period of order at most the degree with an exponential count. The second result specifies the period. Both estimates leave open reciprocal units with no suitable bound on the exterior roots or the width of the two blocks.

## A circle selected using the exterior roots

For any $`B>0`$ such that $`U=(6t+B)/m\le1`$ we have
```math
 \left|\log M(P)-\log M(F)\right|
 \ \le\ \frac{2t(6t+B)}m-\log(1-e^{-B}).                              \tag{EB2}
```
Factor $`F`$ over the complex numbers. Because the coefficients are real, the roots can be conjugated when forming the numerator in $`F^*/F`$. For $`|z|=e^u>1`$, a root $`\alpha`$ of modulus at most one contributes $`|(1-\bar\alpha z)/(z-\alpha)|\le1`$ by taking squared absolute values. For an exterior root of modulus $`e^a`$ this ratio is largest when the arguments agree. Its maximum for $`a\ne u`$ is
```math
 \frac{\sinh((a+u)/2)}{|\sinh((a-u)/2)|}
 \ \le\ e^{\min(a,u)}\frac{a+u}{|a-u|}.
```
The inequality uses the decrease of $`(1-e^{-x})/x`$ for $`x>0`$. The mean over $`U\le u\le2U`$ of the logarithm of this upper bound is at most six. Indeed the first term is at most $`2U\le2`$. For $`a/U\notin[1/2,4]`$ the ratio of the two linear terms is at most three. Inside that range, write $`b=a/U`$ and $`v=u/U`$. The log ratio is at most $`\log6+\log^+(1/|v-b|)`$, whose integral on $`[1,2]`$ is at most $`\log6+2`$. Summing before choosing $`u`$ therefore gives a circle, avoiding roots of $`F`$, on which
```math
 \left|\frac{F^*(z)}{z^m F(z)}\right|\le e^{6t-mu}\le e^{-B}.
```

For a monic polynomial $`A`$ of degree $`D`$ let $`j_A(u)`$ be the angular mean of $`\log|A(e^{u+i\theta})|`$. Jensen's formula gives
```math
 \log M(A)= j_A(u)-Du+
 \sum_{\alpha:\,A(\alpha)=0,\ |\alpha|>1}\min(\log|\alpha|,u).         \tag{EB3}
```
On the selected circle the difference $`j_P(u)-mu-j_F(u)`$ is between $`\log(1-e^{-B})`$ and $`\log(1+e^{-B})`$. Also $`P`$ has at most $`t`$ roots outside the unit circle. To see this, remove all unit-circle roots, with multiplicity, as common factors of $`F`$ and $`F^*`$. On the unit circle the remaining two factors have equal and nonzero modulus. Rouché's theorem applied to $`X^mF+\epsilon r F^*`$ after this division for $`0\le r<1`$ leaves exactly $`t`$ exterior roots. Upon taking $`r\to1`$, every root strictly outside persists under sufficiently small perturbations. Thus the two clipped sums in (EB3) both belong to $`[0,tu]`$. Subtract (EB3) for the two polynomials to get (EB2).

Take $`B=4`$ and $`m\ge200(t+1)^2`$. Then $`U\le1`$, the first error is at most $`0.06`$, and $`-\log(1-e^{-4})<0.02`$. If $`F\ne\pm F^*`$, it has a nonreciprocal irreducible factor, so Smyth's theorem gives $`\log M(F)\ge\log\theta_0>1/4`$, where $`\theta_0`$ is the positive root of $`X^3-X-1`$. This proves the first bound. For the convergence claim one may take $`B=\sqrt m/(t+1)`$ when $`t^2/m\to0`$. [Smyth, *On the product of the conjugates outside the unit circle of an algebraic integer*](https://doi.org/10.1112/blms/3.2.169). [Hironaka on the fixed-seed Salem–Boyd limit](https://www.math.fsu.edu/~hironaka/papers/RIMS.pdf).

To deduce the unconditional restriction, the degree $`n`$ of $`S`$ is even, as an odd-degree reciprocal polynomial has a torsion root. The odd-degree reciprocal polynomial $`(X+1)S`$ is the sum of its upper half and that half's reversal. Remove the lowest power $`X^m`$ of its upper half to obtain $`F`$. Then $`m\ge(n+2)/2`$ and $`\deg F<n`$. If $`F=\pm F^*`$, the product $`(X+1)S`$ factors as $`(X^m\pm1)F`$, impossible because $`S`$ is nontorsion and has degree larger than $`F`$. Its measure equals that of $`S`$, proving the claimed bound on $`t`$.

The same restriction holds simultaneously for every odd-degree monic product $`C`$ of cyclotomic polynomials with $`\deg C<n`$, including both $`X^j+1`$ and $`X^j-1`$ for all odd $`1\le j<n`$. The product $`CS`$ is reciprocal up to sign. Its upper-half seed has degree at most $`(n+\deg C-1)/2<n`$ and its exponent satisfies $`m\ge(n+\deg C+1)/2`$. Thus the irreducibility argument still excludes a reciprocal seed, while $`M(CS)=M(S)`$.

The behavior of different multipliers can already be seen on the torsion grid. For an odd prime $`p=2r+1`$, the upper-half seed of $`(X+1)\Phi_p`$ is $`F=X^r+2\sum_{j=0}^{r-1}X^j`$. At a root one has $`X^r(X+1)=2`$. In the closed disk equality forces $`X=1`$, whereas $`F(1)>0`$. All $`r`$ seed roots are therefore exterior. For the other sign $`(X-1)\Phi_p=X^p-1`$ has constant upper-half seed. In particular uniform angular spacing by itself permits a linear exterior count for the first multiplier.

## A signed grid estimate in every signature

For an integer polynomial $`A\ne0`$ of degree $`D\ge1`$, integer $`m\ge1`$ and $`\sigma=\pm1`$, assume $`A`$ has no zero on the grid $`X^m=\sigma`$. With an absolute effective constant $`C`$,
```math
 \log\big|\mathop{\mathrm{Res}}(A,X^m-\sigma)\big|
 \ \ge\ m\log M(A)
  -C D^3(1+\log M(A))\log(2D)\log(2m).                                \tag{EB4}
```
The elementary upper bound is $`m\log M(A)+D\log2`$. The lower bound also holds for constant polynomials with no error.

Factor $`A`$ into its integer content and primitive irreducible polynomials. Content contributes its exact main term. Factors $`X`$ and cyclotomic factors give nonzero integer resultants and log measure zero. For any remaining irreducible factor $`Q`$ of degree $`e`$, write $`H=\log M(Q)`$. Fix a root $`\alpha`$ and set $`\beta=\alpha`$ if $`|\alpha|\le1`$, and $`\beta=\alpha^{-1}`$ otherwise. Its degree is $`e`$ and its absolute logarithmic height is $`H/e`$, including for a nonmonic $`Q`$. As $`M(Q^*)=M(Q)`$ and the nonzero extreme coefficients of $`Q`$ are integers, $`|\log|\beta||\le H`$. Its principal logarithm therefore has modulus at most $`H+\pi`$. The normalized factor satisfies
```math
 \log|\alpha^m-\sigma|-m\log^+|\alpha|=\log|1-\sigma\beta^m|.
```
Choose an integer $`j`$ with $`(-1)^j=\sigma`$ nearest to $`m\arg(\beta)/\pi`$ in its parity class. Put $`\Lambda=m\log\beta-j\pi i`$. Then $`|j|\le m+1`$, $`|\mathop{\mathrm{Im}}\Lambda|\le\pi`$, $`\mathop{\mathrm{Re}}\Lambda\le0`$ and $`\Lambda\ne0`$. In this closed half-strip $`|e^\Lambda-1|\ge c\min(1,|\Lambda|)`$ with absolute $`c>0`$, by continuity at zero and separation outside a neighborhood of zero.

Apply the complex Baker–Wüstholz two-logarithm bound to $`\beta,-1`$ in the field of degree $`e`$. Its theorem constant for two logarithms is $`864(32e)^4\log(4e)`$. The modified heights $`\max(h(\xi),|\log\xi|/e,1/e)`$ are at most $`(H+\pi+1)/e`$ and $`\pi/e`$, respectively. Taking the coefficient bound $`2m+3`$ yields
```math
 \log|1-\sigma\beta^m|\ge-C e^2(1+H)\log(2e)\log(2m).
```
This covers roots near the unit circle from either side as well as those lying on it. Sum over all $`e`$ roots. With multiplicities, the factor degree cubes sum to at most $`D^3`$ and all factor log measures are nonnegative and sum to at most $`\log M(A)`$. Adding the leading-coefficient contributions proves (EB4). [Baker and Wüstholz, *Logarithmic forms and group varieties*](https://doi.org/10.1515/crll.1993.442.19). [Their Theorem 7.1 and height convention](https://www.cambridge.org/core/books/abs/logarithmic-forms-and-diophantine-geometry/quantitative-theory/23FA26710B76362AB76BBE9FDC3D9958).

On the two halves $`X^m=\pm1`$ of the $`2m`$ grid the sampled polynomials are, up to sign, $`F+F^*`$ and $`F-F^*`$, in an order determined by $`\epsilon`$. Both are nonzero and neither vanishes on its assigned grid. At least one leading coefficient $`1\pm F(0)`$ has modulus at least two. Thus $`L=\log M(F+F^*)+\log M(F-F^*)\ge\log2`$. Applying (EB4) on both halves gives
```math
 \log R_{2m}(P)\ge mL-C d^3(1+L)\log(2d)\log(2m).
```
Since $`L\ge\log2`$, the relative error tends to zero under the hypothesis of (EB1), even if the seed coefficients grow. Estimates for irreducibility of the nonreciprocal part in a large-gap polynomial concern a different factorization question. Dobrowolski and Smyth prove an unconditional gap when the number of nonzero coefficients is fixed. In (EB1) that number can grow with $`m`$. [Sawin, Shusterman and Stoll, *Irreducibility of polynomials with a large gap*, Theorem 1.2](https://www.mathe2.uni-bayreuth.de/stoll/papers/SaShSt.pdf). [Dobrowolski and Smyth, *Mahler measures of polynomials that are sums of a bounded number of monomials*](https://arxiv.org/abs/1606.04376).

## Moving the period of a fixed Salem–Boyd sequence

Fix a nonconstant monic integer seed $`F`$ with $`F(0)\ne0`$ and $`\gcd(F,F^*)=1`$. Let $`H_m`$ be the part of $`G_m=X^mF+\epsilon F^*`$ left after removing all cyclotomic factors with multiplicity. For $`s=m\pm k`$ with $`k\to\infty`$ and $`k^3\log(2k)\log(2m)=o(m)`$ one has
```math
 \frac{\log R_s(H_m)}s=\log M(F)+
 O_F\left(\frac{\log(2k)}k+
 \frac{(1+k)^3\log(2k)\log(2m)}m\right).                              \tag{EB5}
```
In particular the error tends to zero simultaneously throughout any band $`K(m)\le|s-m|\le m^{1/3-\eta}`$ with $`K(m)\to\infty`$ and fixed $`0<\eta<1/3`$. For a fixed nonreciprocal Pisot minimal polynomial, $`H_m`$ is a single Salem minimal polynomial for all sufficiently large $`m`$. This also applies to the explicit [full signed Galois group family](trivial-linear-periods-with-full-salem-galois-group.md) whose count at $`s=m`$ is one.

For $`s=m-k`$, the values of $`G_m`$ on the grid of $`s`$th roots of unity agree with those of $`A_k=X^k F+\epsilon F^*`$. For $`s=m+k`$, they agree in modulus with those of $`A_k=F+\epsilon X^k F^*`$ after multiplication by $`X^k`$. In both cases $`\log M(A_k)=\log M(F)+O_F(\log(2k)/k)`$. Indeed (EB2) holds unchanged for a seed with nonunit leading coefficient: the monic version of (EB3) extends verbatim since both sides retain the same log of the absolute leading coefficient. Apply (EB2) to $`F`$ or $`F^*`$ with $`B=\log k`$ and use $`M(F)=M(F^*)`$.

Write $`G_m=C_m H_m`$ and $`A_k=D_k B_k`$, with $`C_m,D_k`$ monic cyclotomic parts. The [fixed-seed torsion bound](short-period-groups-of-salem-automorphisms.md#a-prescribed-period-for-every-fixed-nonreciprocal-pisot-seed) applies in both orders of the seed and its reversal. Its argument uses coprimality and integer coefficients and also covers nonmonic $`F^*`$. All their torsion orders lie in one finite set depending only on $`F`$. Every torsion zero of $`G_m`$ or $`A_k`$ is simple when its exponent tends to infinity: at such a point the derivative of its leading-power term is of order $`m`$ or $`k`$, since the seed and its reversal do not vanish there. Thus $`C_m,D_k`$ range over finite sets.

The grid zeros of $`G_m`$ and $`A_k`$ coincide. Off those zeros the ratio of $`|H_m|`$ to $`|B_k|`$ equals $`|D_k/C_m|`$. The logarithm of its product there is $`O_F(\log(2s))`$: divide both cyclotomic polynomials by their common grid factor, then each remaining product over the entire grid is a nonzero product of finitely many terms $`|\zeta^s-1|`$ with fixed torsion $`\zeta`$. Its factors at omitted grid points come from a fixed finite nonzero set. At each grid zero, $`|H_m|=|G'_m/C'_m|`$ and $`|B_k|=|A'_k/D'_k|`$ have ratio comparable to $`m/k`$. Restoring these finitely many factors yields
```math
 \log R_s(H_m)=\log|\mathop{\mathrm{Res}}(B_k,X^s-1)|+O_F(\log(2m)).
```
Now $`M(B_k)=M(A_k)\le2\sum_i|[X^i]F|`$. Its degree is at most $`d+k`$ and it has no torsion zeros. Applying (EB4) and its elementary upper bound gives (EB5).

## A large irreducible factor in each signed folding

Let $`S`$ be an irreducible monic reciprocal nontorsion polynomial of degree $`n`$ with $`\log M(S)\le 1/1000`$. For every odd $`1\le j<n`$ and both signs $`\tau=\pm1`$, form the upper-half seed as above, so
```math
 (X^j-\tau)S=X^mF+\epsilon F^*,\qquad
 (n+j+1)/2\le m\le n+j,\qquad g=\gcd(j,2m).
```
If $`g\le m/16`$, then, for sufficiently large $`n`$, at least one of $`F+F^*`$ and $`F-F^*`$ has a noncyclotomic irreducible factor other than $`X`$ of degree at least
```math
 c\,\frac{n^{1/3}}{\log^{5/3}(2n)}                                    \tag{EB6}
```
for an effective absolute $`c>0`$. In particular (EB6) holds simultaneously for both signs and every odd $`j\le n/32`$. The factor can depend on the multiplier. This restricts the factor degrees even if the total degrees and coefficient heights of the two folded polynomials are large.

Write $`E`$ for the largest degree of a noncyclotomic irreducible factor other than $`X`$ of either folded polynomial, taking $`E=1`$ when there is none. The seed has degree less than $`n`$ and cannot be reciprocal up to sign, by the earlier argument. Hence both polynomials are nonzero and $`L=\log M(F+F^*)+\log M(F-F^*)\ge\log2`$. We will prove
```math
 \log R_{2m}(S)\ \ge
 \ \big(m-g-C E^3\log^4(2E)\log(2m)\big)L
 -g\log(2m/g).                                                        \tag{EB7}
```

Since $`g`$ is odd and divides $`m`$, the deleted grid points $`\zeta^{2m}=1`$, $`\zeta^j=\tau`$ are precisely the roots of $`X^g-\tau`$. Indeed the $`(j/g)`$th power permutes the $`(2m/g)`$th roots of unity and fixes both signs. All deleted points belong to the same signed half-grid $`\zeta^m=\tau^{m/g}`$. The product of $`|\zeta^j-\tau|`$ on the surviving grid is $`(2m/g)^g`$, by the same permutation and the derivative of $`X^{2m/g}-1`$ at $`\tau`$. The product of $`|S|`$ on the deleted grid is the absolute value of a nonzero integer resultant and is at least one. Therefore the sum of the logs of $`|(X^j-\tau)S|`$ on the surviving grid is at most $`\log R_{2m}(S)+g\log(2m/g)`$.

On the two surviving half-grids, the folded polynomials are sampled up to sign. Their factors of type $`X`$ or cyclotomic contribute nonnegative total logs: each surviving half-grid is the full zero set of a monic integer polynomial, and none of its remaining points is a zero. Content contributes at least $`m-g`$ times its log. For a remaining primitive irreducible factor $`Q`$ of degree $`e`$, put $`H=\log M(Q)>0`$. The proof of (EB4) on the full signed grid gives the error $`C e^3(1+H)\log(2e)\log(2m)`$. In the half-grid with deletions, remove in addition at most $`gH+e\log2`$, by the upper resultant bound at $`X^g=\tau`$. For a nonmonic primitive factor, $`H\ge\log2`$. The same holds for a monic one with nonunit nonzero constant term. For the remaining nontorsion units Dobrowolski's lower bound gives $`H^{-1}\le C\log^3(2e)`$. Consequently the total contribution per factor is at least
```math
 \big(m-g-C e^3\log^4(2e)\log(2m)\big)H.
```
This error is relative to that factor's own log measure. Summation with multiplicities costs no additional factor depending on the total degree. This proves (EB7). [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401).

If $`g\le m/16`$ and the error coefficient in (EB7) is at most $`m/8`$, it gives $`\log R_{2m}(S)/m\ge(\log2)/2`$, using the increase of $`x\log(2/x)`$ on $`0<x\le1/16`$. On the other hand the [Vandermonde period bound](degree-uniform-average-of-cyclic-resultants.md#the-period-of-the-first-exponential-count) with $`J=100`$ gives
```math
 \frac{\log R_{2m}(S)}m\le
 \frac nm\frac{\log100}{99}+\frac{202}{3}\log M(S)<\frac15.
```
Hence $`C E^3\log^4(2E)\log(2m)>m/8`$. Since $`n/2<m<2n`$ and $`E<n`$, this implies (EB6), ruling out the conventionally empty case in sufficiently large degree.
