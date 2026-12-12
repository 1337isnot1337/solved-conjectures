# How soon even and odd binary powers have a crossing collision

Let $`\alpha`$ be a nontorsion algebraic unit of degree $`d`$, minimal polynomial $`P`$, log Mahler measure $`H=\ln M(P)`$ and polynomial root discriminant $`D_0=|\mathrm{disc}(P)|^{1/d}`$. Suppose $`0<H\le1/6`$ and $`\mathbb Q(\alpha^2)=\mathbb Q(\alpha)`$. Let $`J`$ be the first width of a signed polynomial $`W`$ with coefficients in $`\{-1,0,1\}`$ for which $`W(\alpha)=0`$ and its even subtotal is nonzero. Then, with an absolute constant,

```math
                 d+1\le J\le
           \left\lceil\frac{Cd}{H}\ln\left(1+\frac{dH}{D_0}\right)
           \right\rceil .                                                 \tag{1}
```

This word is a collision of two ordinary binary sums whose even contributions differ. In particular $`D_0\ge c d`$ gives $`J=O_c(d)`$ uniformly as $`H`$ decreases. For two independent fair binary words of length $`m`$, let $`\rho_m`$ be the conditional probability that their even sums agree, given that the full sums agree. With an absolute $`C`$, at every width $`m\ge1`$,

```math
             -\ln\rho_m\ge \frac{mH}{2}
                    +\frac d2\ln\left(\frac{mD_0}{d^2}\right)-Cd.        \tag{2}
```

When squaring halves the field degree, the two contributions lie in independent vector spaces over $`\mathbb Q(\alpha^2)`$, giving $`\rho_m=1`$ at every width. The earlier power comparison obtains asymptotic lane costs under a bound on $`d\ln n/(nH)`$. Here (1) locates an actual crossing, including for moving sources of unbounded degree. [Original-width power comparison](what-a-short-relation-at-a-power-proves-at-the-original-multiplier.md)

## Comparing the full word with its two lanes

Write $`E_l(\beta)`$ for minus the log collision probability of two independent fair words on $`1,\beta,\ldots,\beta^{l-1}`$. Put $`m_0=\lceil m/2\rceil`$ and $`m_1=\lfloor m/2\rfloor`$. Independence before conditioning gives

```math
              -\ln\rho_m=E_{m_0}(\alpha^2)+E_{m_1}(\alpha^2)-E_m(\alpha).
                                                                          \tag{3}
```

For $`m\ge d`$ one has $`E_m(\alpha)\le mH+\tfrac d2\ln(m/D_0)+O(d)`$. Indeed, add uniform noise on the centered unit cube in the integral power basis. The differential entropy of the sum equals the word endpoint's Shannon entropy, which bounds its collision entropy above. If $`G`$ is the sum of the outer products of all coefficient columns, the first $`d`$ columns give $`G\ge I`$. The smoothed covariance is $`G/4+I/12\le G/3`$, so the Gaussian entropy bound gives $`E_m\le\tfrac12\ln\det G+O(d)`$. Changing to conjugate coordinates multiplies the Gram determinant by $`|\mathrm{disc}(P)|`$. Hadamard there bounds it by $`m^d e^{2(m-1)H}`$. Taking $`m=d`$ also gives $`D_0\le d e^{2H}`$. [Power-basis determinant estimate (4)](what-random-thinning-retains-at-one-slow-prime-multiplier.md#a-finite-upper-bound-from-all-complete-power-bases)

Put $`r=m/d`$ and first assume $`r\ge16`$. The squared unit has degree $`d`$ and log measure $`2H`$. For each $`l=m_0,m_1`$ the finite reflected Gaussian inequality gives

```math
 E_l(\alpha^2)\ge\frac{l}{t}\{C_t(0)-C_t(2H)\}+d C_t(2H),\qquad
 C_t(y)=\ln\sum_{j\in\mathbb Z}\exp[-j^2e^{2ty}/t],                     \tag{4}
```

for integers $`t\ge1`$ with $`td\le l`$. This form retains the rank term even when some higher power generates a smaller field. Take $`t=\lfloor\min(r/4,1/(2H))\rfloor`$. Then $`t\ge3`$, $`td\le m_1`$, $`tH\le1/2`$ and $`m/t\le6d+3mH`$. By Poisson summation $`C_t(2H)=\tfrac12\ln(\pi t)-2tH+R`$, with $`0\le R<0.04`$. The log remainder is at most $`2e^{-v}/(1-e^{-3v})`$ at $`v=\pi^2 t e^{-4tH}\ge3\pi^2/e^2>4`$. Also $`C_t(0)\ge\tfrac12\ln(\pi t)`$. Summing (4), using $`4dtH\le2d`$ and $`\ln t\ge\ln r-\ln^+(rH)-O(1)`$, gives

```math
       E_{m_0}(\alpha^2)+E_{m_1}(\alpha^2)
                \ge 1.88\,mH+d\ln r-d\ln^+(rH)-O(d).                    \tag{5}
```

Here $`\ln^+s=\max(0,\ln s)`$. Since $`\ln^+s\le0.38s+O(1)`$, inserting the scalar upper bound into (3) proves (2). For $`m<16d`$, increase the absolute constant in (2) and use $`D_0\le d e^{2H}`$ to make its right side nonpositive. [Finite reflected Gaussian bound (3)](what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md#a-finite-bound-retaining-the-rank-in-each-arithmetic-progression)

At any width with no crossing, $`\rho_m=1`$. Set $`a=dH/D_0`$ and $`s=mH/d`$. Equation (2) then gives $`s e^s\le C_1a`$. For $`s=C_2\ln(1+a)`$ and $`C_2\ge1`$ one has $`s e^s\ge C_2a`$ by $`\ln(1+a)\ge a/(1+a)`$. Take $`C_2>C_1`$ to obtain (1). The lower bound holds because the first $`d`$ powers are independent.

## A family attaining the first possible width

Let $`\tau`$ be Lehmer's real root, with signed polynomial
$`P_\tau(T)=T^{10}+T^9-T^7-T^6-T^5-T^4-T^3+T+1`$. For every odd $`k\ge1`$, take the positive $`k`$-th root $`\alpha=\tau^{1/k}`$. Its minimal polynomial is $`P_\tau(T^k)`$. Indeed $`\tau`$ is primitive in the free part of the unit group of $`\mathbb Q(\tau)`$. Otherwise $`\tau=\xi a^j`$ for torsion $`\xi`$ and $`j\ge2`$, and $`a`$ would be a nontorsion unit of degree at most ten with $`\ln M(a)\le(\ln\tau)/j`$, below the certified minimum. Apply a unit-group homomorphism taking $`\tau`$ to one to the relative norm of $`\alpha^k=\tau`$. It gives $`k\mid[\mathbb Q(\alpha):\mathbb Q(\tau)]`$, proving the claim. [Mossinghoff, Rhin and Wu, Table 1](https://doi.org/10.1080/10586458.2008.10128872)

Here $`d=10k`$, $`H=\ln\tau<1/6`$, and $`D_0=k|\mathrm{disc}(P_\tau)|^{1/10}`$, by taking the product of $`kT^{k-1}P'_\tau(T^k)`$ over the roots. The polynomial contains nonzero odd terms and is monic of even degree, so its odd part is nonzero of degree below $`d`$ and cannot vanish at $`\alpha`$. The polynomial itself witnesses the first crossing at $`J=d+1`$. This also proves that squaring preserves the field in this family.

## Original widths at prime reductions

Write a native crossing witness as $`W=U(T^2)+TV(T^2)`$ and put $`N=|N_{\mathbb Q(\alpha)/\mathbb Q}(U(\alpha^2))|`$. This is a positive integer with $`\ln N\le d\ln J+(J-1)H`$, by bounding separately at each conjugate. At every prime $`p\nmid N`$ and every root $`x`$ of $`P`$ modulo $`p`$, the same two words collide with unequal even contributions. In particular the conclusion holds at the original width $`n=\lceil\log_2p\rceil`$ as soon as $`J\le n`$. For a moving source and witness the number of exceptional primes in $`(X,2X]`$ is at most $`(d\ln J+(J-1)H)/\ln X`$. A single prime with $`\ln p>d\ln J+(J-1)H`$ automatically avoids this exception.

There is also a uniform count for the original list split into any fixed number $`k\ge2`$ of residue classes of exponents. Put $`B=\log_2\tau`$. Outside $`X^{2B+o(1)}`$ primes on each dyad, every multiplier of order above $`\sqrt p`$ with binary support size at most $`p^B`$ has the exact native word partition of a reciprocal irreducible label $`P`$ reducing to zero there. Set $`e=[\mathbb Q(\alpha):\mathbb Q(\alpha^k)]`$ for a root $`\alpha`$ of the label and $`a=k/e`$. Count only multipliers where the total sum determines each of the $`k`$ lane contributions. For any fixed $`1\le A\le k`$, those with $`a\ge A`$ number at most
```math
                 p^{0.00472/A^2},\qquad
                 aH\lt0.16237,\qquad ad/n\lt0.054951.                    \tag{6}
```
The latter two inequalities hold for each such mark. In particular, among parity-determined totals the degree-preserving labels account for at most $`p^{0.00118}`$ multipliers, each with $`H<0.081185`$. [Low-support prime census](how-many-multipliers-can-have-binary-support-below-the-lehmer-number-threshold.md) · [Original-width parity test](when-the-even-and-odd-powers-give-a-unique-binary-sum-at-one-support-size.md)

To see this, pad lane words with zeros. Exact transfer of the whole partition transfers the separate lane partitions as well. Each native lane has base $`\alpha^k`$, of degree $`d/e`$ and log measure $`aH`$. The native support sizes multiply and the collision costs add. Both their total log support and their total collision cost are therefore at most $`\ln p^B`$. The independent-sublist bound in the census gives, in a lane of length $`l`$, log support at least $`l F(d/(el))`$, where $`F`$ is continuous and increasing on $`[0,1]`$, with $`F(0)=0`$ and $`F(1/j)=\ln(j+1)/j`$, linear between these nodes and equal to $`\ln2`$ above one. As $`l=n/k+O(1)`$ and $`d\le n`$, averaging gives $`F(ad/n)\le\ln\tau+o(1)`$, hence $`ad/n<0.054951`$. The same lane average of the reflected Gaussian bound at $`t=3`$ gives $`aH<0.16237`$. At $`t=4`$ all the rank terms are active. The census optimization, with $`z=ad/n`$ and height $`aH`$, gives $`z(aH)/(2\ln2)<0.004717+o(1)`$. The reciprocal Dubickas–Konyagin count applied to $`P`$ itself, in fixed height intervals of sufficiently fine mesh, thus bounds the number of labels and their roots by (6). For fixed $`k,A`$ the numerical slack absorbs the mesh and polynomial factors. These estimates use the same set of retained primes as the low-support census. On those same primes, a degree-preserving parity-determined label also has $`\rho_n=1`$ by exact transfer, so (2) gives $`D_0\le C(d^2/n)e^{-nH/d}`$. In particular its degree is at least $`c\sqrt{nD_0}\ge c\sqrt n`$, even for moving sources. [Rank bound and numerical optimization](how-many-multipliers-can-have-binary-support-below-the-lehmer-number-threshold.md#counting-labels-by-the-product-of-degree-and-measure) · [Dubickas–Konyagin, Theorem (ii)](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8643.pdf#page=3)
