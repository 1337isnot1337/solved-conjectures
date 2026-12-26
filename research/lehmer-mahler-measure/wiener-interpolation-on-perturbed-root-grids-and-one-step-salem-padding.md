# Wiener interpolation on perturbed root grids and one-step Salem padding

Let $`P`$ be the minimal polynomial of a nontorsion algebraic unit, with degree $`n`$ and $`h=\log M(P)`$. A uniform gap follows if all but boundedly many conjugates can be placed on a grid of size $`q=O(n)`$ with bounded discrete Wiener norm of the displacements. This condition permits complex displacements, arbitrary unused grid sites, and frequencies that change with the input. The proof constructs a monic common multiple with a controlled sum of absolute coefficients. For an explicit family of Salem polynomials the optimal pooled coefficient correlation is asymptotic to $`n`$ at degree $`n`$ and equals six at degree $`n+1`$. The extra site is the root one.

## A bound for a monic product

Use the normalized discrete Fourier transform on $`\mathbb Z/q\mathbb Z`$. For a complex vector $`v`$ write $`\|v\|_A=\sum_{k=0}^{q-1}|\widehat v(k)|`$. Let

```math
 z_j=\exp((2\pi i j+v_j)/q),\qquad 0\le j\lt q,\qquad
 F(X)=\prod_{j=0}^{q-1}(X-z_j).
```

For coefficient length $`\ell(F)=\sum_k|[X^k]F|`$, one has

```math
 \ell(F)\le(5/2)^{\max(1,\lceil4\|v\|_A\rceil)}.                 \tag{1}
```

The bound is independent of $`q`$. A common unit-circle rotation of the grid also preserves the coefficient length.

First suppose $`a=\|v\|_A\le1/4`$. The vectors $`j\mapsto e^{2\pi i k j/q}`$ form the coordinate basis for the Wiener norm. Pointwise multiplication is submultiplicative, by convolution of Fourier coefficients. Evaluation at the $`z_j`$ on coefficient vectors indexed by $`0\le k<q`$ differs from ordinary grid evaluation, as an operator from coefficient $`\ell^1`$ to the Wiener norm, by at most $`e^a-1`$. Indeed column $`k`$ is its original character times $`\exp(kv/q)`$, whose difference from one has norm at most $`e^{ka/q}-1`$. Grid evaluation is an isometry, so the inverse of the perturbed evaluation has norm at most $`1/(2-e^a)`$. In particular all $`q`$ nodes are distinct. The values $`z_j^q-1=\exp(v_j)-1`$ have norm at most $`e^a-1`$. Their interpolating polynomial $`R`$ of degree less than $`q`$ therefore has coefficient length at most $`(e^a-1)/(2-e^a)<1/2`$. The monic product is $`X^q-1-R(X)`$.

For general $`v`$, set $`L=\max(1,\lceil4\|v\|_A\rceil)`$. The roots of $`F(W^L)`$, counted with multiplicity, can be listed as

```math
 w_t=\exp((2\pi it+v_{t\bmod q})/(Lq)),\qquad 0\le t\lt Lq .
```

In the class $`t=Lr+b`$, rotation by $`e^{-2\pi i b/(Lq)}`$ gives a $`q`$-grid with displacement $`v_{Lr+b\bmod q}/L`$. Pullback by this affine map has Wiener operator norm at most one: it sends each character to a unit multiple of one character, including when different frequencies coalesce. Each of the $`L`$ monic products thus has coefficient length at most $`5/2`$. Their product is $`F(W^L)`$, whose coefficient length equals that of $`F`$. This proves (1) also when the original points repeat.

## Partial grids and a lower bound on measure

Suppose $`n-e`$ conjugates are contained, with their multiplicities, in the $`q`$-point list above. Missing points of the list may be filled by any complex displacements. Multiply $`F`$ by the linear factors for the remaining $`e`$ conjugates, counting multiplicity. The resulting monic multiple $`Q`$ of $`P`$ has degree $`q+e`$ and satisfies

```math
 \ell(Q)\le 2^e e^h(5/2)^{L}.
```

The same estimate holds for its real-coefficient part, which remains monic and divisible by the real polynomial $`P`$. Applying the [coefficient ratio bound](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md) at the leading coefficient gives

```math
 h\ge\frac{n}{64(q+e)}\,4^{-e}e^{-2h}(5/2)^{-2L}.                \tag{2}
```

The pooled correlation bound for this particular multiple is $`B\le\ell(Q)^2`$, since its leading coefficient is one. For bounded $`(q+e)/n`$, (2) implies $`e+\|v\|_A\gg\log(1/h)`$ along any hypothetical sequence with $`h\to0`$. This holds for every matching, every choice of logarithms and every filling of its unused cells. If the completed vector is a sum of at most $`s`$ characters and has normalized mean square at most $`C^2`$, then $`\|v\|_A\le C\sqrt s`$ by Parseval. With $`C`$ bounded and $`e`$ bounded this requires $`s\gg\log^2(1/h)`$, independently of where the frequencies occur. For Salem inputs one may set aside both real conjugates. If $`q=n-2`$ and all compact labels are used, $`Q=P`$ exactly.

## The exact cost of adding one degree in a Salem family

Put $`f=X^3-X-1`$, $`f^*(X)=X^3f(1/X)`$, and take $`H\ge90`$ divisible by thirty. The polynomial $`P_H=(X^Hf-f^*)/(X-1)`$ is irreducible Salem of degree $`n=H+2`$, and its real root tends to the plastic number from below. For $`E\ge n`$ let $`B_E`$ be the infimum of the sum of absolute pooled autocorrelations divided by the central autocorrelation, over any nonzero finite family of multiples with complex coefficients and degrees at most $`E`$. Then

```math
 \frac{(H-7)^2}{H+1}\le B_n\le H+1,\qquad B_{n+1}=6.           \tag{3}
```

At native degree every multiple is a scalar times $`P_H`$. Its coefficients are one at $`0,1,H+1,H+2`$, minus one from $`3`$ through $`H-1`$, and zero elsewhere. Hence its squared coefficient norm and coefficient length are both $`H+1`$. Its value at one is $`7-H`$. Evaluation of the autocorrelation at one gives the lower bound in (3), while the triangle inequality gives the upper. [Gross, Hironaka and McMullen, Theorem 1.1 and Corollary 1.4](https://people.math.harvard.edu/~ctm/papers/home/text/papers/en/en.pdf#page=2).

At degree $`n+1`$ all multipliers are linear. Write $`T_\pm`$ for the Laurent autocorrelations of $`(1\pm X)P_H`$. For $`T_-`$, the central coefficient is six and the coefficient length is 36. Indeed the near-zero lags comprise twice the autocorrelation of $`f`$, with coefficient magnitudes six at zero and two at each nonzero lag through three. The two disjoint outer groups have coefficient lengths $`\ell(f^2)=9`$ each. Thus $`B_{n+1}\le6`$.

For the lower bound, average a proposed pooled autocorrelation with its coefficientwise complex conjugate. This preserves its central coefficient, can only reduce its coefficient length, and gives a real pooled multiplier autocorrelation of the form $`c+d(X+X^{-1})`$ with $`c\ge2|d|`$. It is a nonnegative linear combination of $`|1-X|^2`$ and $`|1+X|^2`$ on the circle. It suffices, therefore, to bound the normalized length of $`sT_-+tT_+`$ for $`s,t\ge0`$. Let $`S`$ be the support of $`T_-`$. Its six original terms give $`|S|\le31`$. Set $`g_+=[X^0]T_+`$. Every coefficient of $`T_+`$ has magnitude at most $`g_+\le4(H+1)`$ by Cauchy–Schwarz and the triangle inequality in coefficient $`\ell^2`$. Meanwhile $`\ell(T_+)\ge T_+(1)=4(H-7)^2`$. For $`H\ge90`$, $`(H-7)^2\ge68(H+1)`$. Consequently

```math
 \ell(T_+)-2\sum_{k\in S}|[X^k]T_+|\ge6g_+ .
```

Keeping the terms outside $`S`$ and using the reverse triangle inequality on $`S`$ gives $`\ell(sT_-+tT_+)\ge36s+6t g_+`$, which is six times the central coefficient. This proves (3) for arbitrary pools.

## What changes on the angular grid

For an unpadded matching of the $`H`$ compact conjugates to the $`H`$-grid, (1) forces $`\|v\|_A\gg\log H`$ for **every** matching and every choice of lifts. Indeed multiplying the compact product by the two real linear factors yields $`P_H`$, of coefficient length $`H+1`$. The lengths of those two linear factors have uniformly bounded product since the Salem numbers are bounded.

Adjoining the site one gives a matching on the grid of size $`q=H+1`$ with $`\|v\|_A=O(1)`$. On the circle $`f/f^*`$ has winding number one: $`f`$ has two roots in the disk and $`f^*`$ has one. The quotient has modulus one and no circle zeros or poles. At $`X=1`$ it equals one, so its argument has the form $`\theta+\psi(\theta)`$ with $`\psi(0)=0`$ and $`\psi`$ smooth and periodic. The circle roots of $`X^Hf-f^*`$ therefore satisfy

```math
                   q\theta+\psi(\theta)=2\pi j .
```

For sufficiently large $`H`$, the left side increases strictly. If $`r=\theta+\psi(\theta)/q`$, the inverse $`\theta(r)`$ has uniformly bounded first and second derivatives, by differentiation and $`1+\psi'/q\ge1/2`$. The displacement is sampled from $`-i\psi(\theta(r))`$, a periodic function of uniformly bounded $`C^2`$ norm. Twice integrating by parts gives a uniformly absolutely summable Fourier series. Sampling aliases its coefficients and can only reduce their absolute sum. This proves the padded assertion for growing $`H`$. The sequence exhibits the sensitivity of the native cost to allowing just one additional site. Its measures tend to the plastic number, and the existence of bounded-cost multiples of comparable degree for unrestricted inputs near measure one remains open.

The [verifier](verify_wiener_grid_padding.py) checks the finite correlation certificate and interpolation algebra, including root lifts with noncoprime grid sizes.
