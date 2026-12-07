# Projective incidences among roots of powers of one multiplier

Let $`s(z)=4-1/(z-7)`$ and $`t(z)=10-1/(z-13)`$. Work in $`\mathbb F_p`$ at one finite nonzero multiplier $`x`$, and take $`n=\lceil C\ln p\rceil`$. Write $`Y_n(x)`$ for the number of ordinary binary sums on $`1,x,\ldots,x^{n-1}`$ and $`E_n(x)`$ for minus the log of the largest fair binary atom. Consider the simultaneous equations

```math
       y^m=x^a,\qquad z^l=x^b,\qquad z=g(y),                              \tag{1}
```

where $`m,l\ge1`$, $`a,b`$ are nonzero signed integers, $`g`$ is a nonempty reduced word in $`s^{\pm1},t^{\pm1}`$, and $`y,z`$ are finite nonzero residues. The tests concern $`Y_n(x)`$ itself, even when neither of the auxiliary residues equals $`x`$. Put $`U=ml(1+|g|)`$ and $`V=|a|l+|b|m`$. If $`a,b`$ have the same sign, every prime admitting (1) has

```math
      Y_w(x)=2^w\qquad\text{whenever } C_0wU+\tfrac12 V\ln w\lt\ln p      \tag{2}
```

with an absolute $`C_0`$. Further, at order at least $`\kappa n`$ with $`\kappa>0`$ fixed, for all sufficiently large primes,

```math
 \frac{E_n(x)}{n}\gg_{C,\kappa}
          \min\left(1,\frac nV,\frac{\ln(2+U)}{U}\right).                  \tag{3}
```

Equation (3) also holds for arbitrary signs when $`g`$ is cyclically reduced, meaning that its first and last letters are not mutual inverses. In particular bounded $`m,l,|g|`$ and $`|a|+|b|=O(n)`$ give exponentially many ordinary binary sums. Earlier tests handle plane curves directly on two positive powers. The determinant below keeps the two root degrees separate and tests all choices of roots at once. [Two powers on a plane curve](binary-growth-when-two-powers-hit-a-plane-curve.md) · [The projective generators and the powered test](slow-binary-multipliers-on-a-projective-expander.md)

## A nonzero determinant at a unit

Write $`g(T)=(AT+B)/(CT+D)`$ with determinant one and entries bounded by $`K^{|g|}`$ for an absolute $`K>1`$. The four unit disks about $`4,7,10,13`$ are disjoint. Each letter takes the exterior of its pole disk into its image disk. Successive letters in a reduced word therefore send $`|T|\le2`$ into a disk about a center at least four, where the modulus exceeds three. This also holds for $`g^{-1}`$. Use the integer polynomial

```math
 P(S,W)=\mathrm{Res}_T\big(T^m-S,(AT+B)^l-W(CT+D)^l\big).
```

For a native algebraic unit $`\alpha`$ of degree $`d`$ and logarithmic Mahler measure $`H`$, the value $`P(\alpha^a,\alpha^b)`$ is integral even for negative exponents. It is the product of the second factor over the $`m`$ roots of $`T^m=\alpha^a`$. If $`a,b`$ have the same sign, choose an embedding with $`|\alpha^a|,|\alpha^b|\le1`$, which exists by the unit norm. Each of the $`m`$ roots then has modulus at most one. Its image under $`g`$ has modulus greater than three, preventing equality to an $`l`$th root of $`\alpha^b`$. Poles give no common root either, by the matrix determinant. Thus the integer absolute norm is nonzero and satisfies

```math
  \ln\big|N P(\alpha^a,\alpha^b)\big|
          \le C_0 dml(1+|g|)+(|a|l+|b|m)H.                               \tag{4}
```

Indeed the second factor at a conjugate $`v`$ has magnitude at most $`2(2K^{|g|})^l\max(1,|v|)^l\max(1,|\sigma\alpha^b|)`$. Multiply first over $`v^m=\sigma\alpha^a`$ and then over $`\sigma`$, using the equal logarithmic measures of $`\alpha`$ and $`\alpha^{-1}`$. If an actual reduction satisfies (1), evaluation on $`\mathbb Z[\alpha,\alpha^{-1}]`$ forces $`p`$ to divide this norm.

For the opposite signs assume $`\alpha`$ reciprocal and $`g`$ cyclically reduced. A native equality would give units $`y,z`$ with (1). Extend $`\alpha\mapsto\alpha^{-1}`$ to an automorphism $`\sigma`$ of a common normal closure. Then $`\sigma y`$ and $`\sigma z`$ are roots of unity times $`y^{-1}`$ and $`z^{-1}`$. For any embedding $`\tau`$, compare the pair indexed by $`\tau,\tau\sigma`$. The input of modulus at most one has output of modulus greater than three. The other output has modulus below $`1/3`$ and therefore, by $`g^{-1}`$, its input has modulus greater than three. Thus the smaller input and the smaller output both have modulus below $`1/3`$ and occur at opposite members of the pair.

The number $`Cy+D`$ is a unit because $`(Cy+D)(A-Cz)=1`$. The absolute product of the two conjugate denominators in any such pair is the absolute denominator at the smaller input divided by $`|A-Cz_{\mathrm{small}}|`$. The two positive real numbers $`g(\infty)=A/C`$ and $`g^{-1}(\infty)=-D/C`$ lie in different center disks: these are the image disks of the outside letters, different by cyclic reduction. In particular $`C\ne0`$ and $`\big||D|-|A|\big|>|C|`$. If $`|D|>|A|`$, every such product is at least $`(|D|-|C|/3)/(|A|+|C|/3)>1`$. In the other ordering they are all strictly below one by the reverse bounds. Multiplication over every $`\tau`$ contradicts the squared absolute norm of the unit. This proves nonvanishing and (4) also in this case.

For (2), trim and sign-normalize a nonzero width-$`w`$ binary difference vanishing at $`x`$. A marked irreducible factor gives a unit of degree below $`w`$ and $`H\le\tfrac12\ln w`$ by Jensen and Parseval, contradicting (4) and divisibility by $`p`$. For (3) put $`u=E_n(x)/n`$. At sufficiently small $`u`$ the observed-atom lift gives a marked nontorsion reciprocal unit with $`H\ll_C u`$ and $`d\ll_C un/\ln(2+1/u)`$; torsion is excluded by the eligible order, and reciprocity by Smyth’s bound. Equation (4) forces $`uV\gg_C n`$ or $`uU\gg_C\ln(2+1/u)`$, giving (3). [Observed-atom lift and torsion exclusion](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom) · [Smyth’s nonreciprocal bound](https://doi.org/10.1112/blms/3.2.169)

## Small supports can avoid every test in a growing menu

Fix a nontorsion unit $`\alpha`$ and its field. At every reduction $`x`$, (1) is absent whenever the right side of (4) is less than $`\ln p`$. This holds for all same-sign tests, and for all signed cyclically reduced tests if $`\alpha`$ is reciprocal. On $`X<p\le2X`$ consider $`|a|,|b|\le A_0`$, $`m,l\le B_0`$, $`1\le |g|\le L_0`$. The number of dyadic primes admitting even one of these tests at any reduction is at most

```math
 O\!\left(\frac{3^{L_0}}{\ln X}
    [d(1+L_0) A_0^2 B_0^4+H A_0^3 B_0^3]\right).                        \tag{5}
```

Sum the prime-divisor cost of the single nonzero norm (4) for each tuple and word. It covers every branch of both root extractions. Thus if $`A_0=B_0=\lfloor X^\sigma\rfloor`$ and $`L_0=\lfloor\rho\log_3 X\rfloor`$ with $`\rho+6\sigma<1`$ and $`\rho,\sigma>0`$, the exceptions have dyadic prime density zero. Without root extraction the condition is $`\rho+3\sigma<1`$.

For a source having a conjugate of modulus one, both root radii equal one at that embedding regardless of the signs. Thus (4) and (5) hold for all signed exponents and every reduced word. Take Lehmer's Salem unit $`\lambda=1.1762808\ldots`$ and $`n=\lceil\log_2p\rceil`$. At every reduction and all sufficiently large primes the ordinary support has size

```math
             Y_n(x)=p^{\log_2\lambda+o(1)}\lt p^{1/4}.                    \tag{6}
```

Indeed $`H=\ln\lambda<\ln2`$ and a nonzero native word difference has absolute norm at most $`n^{10}\lambda^{n-1}<p`$, so the native partition is preserved. At the real place the largest consecutive gap between sums is at most one since $`\lambda^j\le1+\sum_{i<j}\lambda^i`$, giving $`Y_n\ge\lambda^n`$. Thickening the order lattice by a fixed fundamental domain inside its embedding box gives $`Y_n\ll_\lambda n^{10}\lambda^n`$. More generally the box gives $`Y_n\ll_\alpha n^d e^{nH}`$ for every fixed unit. [Fixed-source support count and Lehmer calibration](when-all-rooted-affine-neighborhoods-agree-in-a-prime-cycle.md#exact-growth-along-the-slow-orbit)

A positive proportion of each sufficiently large dyad splits the fixed normal closure. Removing primes dividing a norm of $`\alpha^j-1`$ for $`j\le\sqrt{2X}/\ln X`$ costs $`O_\alpha(X/(\ln X)^3)`$ primes by summing $`d\ln2+jH`$. Consequently positive dyadic proportions have marks of order greater than $`\sqrt p/\ln p`$ satisfying (6) and avoiding (5)'s entire menu. Even before the dyadic deletion, (4) excludes all direct signed power tests at the reductions for $`|a|,|b|\le c_\lambda\ln p`$ and $`|g|\le c_\lambda\ln p`$ with sufficiently small fixed $`c_\lambda>0`$. If the infimum of positive logarithmic Mahler measures is zero, take a fixed reciprocal unit of arbitrarily small $`H`$. At each fixed $`C`$ this gives, for any $`\delta>0`$, positive dyadic proportions satisfying $`Y_n(x)<p^\delta`$ and the same polynomial menu exclusion. The proportion and onset may depend on the chosen unit. [Chebotarev's density theorem](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1996d/cheb.pdf)

## A polynomial-length arc with growth at every power

Let $`y`$ be either fixed point of $`s`$, so $`y^2-11y+29=0`$, and take $`n=\lceil\log_2p\rceil`$. Fix $`0<\sigma<1/2`$ and $`J=\lfloor X^\sigma\rfloor`$. On a positive proportion of every sufficiently large dyad, simultaneously for both fixed points,

```math
 Y_n(y^j)\ge p^{1-2\sigma-o(1)}\quad(1\le j\le J),\qquad
 Y_n(y^j)\ge p^{1-\sigma-o(1)}\quad\text{for }(1-o(1))J\text{ indices}. \tag{7}
```

The $`J`$ multipliers for each fixed point are distinct and $`Jp^{-o(1)}`$ of them generate its multiplicative subgroup. Use $`R_j(T)=\mathrm{Res}_V(V^j-T,V^2-11V+29)`$. Its roots are the $`j`$th powers of the two real quadratic roots, both greater than two. A nonidentical random fair binary difference trimmed to a monic host $`F`$ has all roots of modulus below two. Thus $`\mathrm{Res}(F,R_j)\ne0`$ and its log absolute value is $`O(nj)`$ by multiplying over the roots. At each prime every distinct common modular root costs a factor $`p`$: the independent evaluation functionals annihilate the multiplication matrix for $`R_j`$ in $`\mathbb Z[T]/(F)`$. The two seed powers at a fixed $`j`$ can count a root at most twice. A constant host has no marks.

Averaging and summing over $`j\le J`$ gives total dyadic mass $`O(nJ^2/\ln X)`$ of the nonidentical collision probabilities at the two seeds' powers. Handle the bounded number of widths per dyad separately. Markov bounds their sum per prime by $`J^2(\ln X)^3/X`$ outside $`O(X/(\ln X)^2)`$ primes. The full collision probability includes the diagonal $`2^{-n}`$ and is at least the reciprocal of the support size. Use the sum bound first on individual terms and then on their mean to obtain (7).

The primes splitting in $`\mathbb Q(\sqrt5)`$ have positive dyadic density. A fixed point of order dividing $`h`$ forces the prime to divide the nonzero norm of $`\beta^h-1`$ for $`\beta=(11+\sqrt5)/2`$, of log absolute size $`O(h)`$. Deletion through $`\sqrt{2X}/\ln X`$ therefore gives both seeds order $`q>\sqrt p/\ln p>J`$. Finally the count of $`j\le J`$ coprime to $`q`$ is $`J\varphi(q)/q+O(2^{\omega(q)})=Jp^{-o(1)}`$ by inclusion-exclusion. This counts actual generators throughout the initial arc.
