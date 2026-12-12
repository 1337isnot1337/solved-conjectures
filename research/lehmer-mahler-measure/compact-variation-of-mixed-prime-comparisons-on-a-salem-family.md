# Compact variation for mixed-prime Salem trace comparisons

For every fixed mixed-prime comparison, the compact signed variation can grow as a power of the degree among Salem numbers between $`3/2`$ and two. The exponent is explicit. For distinct primes in a nonempty set $`\mathcal P`$, take positive integers $`s_p`$ and write

```math
 n=\prod_{p\in\mathcal P}p^{s_p-1},\qquad
 B=n\prod_{p\in\mathcal P}p,\qquad
 j_J=n\prod_{p\in J}p,\qquad e_J=(-1)^{|\mathcal P|-|J|}.
```

Assume $`n\ge2`$. For the powered trace polynomials $`Q_j`$ of a Salem number let $`F=(\prod_J Q_{j_J}^{e_J})^{1/n}`$, using the branch equal to one at infinity. The associated signed measure has density $`\pi^{-1}\mathop{\mathrm{Im}}\big(\sqrt{t^2-4}\,F(t+i0)\big)`$. For any finite collection of such comparisons there are Salem polynomials $`P`$ simultaneously satisfying

```math
 \int_{-2}^2 |d\mu|
    \gg_{\mathcal P,(s_p),L}(\deg P)^{w-1},\qquad
 w=
 \begin{cases}
 2\prod_{p\ne2}(p-1) & 2\in\mathcal P,
 \\ \prod_{p\in\mathcal P}(p-1)&2\notin\mathcal P .
 \end{cases}
```

The first product is over the odd primes of $`\mathcal P`$. In both cases $`w\ge2`$. Here $`L`$ is a fixed common multiple chosen for the collection below. No estimate for a sequence approaching one follows from the example. [Definition, integrality and critical discrepancy criterion](a-critical-discrepancy-gap-for-mixed-prime-trace-comparisons.md).

## Evaluating the Cauchy transform above the interval

Use the [explicit irreducible Salem family](linear-dyadic-trace-variation-for-salem-numbers-below-two.md#an-irreducible-salem-family). Choose $`A=L/2`$ an even multiple of every index required. Let $`l\ge3`$ be odd with $`\gcd(l+1,L-1)=1`$, and put $`H=Al`$ and $`d=H-A+1`$. The full reciprocal polynomial is

```math
 S(X)=X^{2d}+1-2X\sum_{u=0}^{l-1}(-X^L)^u.
```

For fixed $`L`$ and all sufficiently large admissible $`l`$, its Salem factor is $`P=S/(X-1)^2`$ and $`3/2<\lambda<2`$. Set $`C_j(z+z^{-1})=z^j+z^{-j}`$. For all indices $`j\mid A`$ and complex angles $`\theta`$ one has the meromorphic identity

```math
 Q_j^S(2\cos\theta)
    =2\cos(d\theta)-C_j\left(
        \frac{2\cos(H\theta/j)}{\cos(A\theta/j)}\right).
```

Indeed the product of $`S`$ over the $`j`$ lifts of $`e^{i\theta}`$ gives the polynomial of the $`j`$th-powered roots at $`e^{i\theta}`$. In its circular normalization the quotient of cosines is independent of the lift. The other cosines range over the roots of $`C_j(Y)-2\cos(d\theta)`$ since $`d\equiv1\bmod j`$. The total sign in front of this latter expression is $`(-1)^{d(j-1)+j}=-1`$ for even and odd $`j`$ alike because $`d`$ is odd. The removed inverse pair gives $`Q_j^S(t)=(t-2)Q_j(t)`$, which cancels from the balanced comparison.

Consider $`z_l=2\cos\theta`$ with $`\theta=\theta_0-i/H`$ and $`\theta_0=\pi B/(2A)`$. This lies in the upper half-plane at height comparable to $`H^{-1}`$. If $`B/j`$ is odd, the denominator $`\cos(A\theta/j)`$ has magnitude comparable to $`H^{-1}`$, and the numerator $`|\cos(H\theta/j)|`$ lies between $`\sinh(1/j)`$ and $`\cosh(1/j)`$. Monicity of $`C_j`$ and boundedness of $`\cos(d\theta)`$ give $`|Q_j^S(z_l)|\asymp H^j`$.

If $`B/j`$ is even, let $`\sigma=(-1)^{B/(2j)}`$. Then $`\cos(A\theta/j)=\sigma+O(H^{-2})`$. Consequently

```math
 C_j\left(\frac{2\cos(H\theta/j)}{\cos(A\theta/j)}\right)
      =2\sigma^j\cos(H\theta)+O(H^{-2}).
```

Here $`\sigma^j=(-1)^{B/2}`$ and $`d\theta=H\theta-\pi B/2+\theta_0+O(H^{-1})`$. Hence $`Q_j^S(z_l)`$ differs by $`O(H^{-1})`$ from $`2(-1)^{B/2}\big(\cos(H\theta+\theta_0)-\cos(H\theta)\big)`$. The latter has magnitude at least $`4\sin(\theta_0/2)\sinh(1)`$ since $`\mathop{\mathrm{Im}}(H\theta)=-1`$. Thus $`|Q_j^S(z_l)|\asymp1`$ in this case. All comparison constants are independent of $`l`$.

Taking the product gives $`|F(z_l)|\asymp H^w`$, where

```math
              w=\frac1n\sum_{J:\, B/j_J\ \mathrm{odd}} e_J j_J .
```

When two occurs among the primes, those $`J`$ contain two, so the sum factors as $`2n\prod_{p\ne2}(p-1)`$. For odd primes alone every $`J`$ contributes and the sum is $`n\prod_p(p-1)`$.

The Cauchy transform of $`\mu`$ is $`z-\sqrt{z^2-4}F(z)`$ minus its constant term at infinity. That constant is $`O(H)`$ uniformly in $`l`$ because it is a fixed linear combination of first traces of the powered trace polynomials, with $`O(H)`$ roots each and all of their roots bounded for fixed powers. As $`z_l`$ tends to an interior point of $`(-2,2)`$, its Cauchy transform therefore has modulus $`\gg H^w`$. The general bound

```math
 \left|\int\frac{d\mu(t)}{z_l-t}\right|
       \le \frac{\int|d\mu|}{\mathop{\mathrm{Im}} z_l}
```

gives variation $`\gg H^{w-1}`$. This argument applies with the branch fixed at infinity even if its imaginary part happens to vanish on an individual real subinterval.

## The exterior makes a bounded contribution

The compact angular roots of $`P`$ form one point per cell of a regular $`H`$-cell grid on $`[0,\pi]`$, after removing one dummy point and the $`A`$ regular midpoints described in the family proof. For any fixed $`j`$, the inverse image of $`2\cos(j\phi)>t`$ is a union of at most $`j+1`$ intervals, with normalized total length $`\arccos(t/2)/\pi`$ on $`-2\le t\le2`$. The cell count and the midpoint count therefore both differ by $`O(j+1)`$ from their respective uniform means. In the balanced signed sum the common main term cancels, giving a bound independent of $`l`$ for the compact discrepancy. [Grid discrepancy proof](linear-dyadic-trace-variation-for-salem-numbers-below-two.md#the-discrepancy-stays-bounded-at-each-scale).

Write $`b_j=\lambda^j+\lambda^{-j}`$. For $`2<t<b_n`$ every compact factor is positive and the total argument of the exterior quotient is zero, so the density vanishes. On $`[b_n,b_B]`$ the compact quotient is uniformly bounded by the logarithmic integral of its discrepancy, since $`b_n\ge(3/2)^n+(2/3)^n>2`$. The finitely many exterior points $`b_j`$ are uniformly separated and bounded because $`3/2\le\lambda\le2`$. Each exterior pole has integrable exponent $`-1/n`$, so the absolute integral on this interval is bounded independently of $`l`$. There is no jump on the rest of the exterior. The compact interval therefore carries the claimed lower bound.

## Convex averages over odd dilations

Fix a dyadic $`q\ge4`$ and a nonempty finite set $`O`$ of positive odd integers. For nonnegative weights with $`\sum_{a\in O}\omega_a=1`$ consider

```math
 F_{\omega}(z)=\prod_{a\in O}
       \left(\frac{Q_{qa}(z)}{Q_{qa/2}(z)}\right)^{2\omega_a/q}.
```

The same Salem family gives compact signed variation $`\gg_{q,O,L}\deg P`$ uniformly in the weights, including weights chosen after seeing the polynomial. The result also allows real weights for which the Laurent coefficients need not be integral.

Indeed choose the probe with $`B=q\,\mathop{\mathrm{lcm}}(O)`$, taking $`A`$ a multiple of $`B`$. For $`j=qa`$ the ratio $`B/j`$ is odd, while for $`j=qa/2`$ it is even. Hence the exponent for $`|F_\omega(z_l)|`$ is $`w_\omega=2\sum_{a\in O}\omega_a a\ge2`$. The estimates are uniform on the weight simplex. Powers in the product are taken with the branch from infinity. All denominator exponents are at most $`2/q\le1/2`$, because different odd dilations give disjoint numerator and denominator indices and distinct powered Salem trace polynomials have disjoint simple roots. Thus the boundary density is integrable and its moment transform is obtained by the same contour argument, up to any fixed normalization of the density. The compact discrepancy and the exterior integral are bounded uniformly in the weights as above.

The common probe also works for a finite collection of mixed-prime comparisons whose largest indices $`B_i`$ have the same power of two in their factorizations. Set $`B=\mathop{\mathrm{lcm}}_i B_i`$. Then $`B/B_i`$ is odd, and for every index $`j`$ in comparison $`i`$ the integers $`B/j`$ and $`B_i/j`$ have the same parity. For any convex geometric average of these comparisons the exponent is consequently $`\sum_i\omega_i w_i\ge2`$. At each pole the averaged negative exponent has magnitude at most $`\max_i 1/n_i\le1/2`$, even when different comparisons use the same index. All bounds, including the compact variation lower bound linear in degree, are uniform on the simplex.

Finally enumerate the individual comparisons and the finite collections in both averaging results. At stage $`a`$ choose $`A`$ an even common multiple of all probe indices for the first $`a`$ entries, then $`l`$ sufficiently large for every one of their compact variations to exceed $`a`$, uniformly in the allowed weights. The resulting single Salem sequence may be chosen with increasing degrees and houses tending to two from below, by taking $`A`$ to infinity and using the root equation in the family construction.

## Bounded variation from two different powers of two

For this same family a geometric average of two consecutive dyadic comparisons can have uniformly bounded variation. Fix $`q\ge4`$ dyadic, take $`A`$ divisible by $`2q`$, and put $`m=q/2`$. For $`1/2<a<2/3`$ consider

```math
 F_a=\left(\frac{Q_q}{Q_m}\right)^{2a/q}
      \left(\frac{Q_{2q}}{Q_q}\right)^{(1-a)/q}
     =Q_q^{(3a-1)/q}\,Q_{2q}^{(1-a)/q}\,Q_m^{-2a/q}.
```

The total variation stays bounded as $`l`$ increases with $`A,q,a`$ fixed. The bound is uniform for $`a`$ in a closed subinterval of $`(1/2,2/3)`$. The exterior estimate above applies directly. For the compact estimate, write $`Q_j^S`$ in place of $`Q_j`$ in this balanced expression. The upper bound for compact variation is a constant times

```math
                 \int_0^\pi \sin^2\theta\,
                      |F_a(2\cos\theta)|\,d\theta .
```

For $`j=q,2q`$ let $`Z_j`$ be the zeros of $`\cos(A\theta/j)`$ on $`[0,\pi]`$. These two finite sets are disjoint since doubling an odd multiple of $`\pi/2`$ gives an odd multiple of $`\pi`$. For odd $`l`$ the inequality $`|\cos(lv)|\le l|\cos v|`$ follows from $`|\sin(lx)|\le l|\sin x|`$ by translation. The exact formula for $`Q_j^S`$ therefore gives

```math
 |Q_j^S(2\cos\theta)|\le C_{A,q}
          \big(\mathop{\mathrm{dist}}(\theta,Z_j)+H^{-1}\big)^{-j}.
```

The two numerator factors have envelope exponents $`3a-1<1`$ and $`2(1-a)<1`$ at their respective zero sets.

To bound the reciprocal denominator in each cell, put $`u=H\theta/m`$. After multiplying by $`\cos(A\theta/m)^m`$, its factorization into the $`m`$ lifted cosines gives factors proportional to $`\mathop{\mathrm{Re}}(e^{iu}b_h(\theta))`$, where

```math
 b_h(\theta)=1-\cos(A\theta/m)
            \exp\!\left(i\big(2\pi h-(A-1)\theta\big)/m\right),
                 \qquad 0\le h\lt m .
```

Indeed each such real part is $`\cos u-\cos(A\theta/m)\cos(d\theta/m+2\pi h/m)`$. For a zero of $`b_h`$ we must have $`A\theta/m=k\pi`$ and $`\exp(i(2\pi h-(A-1)\theta)/m)=(-1)^k`$. Combining these equations gives $`\exp(i(2\pi h+\theta)/m)=1`$, which on $`[0,\pi]`$ forces $`\theta=0`$ and $`h=0`$. This zero is simple since $`A>1`$. Consequently $`\sin^2\theta\prod_h |b_h(\theta)|^{-2a/q}`$ is uniformly bounded. Each $`b_h`$ has a continuously differentiable argument $`\psi_h`$ on the interval, using the one-sided argument of $`b_0(\theta)/\theta`$ at zero. Their first derivatives are bounded independently of $`l`$.

Partition $`[0,\pi]`$ into $`H`$ equal cells. For all sufficiently large $`l`$ the derivative of $`H\theta/m+\psi_h(\theta)`$ lies between $`H/(2m)`$ and $`2H/m`$. On each cell $`I`$, change variables in the cosine to get
```math
 \int_I|\cos(H\theta/m+\psi_h(\theta))|^{-a}\,d\theta
                         \le C_{A,q,a}H^{-1}.
```
Here $`a<1`$ and the integral of $`|\cos x|^{-a}`$ is bounded on intervals of bounded length. Hölder's inequality with $`m`$ equal exponents now gives the same $`O(H^{-1})`$ bound on each cell for the product of the $`m`$ cosine factors with individual exponent $`-2a/q=-a/m`$. The numerator $`|\cos(A\theta/m)|^a`$ from inverting the denominator is at most one.

It remains to sum the supremum of the numerator envelope on each cell times $`H^{-1}`$. Near each member of $`Z_q\cup Z_{2q}`$ only one envelope is unbounded. For its exponent $`b<1`$, the cells ordered by distance have total bound $`O(H^{b-1}\sum_{k=1}^{H} k^{-b})=O(1)`$. Away from these points the envelope is bounded. This proves the assertion.

The choice $`q=4`$ and $`a=3/5`$ distinguishes bounded variation from moment integrality on these very Salem polynomials. Take $`L>8`$. For $`j=2,4,8`$ the sum over the conjugates of $`\lambda`$ of the $`j`$th powers is $`2^j-2`$. Indeed $`S(u)=1-2u+O(u^{L+1})`$ for all sufficiently large $`l`$, so the logarithmic derivative gives $`2^j`$ before removing the two roots at one. This is also the first sum of the powered trace roots. In the expansion in $`u=1/z`$, the coefficient of $`u`$ in

```math
                    F_{3/5}^{10}=\frac{Q_4^2 Q_8}{Q_2^3}
```

is $`-2(2^4-2)-(2^8-2)+3(2^2-2)=-276`$. Hence the first coefficient of $`F_{3/5}`$ is nonintegral at five. Its coefficients even have unbounded denominators at five. If $`5^kF_{3/5}`$ had integral coefficients for a least $`k>0`$, its nonzero reduction modulo five would have zero tenth power, since the displayed rational function has integral series at infinity. This contradicts the integral domain property of $`\mathbb F_5[[u]]`$. Removing the constant term of the Cauchy transform cannot restore integral moments, since division by $`\sqrt{1-4u^2}`$ preserves bounded denominators at five.

In fact the entire open interval of rational weights fails this arithmetic test at $`q=4`$ if $`48\mid L`$ and $`l`$ is sufficiently large. For rational $`a`$ a positive integral power of $`F_a`$ has integral Taylor coefficients because it is a product of integer powers of monic normalized trace polynomials with constant term one. If the constant-subtracted Cauchy transform has integral moments, the preceding reduction argument forces $`F_a`$ itself to be integral at every prime. Its first coefficient is $`-60+54a`$, so $`54a\in\mathbb Z`$. The reduced denominator of such a rational number in $`(1/2,2/3)`$ must be divisible by three, since the divisors of 54 free of three are one and two.

Write $`F_4=(Q_4/Q_2)^{1/2}`$ and $`F_8=(Q_8/Q_4)^{1/4}`$ in this paragraph. Both are units over $`\mathbb Z_3[[u]]`$ by the coefficient recursion for roots of order prime to three. If $`a=r/s`$ in lowest terms and $`3\mid s`$, the identity $`(F_a/F_8)^s=(F_4/F_8)^r`$ would force the reduction of $`F_4/F_8`$ to be a cube. Indeed $`r`$ is coprime to three and the constant terms are one.

Test this necessary condition in the coordinate $`x`$ given by $`z=x+x^{-1}`$, so $`u=x/(1+x^2)`$. The normalized power polynomial $`x^d Q_j^S(x+x^{-1})`$, for fixed $`j=2,4,8`$, agrees in every fixed initial segment for all sufficiently large $`l`$ with

```math
                 G_j(x)=1-\frac{2^j x}{(1+x^{L/j})^j}.
```

To see this, the argument of $`C_j`$ in the exact trace formula becomes $`2x^{-(H-A)/j}(1+x^{2H/j})/(1+x^{L/j})`$. After normalization only its leading $`j`$th power contributes at bounded degrees, because $`d=H-A+1`$. The common factors $`x^d`$ and the removed pair cancel in the balanced ratios. Thus the fourth power of $`F_4/F_8`$ agrees in these segments with $`G_4^3/(G_2^2G_8)`$.

In characteristic three a cube has zero logarithmic derivative. For even $`j`$ one has $`2^j\equiv1\pmod3`$. Since $`3\mid L/8`$, the relevant logarithmic derivatives are

```math
       \frac{G_j'}{G_j}=-\frac{1}{(1+x^{L/j})^j-x}
                       \qquad(j=2,8)
                       \quad\text{in }\mathbb F_3[[x]].
```

They differ in degree $`L/8`$, because the denominator for $`j=8`$ has coefficient $`8\not\equiv0`$ at that degree and the denominator for $`j=2`$ has zero coefficient there. Consequently the logarithmic derivative of $`G_4^3/(G_2^2G_8)`$, which equals $`G_2'/G_2-G_8'/G_8`$ in this characteristic, does not vanish. This finite witness rules out a cube for all sufficiently large $`l`$. It excludes integral moments for every rational weight in the stated open interval while the variation bound holds throughout it.
