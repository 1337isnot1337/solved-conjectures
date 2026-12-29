# Isolating a reciprocal polynomial by consecutive trace sections

Let $`Q\in\mathbb Z[t]`$ be monic of degree $`d\ge2`$ and set $`P(X)=X^dQ(X+X^{-1})`$. Define the trace polynomials by $`D_j(X+X^{-1})=X^j+X^{-j}`$, including $`D_0=2`$ and $`D_{-j}=D_j`$. Write $`C_j`$ for the remainder of $`D_j`$ modulo $`Q`$ and $`G_j=(D_j-C_j)/Q`$. For $`n\ge d`$ the [canonical quadratic section](every-reciprocal-unit-as-a-factor-of-a-separated-quadratic-section.md) is
```math
 S_n(X)=X^{2n}-X^n C_n(X+X^{-1})+1
       =X^{n-d}P(X)G_n(X+X^{-1}).
```

Every $`2d`$ consecutive sections starting at $`n\ge d`$ generate the ideal $`(P)`$ in $`\mathbb Z[X^{\pm1}]`$. The bound is sharp even for a fixed $`Q`$. At every prime there are arbitrarily late windows of length $`2d-1`$ whose reduced quotients have a common zero. Over $`\mathbb Q`$, if $`P`$ is irreducible and noncyclotomic, $`d+1`$ consecutive sections already have greatest common divisor $`P`$.

## A finite algebra for simultaneous zeros

For any field $`k`$ and $`b\in k`$, let $`f(z)=P(z)(z^2-bz+1)`$, $`m=2d+2`$, and $`A=k[z]/f`$, reducing coefficients to $`k`$. The element $`z`$ is invertible. Write $`\ell`$ for the coefficient of $`z^{m-1}`$ in the representative of degree less than $`m`$. Then
```math
 G_n(b)=\ell\big(z^{n+d-1}(z^2-1)\big).
```

Indeed, summing the trace recurrence gives $`\sum_{n\ge0}D_n(t)u^n=1+(1-u^2)/(1-tu+u^2)`$. Put $`v=u+u^{-1}`$. The difference between $`1/(v-t)`$ and its remainder modulo $`Q(t)`$ is $`Q(t)/(Q(v)(v-t))`$, since $`(Q(v)-Q(t))/(v-t)`$ is a polynomial of degree less than $`d`$ in $`t`$. It follows that
```math
 \sum_{n\ge0}G_n(b)u^n
  =\frac{u^d(1-u^2)}{P(u)(1-bu+u^2)}.
```
Reciprocity and the monic recurrence for $`f`$ give $`\sum_{j\ge0}\ell(z^j)u^j=u^{m-1}/f(u)`$. Shifting by $`d+1`$ and $`d-1`$ proves the formula. These shifts discard only zero coefficients.

Let $`B`$ be the degree-less-than-$`m`$ representative of $`z^{n+d-1}(z^2-1)`$. For $`1\le s<m`$, the $`s`$ evaluations starting at $`n`$ all vanish precisely when $`\deg B\le m-1-s`$. Indeed, a vanishing leading coefficient makes the next multiplication by $`z`$ an ordinary shift, exposing the next coefficient. The involution $`z\mapsto z^{-1}`$ in $`A`$ gives
```math
 B(z)B(z^{-1})=4-t^2,\qquad t=z+z^{-1}.
```
The element $`t`$ has minimal monic relation $`(t-b)Q(t)`$. To see this, present $`A`$ as the quotient of $`(k[t]/((t-b)Q(t)))[z]`$ by $`z^2-tz+1`$. The presentation maps onto $`A`$, and both sides have dimension $`2d+2`$. The quadratic quotient is free over the trace algebra, including in characteristic two and at repeated roots.

For $`s=2d`$, the polynomial $`B`$ would be at most linear. Its product with its reversal would be at most linear in $`t`$. This contradicts the quadratic identity in a trace algebra with minimal relation of degree $`d+1\ge3`$. In particular, no maximal ideal of $`\mathbb Z[t]`$ can contain the $`2d`$ quotients, as evaluation in its residue field would give such a common zero. They generate the unit ideal over the integers. Substitution $`t=X+X^{-1}`$ and multiplication by the displayed units and $`P`$ prove the section ideal formula.

## Which shorter windows can fail

For $`d+1\le s\le2d-1`$ there is an exact period criterion. A window starting at $`n\ge d`$ vanishes at $`b`$ precisely when, for some $`0\le j\le2d-1-s`$ and $`\epsilon\in\{1,-1\}`$,
```math
 \frac{f(z)}{\gcd(f(z),z^2-1)}\ \mid\ z^{n+d-1-j}-\epsilon
 \quad\text{in } k[z].
```
Indeed $`\deg B\le2d+1-s\le d`$ makes its norm a polynomial of degree at most $`d`$ in $`t`$. Hence the norm identity holds in the Laurent polynomial ring itself. Every nonzero root of $`B`$ must be a root of $`z^2-1`$. These roots are fixed by inversion, so each multiplicity in the norm is twice its multiplicity in $`B`$. This argument also covers the double root in characteristic two. Consequently $`B=\epsilon z^j(z^2-1)`$ with $`\epsilon^2=1`$. The degree gives the range of $`j`$ and cancellation modulo $`f`$ gives the displayed criterion. Conversely that divisibility gives a representative of the required degree.

Over characteristic zero, an irreducible noncyclotomic $`P`$ supplies a nontorsion root that survives the cancellation. The exponent in the criterion is positive. This proves the rational greatest common divisor assertion by passing to the algebraic closure. Since all $`S_n`$ have constant term one, it holds in the ordinary polynomial ring as well.

For sharpness over the integers, take $`b=0`$ in any prime field. In the finite ring $`A`$ the unit $`z`$ has finite order $`h`$. For $`s=2d-1`$ take $`j=0`$ and arbitrarily large $`n`$ with $`n+d-1`$ a multiple of $`h`$. The criterion gives the common zero $`b`$. A root of $`X^2+1`$ in the algebraic closure lifts this zero to the Laurent section quotients. Thus no smaller universal window generates $`(P)`$ over the integers.

## Three sections with a unique outermost root

Write $`a_n`$ for the coefficient of $`t^{d-1}`$ in $`C_n`$. Remainder division in the trace recurrence gives
```math
 G_{n+1}=tG_n-G_{n-1}+a_n.
```
Thus a nonzero $`a_n`$ isolates $`P`$ over $`\mathbb Q`$ using the three sections centered at $`n`$. Suppose $`P`$ is irreducible and has a unique root $`z_*`$ of largest modulus $`R>1`$, as holds for a Salem polynomial. With $`t_i=z_i+z_i^{-1}`$ ranging over the roots of $`Q`$, Lagrange interpolation gives $`a_n=\sum_i D_n(t_i)/Q'(t_i)`$. Consequently $`a_n=z_*^n/Q'(t_*)+o(R^n)`$ is nonzero for all sufficiently large $`n`$. This gives a bounded window for every such degree. These identities recover the prescribed factor exactly. Deriving a degree-independent lower bound for its positive logarithmic measure requires a further estimate.

## Two consecutive sections

For irreducible noncyclotomic $`P`$ the excess in $`\gcd(S_n,S_{n+1})/P`$ has total degree at most $`2d-2`$ for every $`n\ge d`$. Thus $`P`$ always has multiplicity one in the gcd. Assume further that there is a unique root $`z_*`$ of maximum modulus $`R\le B`$. Write $`R_2`$ for the second largest modulus, counting individual roots, and $`\Delta=\log(R/R_2)`$. Then
```math
 n\Delta\ge K_B d^2\quad\Longrightarrow\quad \gcd_{\mathbb Q[X]}(S_n,S_{n+1})=P
```
for a constant depending only on $`B`$. In a bounded-measure Salem family $`R_2=1`$ and $`M(P)=R`$. Dobrowolski's lower bound gives $`d\log R\to\infty`$, so the conclusion holds throughout $`d^3\le n\le2d^3`$ at sufficiently large trace degree. [Dobrowolski's bound, Smyth's survey](https://www.maths.ed.ac.uk/~chris/papers/Smyth240707.pdf).

The consecutive trace identity $`D_{n+1}^2+D_n^2-tD_nD_{n+1}=4-t^2`$ follows from the Laurent representation. Set $`K=C_{n+1}^2+C_n^2-tC_nC_{n+1}+t^2-4`$. Substitution $`D_j=C_j+QG_j`$ shows that $`Q`$ divides $`K`$ and that $`\gcd(G_n,G_{n+1})`$ divides $`K/Q`$. If $`K=0`$, then $`U=C_{n+1}(t)-zC_n(t)`$ has Laurent norm $`4-t^2`$. The root and multiplicity argument above gives $`U=\epsilon z^k(z-z^{-1})`$ for an integer $`k`$ and $`\epsilon=\pm1`$. Subtracting $`U`$ from its reversal gives $`C_n=-\epsilon D_{|k|}`$ where $`|k|<d`$. At a root $`a`$ of $`P`$ this would imply $`a^n=\pm a^{\pm|k|}`$, contradicting nontorsion. Thus $`\deg(K/Q)\le d-1`$. Bézout over $`\mathbb Q[t]`$ survives Laurent substitution and gives the claimed degree bound after clearing powers of $`X`$.

For the quantitative assertion we can assume $`n\Delta`$ exceeds a sufficiently large multiple of $`d^2`$. Reciprocity gives $`R_2\ge1`$. The [evaluation determinant estimate](every-reciprocal-unit-as-a-factor-of-a-separated-quadratic-section.md#size-of-the-section-and-of-its-complementary-factor) bounds the Laurent coefficients of the middle block by $`R^n\exp(O_B(d^2))`$. Each root $`\gamma`$ of $`S_n`$ with $`r=|\gamma|\ge1`$ therefore satisfies $`r^{n-d+1}\le1+(2d-1)R^n\exp(O_B(d^2))`$. Since $`\Delta\le\log B`$, taking the multiple sufficiently large gives house at most $`2B`$.

Suppose an additional irreducible factor $`H`$ occurs. Its degree is at most $`2d-2`$. Choose a root $`|\gamma|\ge1`$ of $`H`$ and put $`b=\gamma+\gamma^{-1}`$. For the Lagrange weights $`L_i(b)=\prod_{j\ne i}(b-t_j)/Q'(t_i)`$ we have
```math
 \max_i |L_i(b)|\le \exp(O_B(d^2)),\qquad |L_*(b)|\ge\exp(-O_B(d^2)).
```
Indeed, the integral nonzero discriminant of $`Q`$ bounds the inverse derivatives, since all trace differences are bounded in terms of $`B`$. For the lower bound, the nonzero algebraic integer $`P(\gamma)`$ has absolute norm at least one, with every conjugate value bounded by $`(3B)^{2d}`$. Consequently $`|P(\gamma)|\ge(3B)^{-4d^2}`$. Use $`Q(b)=\gamma^{-d}P(\gamma)`$ and the upper bound on $`|(b-t_*)Q'(t_*)|`$.

At $`j=n,n+1`$ the two equations give
```math
 \gamma^j+\gamma^{-j}
 =\sum_i L_i(b)D_j(t_i)
 =L_*(b)z_*^j\big(1+O(\exp(C_Bd^2-j\Delta))\big).
```
The reciprocal $`z_*^{-j}`$ obeys the same error bound. The first equation yields $`|\gamma|^n\ge\exp(n\log R-O_B(d^2))`$, so each $`\gamma^{-j}`$ can be absorbed into the relative error. Dividing gives $`|\gamma-z_*|\le\exp(C'_B d^2-n\Delta)`$. The nonzero integer resultant of $`H,P`$ is the product of all conjugate root differences, each at most $`3B`$. Thus $`|\gamma-z_*|\ge(3B)^{-4d^2}`$, a contradiction for sufficiently large $`K_B`$.

With tied outermost moduli, apply the [bounded-degree factor exclusion](every-reciprocal-unit-as-a-factor-of-a-separated-quadratic-section.md#an-effective-lower-bound-on-all-other-factor-degrees) to the first section with degree threshold $`2d`$. Every additional common factor is below that threshold. This gives an effective progression of two-section isolation in every reciprocal signature. For representatives with pairwise nontorsion conjugate ratios the same exclusion holds for all sufficiently late exponents.

## Integral representations of powers at half the degree

Let $`\alpha`$ have monic irreducible reciprocal noncyclotomic polynomial $`P`$ of degree $`2d`$. Suppose an integral Laurent polynomial represents a power of $`\alpha`$. After dividing by a monomial, write $`A(X)=\sum_{i=0}^w a_iX^i`$ with $`a_0a_w\ne0`$ and $`A(\alpha)=\alpha^n`$. Inversion is an automorphism of $`\mathbb Q(\alpha)`$, so $`A(X)A(X^{-1})-1`$, viewed as a polynomial in $`t=X+X^{-1}`$, is divisible by $`Q(t)`$. At width $`w<d`$ the Laurent norm must be identically one, so only the monomial $`X^n`$ can occur. At $`w=d`$ write $`c=a_0a_d`$ and $`p_d=[X^d]P`$. The outer and constant coefficients give
```math
 A(X)A(X^{-1})=1+cQ(t),\qquad \sum_{i=0}^d a_i^2=1+c p_d.
```

A width-$`d`$ representation forces $`|p_d|\ge3`$. Put $`a=|a_0|`$, $`b=|a_d|`$ and $`I=\sum_{i=1}^{d-1}a_i^2`$. The sign of $`p_d`$ agrees with that of $`c`$. For $`|p_d|=1`$ we get $`(a-b)^2+ab+I=1`$, forcing $`a=b=1`$ and $`I=0`$. Then $`P=X^{2d}\pm X^d+1`$ has only roots of unity. For $`|p_d|=2`$ the identity is $`(a-b)^2+I=1`$. If $`I=0`$, then $`P=(X^d\pm1)^2`$. Otherwise $`a=b`$ and the interior of $`A`$ is a single monomial with coefficient $`\pm1`$. At every root of $`X^d=-a_0/a_d=\pm1`$ the endpoints cancel, leaving $`|A|=1`$. Thus $`X^d+a_0/a_d`$ divides $`P`$, contradicting irreducibility. The sum of squares rules out $`p_d=0`$.

Bounded $`|cp_d|`$ gives a uniform Lehmer gap in the width-$`d`$ family. The number of terms of $`A`$ is at most $`1+|cp_d|`$ and that of $`P`$ is at most $`(1+|cp_d|)^2+1`$. Dobrowolski's lower bound depends only on this number. [Dobrowolski's theorem](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/mahlers-measure-of-a-polynomial-in-function-of-the-number-of-its-coefficients/CFCD66A9EDEBC929207D25C37AC4FB07).

For fixed $`P`$ with a root on the unit circle there are only finitely many width-$`d`$ representations up to monomial shifts. The trace of that root is a simple root of $`Q`$ in $`(-2,2)`$. Thus $`Q`$ takes both signs on $`[-2,2]`$. The identity $`1+cQ(2\cos\theta)=|A(e^{i\theta})|^2\ge0`$ bounds $`c`$ in terms of the positive and negative extrema of $`Q`$. The sum of squares bounds every coefficient, and a fixed normalized $`A`$ represents at most one exponent since $`\alpha`$ has infinite order. A width-$`d`$ representation has not been established for a general small-measure unit.

For Lehmer's degree-ten polynomial the central coefficient is $`-1`$. Consequently any nonmonomial Laurent representative of a power of Lehmer's number needs exponent width at least six. The [exact checks](verify_consecutive_trace_sections.gp) also cover repeated trace factors in finite characteristic, the period criterion, and the rational degree bound.

## Three selected exponents suffice integrally in every degree

For every irreducible noncyclotomic $`P`$ as above and every lower bound on the exponents, one can choose $`n,n+1,\ell`$ beyond that bound so that the three sections generate $`(P)`$ in $`\mathbb Z[X^{\pm1}]`$. The first two exponents can be any adjacent pair isolating $`P`$ over $`\mathbb Q`$. The third runs through an effective arithmetic progression and can be arbitrarily far beyond them.

Indeed, choose such an $`n>d`$ by the two-section result and let $`T=\mathbb Z[t]/(G_n,G_{n+1})`$. The integral resultant of the two monic quotient polynomials is a nonzero integer annihilating $`T`$. Since $`G_n`$ is monic, $`T`$ is a finite ring. If it is zero the first pair already suffices. Otherwise put $`A=T[z]/(P(z)(z^2-tz+1))`$. Its element $`z`$ is a unit of finite, computable order $`L`$. The monic recurrence and leading-coefficient formula used above remain valid over $`T`$. As $`G_d=1`$, they give
```math
 G_{d+jL}=1\quad\text{in } T,\qquad j\ge0 .
```
Consequently $`G_\ell-1`$ is an integral polynomial combination of the first two quotients for every $`\ell=d+jL`$. The three quotients generate the unit ideal, proving the claim by Laurent substitution. In the bounded Salem case the first pair may be taken from the cubic window in all sufficiently large degrees. The sharp $`2d`$ lower bound earlier concerns windows of consecutive exponents with every starting index permitted.
