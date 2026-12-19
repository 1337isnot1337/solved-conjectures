# A common range above the degree for every column

[Goodman project](README.md) · [Three gaps](diagonal.md) · [Inverse transport](inverse.md)

Let $`f`$ be analytic and univalent in the disk, with
$`f(0)=0`$, $`f'(0)=1`$. Use $`J_{p,k}`$ and the positive sharp
Koebe weights $`C_{p,k}(n)`$ of the [determinant formula](diagonal.md).
The following estimate holds for every $`n>p\ge k\ge1`$:

```math
 |J_{p,k}|\le C_{p,k}(n)
 \quad\text{if}\quad n-p-1\le p/200
 \quad\text{or}\quad n-k-1\le p/64 .
\tag{1}
```

Thus the proposed Goodman bound holds for every polynomial of degree
at most $`p`$ in $`f`$ at every $`n`$ in the first range. The ratios
in (1) are convenient sufficient conditions. No optimality of those
conditions is asserted.

## 1. A divided difference

Put $`s=n-p`$, $`d=p-k`$, $`U(z)=f(z)/z`$ and define at the origin

```math
 \Gamma(z,y)=U(z)U(y)\frac{z-y}{f(z)-f(y)},\qquad
 F(z,w)=\frac{U(z)^p}{U(-w)^p}
         \frac{\Gamma(z,-w)}{\Gamma(-w,-w)} .
```

All the series have constant term one. Since $`F(z,-z)=1`$, the
following quotient is a power series:

```math
 J_{p,k}=[z^{s-1}w^d]\frac{F-1}{z+w}.
\tag{2}
```

Indeed $`\Gamma(y,y)=U(y)^2/f'(y)`$. Expand first in $`w`$, allowing
Laurent coefficients in $`z`$. The subtracted $`1/(z+w)`$ does not
contribute. The other term is

```math
 \frac{F}{z+w}=\frac{U(z)^p}{z}U(-w)^{-p-1}f'(-w)
      \sum_{i\ge0}\frac{f(-w)^i}{f(z)^i}.
```

For $`0\le i\le d`$, writing $`l=p-i`$, the required coefficient
from the factors depending on $`w`$, apart from $`(-1)^i`$, is

```math
 [w^{l-k}] U(-w)^{-l-1} f'(-w)
 =\frac{k}{l}[w^{l-k}]U(-w)^{-l}=D_{l,k}.
```

The first equality is differentiation, and the second is Lagrange
inversion for $`H=-f^{-1}(-v)`$. The resulting sum is exactly the
lower expansion for $`J_{p,k}`$.

Write $`B=\log F`$, $`E=z\partial_z+w\partial_w`$ and set

```math
 X=\frac{\partial_z B}{2p},\qquad
 Y=\frac{\partial_w B}{2p},\qquad
 Z=\frac{E B}{2p(z+w)} .
```

The last quotient is regular because $`B(z,-z)=0`$. By homogeneity,

```math
 \frac{s+d}{2p}J_{p,k}=[z^{s-1}w^d]F Z .
\tag{3}
```

By rotation suppose $`[z^2]f=2A\ge0`$, and set $`x=1-A`$.
All three series $`X,Y,Z`$ have constant term $`A`$.

## 2. Uniform bounds on logarithmic coefficients

We may use [slit maps and their driving directions](inverse.md).
Then $`\int_0^1\lambda_t\,dt=A`$ and
$`\int_0^1|1-\lambda_t|^2dt=2x`$. Estimates on the final Taylor
coefficients pass to limits. For each $`m\ge2`$ put

```math
 T_m=(1+1/p)3^{m-1}.
```

Every single coefficient $`b`$ of total degree $`m-1`$ in any
of $`X,Y,Z`$, with Koebe value $`b^K`$, satisfies

```math
 |b|, |b^K|\le T_m,\qquad
 |\Im b|\le T_m\sqrt{2m^3 x},\qquad
 |\Re b-b^K|\le T_m m^3 x .
\tag{4}
```

Here is a derivation including the effects of the divided difference.
Write $`f_t=w_t/t`$ in the radial equation, with $`f_1=z`$,
$`f_0=f`$. A dot means differentiation in the direction of
decreasing $`t`$. Directly,

```math
\begin{aligned}
 \dot f_t &=\frac{2\lambda_t f_t^2}{1+\lambda_t t f_t},
 \\ -\partial_t\log U_t&=
    \frac{2\lambda_t f_t}{1+\lambda_t t f_t},
 \\ -\partial_t\log\Gamma_t(z,y)&=
 \frac{2\lambda_t^2 t f_t(z)f_t(y)}
      {(1+\lambda_t t f_t(z))(1+\lambda_t t f_t(y))}.
\end{aligned}
```

Expand the right sides as geometric series and iterate the integral
equations. At any fixed degree this terminates. Each term of total
degree $`m`$ in either logarithm is a signed positive integral of a
product of $`m`$ directions. At each integration variable $`t`$, a
direction of multiplicity $`r`$ has the factor $`t^{r-1}`$. This is
immediate for the first two equations, and in the third the extra
$`t`$ accounts for the initial two directions. The equations impose
only order restrictions on the integration variables.

After removing the phase and normalizing a term to mass one, each
time has density at most $`m`$. Indeed replace every factor
$`t^{r-1}`$ by the volume for $`r-1`$ additional variables below
$`t`$. The inequalities on the resulting $`m`$ independent uniforms
restrict only their ranks. A mixture of their order statistics has
density at most $`m`$. By telescoping the product $`V`$ of directions
and using Cauchy–Schwarz,

```math
 \mathbb E|1-V|^2\le 2m^3 x,\qquad
 \mathbb E(1-\Re V)\le m^3 x .
```

To bound total mass, take all signs positive and all directions
one. The majorizing flow $`g_t`$ solves
$`\dot g_t=2g_t^2/(1-tg_t)`$. Its endpoint is
$`g_0=z(1-3z)^{-2/3}`$. For example $`u=t g_t`$ satisfies
$`t\,du/dt=u(1-3u)/(1-u)`$, so $`u(1-3u)^{-2/3}/t`$ is constant.
The positive series for the second equation at the endpoint is
$`\log(g_0/z)`$. The third, summed over all bidegrees at each total
degree by setting $`y=z`$, gives $`\log g_0'-2\log(g_0/z)`$.
Indeed its derivative along the majorizing flow is
$`2t g_t^2/(1-tg_t)^2`$. Hence the respective total masses at degree
$`m`$ are

```math
 \frac{2\cdot3^{m-1}}m,\qquad \frac{3^{m-1}-1}m .
```

For $`X,Y`$ only one of the two pure $`p\log U`$ terms in $`B`$
contributes. The two terms from $`\Gamma`$ together contribute at
most twice the second mass, before multiplying by $`m/(2p)`$.
This gives (4). For $`Z`$, each coefficient of the quotient of a
homogeneous polynomial by $`z+w`$ can be written as an alternating
sum starting from either end of the coefficient list. The two
lists used are complementary, by divisibility. Choose the one with
smaller total mass. Its mass is at most half of that for the entire
degree of $`B`$. This gives (4) for $`Z`$ as well.

## 3. Ratios of successive coefficients

Put $`c_{ij}=[z^iw^j]F`$. Suppose $`R=s-1+d\le p/64`$.
For $`R=0`$ the result follows immediately from (3).
Otherwise $`p\ge64`$. First take $`3/4\le A\le1`$.
For $`i+j\le R`$ consider, whenever the numerator index in the
prefactor is positive,

```math
 u_{ij}=\frac{i c_{ij}}{2p c_{i-1,j}},\qquad
 v_{ij}=\frac{j c_{ij}}{2p c_{i,j-1}} .
```

We will show inductively that all these ratios exist. Each ratio
$`a`$ and its real Koebe counterpart $`a^K`$ satisfy

```math
 |a-A|, |a^K-1|\le1/8,\quad
 |\Im a|\le(2/5)\sqrt x,\quad
 |\Re(a-a^K)+x|\le 3x/4 .
\tag{5}
```

Since $`\Re a\ge5/8`$, these inequalities give
$`|a|\le\Re a+(\Im a)^2/(2\Re a)\le a^K`$.

The base ratios equal $`A`$. For $`u_{ij}`$ use
$`\partial_z F=2p F X`$ and divide its coefficient of bidegree
$`(i-1,j)`$ by $`2p c_{i-1,j}`$. The resulting expression is

```math
 \frac{[z^I w^J]F X}{c_{IJ}},\qquad I=i-1,\quad J=j .
\tag{6}
```

The corresponding expression uses $`Y`$ at $`(i,j-1)`$ for the
other ratio. We will also use (6) with $`Z`$ at $`(s-1,d)`$
after proving (5). In each case the constant term supplies $`A`$.
The term of bidegree $`(u,v)`$ with $`u+v=m-1\ge1`$ supplies the
coefficient $`b`$ in (4) times $`c_{I-u,J-v}/c_{IJ}`$. Omit
negative indices. By walking down one coordinate at a time, the
last ratio is a product of $`m-1`$ previously controlled reciprocals
and the real factor

```math
 \frac{I!J!}{(I-u)!(J-v)!(2p)^{m-1}}.
```

Here the numerator indices of all ratios used have sum at most
$`I+J`$. At fixed $`m`$ the sum of the real factors is at most
$`((I+J)/(2p))^{m-1}`$, by the binomial theorem.

### Error in one product

For any previously controlled ratio let $`r=5/(8a)`$.
Both $`r,r^K`$ have modulus at most one. From (5),

```math
 |\Im r|\le(16/25)\sqrt x,\qquad
 |\Re r-r^K|\le(5/2)x .
```

For the real estimate, put $`b_0=\Re a`$. Replacing
$`\Re(1/a)`$ first by $`1/b_0`$ costs at most
$`(\Im a)^2/b_0^3`$, and the remaining change is at most
$`(7/4)x/(b_0 a^K)`$. After multiplying by $`5/8`$ the sum
is at most $`(5/2)x`$.

For a product of factors of modulus at most one with real reference
values of modulus at most one, suppose the imaginary parts are
bounded by $`L_i\sqrt x`$ and the real differences by $`M_i x`$.
Multiplication gives bounds $`(\sum L_i)\sqrt x`$ and
$`(\sum M_i+\sum_{i\lt j}L_iL_j)x`$ respectively, by induction.
Apply this to $`b/T_m`$ and the $`m-1`$ normalized reciprocals.
The two constants are bounded by

```math
\begin{aligned}
 &\sqrt{2m^3}+\tfrac{16}{25}(m-1)\le\tfrac32 m^2,
 \\ &m^3+\tfrac52(m-1)+\tfrac{16}{25}(m-1)\sqrt{2m^3}
             +\tfrac{128}{625}(m-1)(m-2)\le 2m^3 .
\end{aligned}
```

For example, use $`m-1\le m^2/4`$ and
$`(m-1)/m^{3/2}\le2/(3\sqrt3)`$ for $`m\ge2`$.

### Summing the errors

Restoring the factors $`8/5`$ and $`T_m`$ gives the common
majorant $`(65/64)q^{m-1}`$ at degree $`m-1`$, where
$`q=3(8/5)/128=3/80`$. The three required bounds follow from

```math
\begin{aligned}
 \frac{65}{64}\frac q{1-q}&\lt\frac18,
 \\ \frac{65}{64}\frac32\left(\frac{1+q}{(1-q)^3}-1\right)
 &\lt\frac25,
 \\ \frac{65}{64}2\left(\frac{1+4q+q^2}{(1-q)^4}-1\right)
 &\lt\frac34 .
\end{aligned}
```

These are the geometric sums with multipliers $`1,3m^2/2,2m^3`$
from $`m=2`$ onward. This proves (5) for the next ratio, so its
numerator is nonzero and the induction proceeds. In particular
$`|c_{IJ}|\le c^K_{IJ}`$ throughout the triangle. Applying (5)
also to (6) with $`Z`$, and using (3), proves (1) in this case.

### Smaller second coefficient

If $`A\lt3/4`$, compare coefficients directly with their Koebe
values, starting from $`c_{00}=1`$. For (6) use the numerator
alone and divide instead by $`c^K_{IJ}`$. The induction hypothesis
bounds the modulus of each contributing $`c_{I-u,J-v}`$ by its
Koebe value. All Koebe reciprocals are at most $`8/7`$, so the
same absolute sum gives at most $`A+1/8\le7/8`$. The corresponding
Koebe ratio is at least $`7/8`$. This proves the coefficient
comparison in the same order without dividing by any unknown
coefficient. Apply the argument once more to $`Z`$ for (3).

## 4. The remaining columns

For $`r_0=s-1\le p/200`$ suppose $`r_0+d>p/64`$. Then
$`d>(200/64-1)r_0`$. Use the [upper pairing criterion
(2)](diagonal.md) with $`j\ge p+1`$, $`1\le r\le r_0`$.
There $`L\ge d+2`$, $`(M+1/\sqrt r)/N\le2`$, and

```math
 \frac{j(j+1)}{(j+2-r)(j+1-r)}
 \le (1-1/200)^{-2}.
```

Thus (2) holds since $`2(200/199)^2\lt200/64-1`$.
If there is no pair the inverse bound suffices. This proves (1)
and the asserted simultaneous range.
