# Controlling low frequencies by exact moment polynomials

This proves (2) of the [main proof](PROOF.md). Our variables are
$`m,a,b`$ in the [class recurrence](CLASS.md), and $`S=\sqrt V`$ is the
standard deviation. Use reversal to take $`a\ge b`$ and write
$`d=a-b,\ p=m+b,\ n=2p+d`$. Even when $`p`$ is fixed, $`d`$ can be
arbitrarily large.

The central calculation concerns the coefficients $`B_j`$ defined by

```math
 B(t)=\mathbb E\exp\big((X-\mu)t-Vt^2/2\big)=\sum_{j\ge0}B_jt^j .
```

Thus $`B_0=1,\ B_1=B_2=0,\ B_3=K`$. The key point is that the
higher $`B_j`$ can be interpolated on a much smaller domain than the
degree of an uncentered moment would suggest. The cancellation of the
first two coefficients controls the degree. We use exact arithmetic for
all interpolations.

## 1. Degree bounds

Before imposing any ordering of $`a,b`$, put $`x=(m,a,b)`$ and define

```math
 Dg(x)=2m\big(g(x)-g(x-e_m)\big)
       +a\big(g(x)-g(x-e_a)\big)+b\big(g(x)-g(x-e_b)\big).
```

This operator is diagonal on the basis of products of falling
factorials $`m^{\underline i}a^{\underline j}b^{\underline k}`$, with
eigenvalue $`2i+j+k`$. On polynomials with zero constant term its
inverse preserves upper bounds on total degree and on degree in each
variable separately. Indeed the change between falling factorials
and powers never increases any individual degree.

**Claim.** $`B_r`$ is a rational polynomial of total degree at most
$`L_r=r+\lfloor r/3\rfloor`$ and degree in $`a`$ at most $`r`$.

For a deletion $`i`$ let $`c`$ denote the child and put

```math
 C_i(t)=\exp\big(\delta_i t+(V_c-V)t^2/2\big)U_l(t),
 \qquad U_l(t)=\frac{\sinh(lt/2)}{l\sinh(t/2)}.
```

Here $`\delta_i=\mu_{\rm br}-\mu`$ and $`l=1,1,2n-2`$ for a positive
fixed point, a negative fixed point and a transposition respectively.
The factor $`U_l`$ is the moment generating function of the centered
discrete uniform of width $`l`$. Each coefficient of order $`h`$ is a
polynomial in $`l`$ of degree at most $`h`$, by dividing the two series
after removing the linear factors. We use this polynomial
interpretation also at parameter values where a branch is absent.

Write $`C_{i,h}=[t^h]C_i(t)`$. Since $`\delta_i`$ is linear and
$`V_c-V`$ is at most quadratic, $`\deg C_{i,h}\le h`$. In the branch
deleting a positive fixed point, $`\delta_i=-2m/3-b/2`$ is independent of
$`a`$, $`l=1`$ and $`V_c-V`$ is at most linear in $`a`$. In this branch
$`\deg_a C_{i,h}\le\lfloor h/2\rfloor`$.

Let $`w_m=2m,\ w_a=a,\ w_b=b`$. Conditioning in the recurrence
gives, for $`r\gt 0`$,

```math
 D B_r(x)=\sum_{i} w_i \sum_{h=1}^r C_{i,h}(x)B_{r-h}(x-e_i).
\tag{M1}
```

For $`h=1,2`$ we have $`\sum_i w_i C_{i,h}=0`$ by the mean and
variance identities. For these two terms subtract $`B_{r-h}(x)`$ from
each child factor. This saves a degree, since the difference of a
polynomial and its unit translate has total degree at most one less.
Inductively the degree of the contribution is at most

```math
 \begin{cases}
  h+L_{r-h}, &h=1,2,
  \\ 1+h+L_{r-h}, & h\ge3.
 \end{cases}
```

Both are at most $`L_r`$. For degree in $`a`$ one may use (M1) without
the subtraction. When $`i=a`$ use $`1+\lfloor h/2\rfloor\le h`$,
and otherwise the factor $`w_i`$ is independent of $`a`$. This gives the
bound $`r`$. The right side has zero constant term, so polynomial
inversion of $`D`$ constructs a solution with these bounds and value zero
at the origin. It agrees with the desired function on the whole
nonnegative lattice by rank induction, since (M1) determines each new
value there. This proves the claim. Substitution $`a=b+d`$ preserves
the total bound and gives degree at most $`r`$ in $`d`$.

## 2. A table of upper bounds

Set $`R=78,\ D_*=104,\ A=48,\ W=900V`$. The program
[moments.cpp](moments.cpp) outputs integer triples $`p,r,H_{p,r}`$
for $`8\le p\le48,\ 3\le r\le78`$. Its last row of parameters
$`p=48`$ covers all $`p\ge48`$. Its meaning is

```math
 \frac{4^r|B_r|}{S^r}\le\frac{H_{\min(p,48),r}}{10^{24}}.
\tag{M2}
```

Only rows $`p\ge14`$ enter the proof.

### Integer evaluations

On the simplex $`m+b+d\le D_*`$ and its extension
$`m+b\lt 48,\ m+b+d\le125`$ the program first evaluates

```math
 G_r=P(1)\,30^r r! B_r,\qquad 0\le r\le R.
```

In particular $`G_0=n!/(m!a!b!)`$. The array is constructed in
lexicographically increasing $`(m,b,d)`$. Reducing $`a`$ at $`d=0`$ calls
the reversal of the child with one fewer negative fixed point.
Negating its centered random variable multiplies each child entry of
odd order by $`-1`$. Every other child is earlier in the same order
without reversal. All child indices remain in the grid.

Multiplication of exponential generating functions uses the binomial
convolution $`(u*v)_i=\sum_j\binom ij u_{i-j}v_j`$. For each branch
convolve its child entries with the derivatives at zero of

```math
 \exp\big(30\delta_i t+(W_c-W)t^2/2\big).
```

They start at $`1,30\delta_i`$ and satisfy
$`h_k=30\delta_i h_{k-1}+(k-1)(W_c-W)h_{k-2}`$, by differentiation.
The transposition branch also uses the **sum** of the powers of
$`\pm15,\pm45,\ldots,\pm15(2n-3)`$. These are the 30-scaled,
centered box values. Using the sum includes the multiplicity
$`2n-2`$. Now add the three contributions without probability weights,
since we are computing class sums. The program checks the class size,
vanishing of orders one and two, and the formula for $`B_3`$ everywhere.

Let $`F=(2D_*)!`$. Every grid point has $`n\le2D_*`$.
Replace the stored $`G_0`$ by $`F/P(1)`$, checking exact division.
After this operation, multiplying the new entry zero by the entry
at $`r\gt 0`$ gives $`F\,30^r r!B_r`$.

### Interpolation and comparison

For degree at most $`L`$ we interpolate in ordinary powers by evaluating
on the integer simplex of size $`L`$. For one variable the divided
differences at consecutive integers are obtained by replacing entries
$`v_k`$ with $`(v_k-v_{k-1})/j`$ for $`k`$ descending from the end to
$`j`$, for $`j=1,2,\ldots`$. This gives the coefficients in the falling
factorial basis. Take all coordinate passes in this basis first.
The coefficient with indices $`i,j,k`$ uses only the grid box up to
$`(i,j,k)`$, which lies in the simplex when $`i+j+k\le L`$. Terms with
larger total degree vanish by Section 1. The extra multiplier $`L!`$
clears the divided differences since $`i!j!k!`$ divides $`L!`$, and the
code checks each division. Convert to powers by Horner's rule with
factors $`x-h`$ in descending $`h`$ along each line.

For $`8\le p\lt 48`$, fix $`m,b`$. Interpolate $`30^rB_r`$ as a
polynomial in $`d`$ with $`L=r`$, using the integer scale
$`F L! r!`$ just described. For even $`r`$ compare absolute values of
its power coefficients to the corresponding coefficients of
$`W^{r/2}`$. For odd $`r`$ use

```math
 W^{(r-1)/2}\frac{u_0+u_1d}{4096},\qquad
 (u_0+u_1d)^2\preceq4096^2 W,
```

where $`\preceq`$ is coefficientwise inequality. With
$`W=w_0+w_1d+w_2d^2`$ take
$`u_j=\lfloor4096\sqrt{w_{2j}}\rfloor`$ for $`j=0,1`$, reducing $`u_0`$
to $`\lfloor4096^2 w_1/(2u_1)\rfloor`$ if needed. All three
coefficients are checked. The resulting denominator lower bound has
positive coefficients through degree $`r`$. The largest coefficient
ratio therefore bounds $`|30^r B_r|/W^{r/2}=|B_r|/S^r`$.

For $`p\ge48`$ the program interpolates in all three variables with
$`L=L_r`$. The homogeneous cubic part of $`W`$ is

```math
\begin{aligned}
 W_3={}&400m^3+1120m^2b+900mb^2+150b^3
 \\ &+(560m^2+900mb+225b^2)d+(200m+75b)d^2 .
\end{aligned}
```

Since $`W-W_3=40m(a+b)+75ab-175m`$ and
$`W_3\ge400m(m+b)^2`$,

```math
 W\ge\lambda W_3,\qquad \lambda=1-\frac{35}{80\cdot48^2}.
```

For odd degrees use the additional linear form $`J=138m+84b+60d`$.
Expansion gives $`(m+b)J^2\preceq48 W_3`$, also checked by the
program. Hence $`\sqrt{W_3}\ge J`$ here. Put $`T=\lfloor3r/2\rfloor`$.
Replace each monomial of degree $`h`$ of $`30^r B_r`$ by its absolute
coefficient times the same monomial times

```math
 \left(\frac{m+b}{48}\right)^{T-h}.
```

This majorizes the absolute numerator for the stated $`p`$. Compare
the resulting homogeneous polynomial coefficientwise with

```math
 \lambda^{\lceil r/2\rceil}
 W_3^{\lfloor r/2\rfloor} J^{r\bmod 2}
 \ \le\ W^{r/2}.
```

The extra half power of $`\lambda`$ in odd degree weakens the lower
bound and avoids a square root. Both homogeneous polynomials have
degree $`T`$. The program stores just the $`m,d`$ exponents with the
$`b`$ exponent implicit. Every nonzero numerator term is checked to
have a positive corresponding denominator. For both regimes the
maximal ratios multiplied by $`10^{24}4^r`$ are rounded upwards by
integer division, giving (M2).

## 3. From moments to the integral

For the required lower bound $`p_0`$ on $`p`$, set $`b_0=1,\ b_1=b_2=0`$
and let $`b_l`$ be the maximum right hand side of (M2) for the rows
from $`p_0`$ through 48. Use $`u=4z`$, $`0\le z\le1`$.
The Taylor polynomial of degree $`R-1`$ of $`\psi(u/S)`$ is obtained
from

```math
 \sum_{l=0}^{R-1} B_l(iu/S)^l
       \sum_{0\le k\lt h_l}\frac{(-8z^2)^k}{k!},
 \qquad h_l=\left\lceil\frac{R-l}{2}\right\rceil.
```

Here $`i`$ is the imaginary unit. Replacing each inner sum by
$`e^{-8z^2}`$ costs at most $`(8z^2)^{h_l}/h_l!`$ before its outer
factor. The Taylor remainder of the characteristic function itself
is at most

```math
 \frac{\mathbb E|X-\mu|^R}{R!}(u/S)^R
 \le \sum_{\substack{0\le l\le R\\l\ \mathrm{even}}}
       b_l z^l \frac{(8z^2)^{h_l}}{h_l!}.
```

Indeed the first inequality is Taylor's integral remainder for an
imaginary exponential. The even moment is obtained from the coefficient
of $`t^R`$ in $`B(t)e^{Vt^2/2}`$. Thus the two remainder contributions,
after integration with the weight $`u^j/\pi`$, are at most

```math
 \frac{4^{j+1}}{\pi}\sum_{l=0}^R
  \frac{(\mathbf1_{l\lt R}+\mathbf1_{2\mid l})b_l\,8^{h_l}}
       {h_l!\,(j+1+l+2h_l)} .
```

The $`l=0`$ term of the main expression is the comparison Gaussian.
The remaining even and odd terms are respectively real and imaginary.
Their integrated contribution is bounded by

```math
 \frac{4^{j+1}}{\pi}\int_0^1 z^j e^{-8z^2}
       \sqrt{O(z)^2+E(z)^2}\,dz,
```

where $`O,E`$ sum $`b_l z^l`$ for $`3\le l\lt R`$ with odd and even
indices, respectively.

[check_low.py](check_low.py) uses 4,096 equal intervals, evaluating
the increasing factors at their right endpoints and the decreasing
Gaussian at the left endpoints. The calculation uses integer arithmetic
in units of $`10^{-24}`$. Horner bounds on $`O/z^3,E/z^4`$ round up,
as do the extra factor $`z`$ for the even part, the Euclidean norm and
the quotient by the exponential. A lower bound for $`e^{8z^2}`$ is
obtained by downward Horner evaluation of its positive Taylor sum through
degree 32 in $`8z^2`$. The remainder contributions are added exactly as
rationals. With $`\pi\gt 3.14159`$ the total bounds are below $`.046`$
for $`j=1,\ p_0=14`$ and $`.102`$ for $`j=2,\ p_0=15`$.
This proves (2).
