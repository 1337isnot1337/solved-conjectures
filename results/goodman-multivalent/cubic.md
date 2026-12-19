# Goodman's sharp estimate for cubic compositions at all indices

[Goodman project](README.md) · [Quadratic proof](quadratic.md) · [Issue 1516](https://github.com/1337isnot1337/solved-conjectures/issues/1516)

## Theorem

Let $`f(z)=z+\sum_{j\ge2}a_j z^j`$ be univalent in the unit disk and
$`\deg P\le3`$. Write $`P(f(z))=\sum b_j z^j`$. Then for every $`n>3`$,

```math
 |b_n|\le(5V-2W+n)|b_1|+(4V-W)|b_2|+V|b_3|,
 \quad W=\frac{n(n^2-1)}6,\quad V=\frac{n(n^2-1)(n^2-4)}{120}.
```

These are the sharp Koebe weights from the
[determinant formula](linear.md). The proof here covers the cubic
polynomial case of [Lyzzaik and Styer](https://doi.org/10.1090/S0002-9939-1978-0460619-7).
It leaves the general analytic problem open. The [source record](audit.md)
explains the uncertainty about earlier claims for small degrees.

Normalize $`a_2=2A\ge0`$ by rotation and use the notation of the
[quadratic proof](quadratic.md), in particular $`\delta=2-2A`$,
$`B_1=a_2^2-a_3`$, $`|B_1|\le1`$, $`1-\Re B_1\le4\delta`$ and
$`u_j=a_j/j`$, with $`a_1=1`$. Put $`K=z/(1-z)^2`$. We have
$`W=[z^n]K^2`$ and $`V=[z^n]K^3`$. By matching the initial
coefficients of $`P(f)`$, the three multipliers at $`n>3`$ are
the coefficients at $`n`$ of

```math
 (a_2^2+B_1)f^3-a_2 f^2+f,\qquad f^2-2a_2 f^3,\qquad f^3 .
\tag{1}
```

The third is immediate by Bieberbach and convolution. For the second
use this instance of the
[first-column recursion](https://github.com/1337isnot1337/solved-conjectures/blob/86f2dc9d568143fb8cb2a0231fbe38b17578133e/research/goodman-multivalent/first-column.md):

```math
 z^2-f^2+2a_2 f^3=(z+f)(z-f+a_2 f^2)+a_2 f^2(f-z).
```

The series on the right are dominated coefficient by coefficient in
modulus by their nonnegative Koebe counterparts, by the quadratic
theorem and Bieberbach. It remains to control the first multiplier.

## 1. Two small indices

For $`m=2,3,4`$ the quantity
$`a_2[z^m] f^2-(m-1)a_m`$ is respectively
$`0,2B_1,4a_2B_1-3B_2`$. Each is bounded in modulus by its Koebe
value. For the last one, the integral formulas in Section 1 of the
quadratic proof give

```math
 4a_2B_1-3B_2
 =\int_0^1 s\lambda_s^2
 \left(16\int_0^s\lambda_t\,dt+4\int_s^1\lambda_t\,dt\right)ds
   +6\int_0^1 s^2\lambda_s^3\,ds .
```

All weights are positive and setting the directions to one gives
eight. Equivalently the [one-part estimate (3)](linear.md) holds
at these three sizes with multiplier $`2/(m-1)`$. This follows by
taking real parts after multiplication by a unit number, then by
affinity for factors in the unit disk.

When $`n=4,5`$, a composition of $`n`$ into two positive parts has
both parts at most four. Apply that estimate, selecting a part $`m`$
with probability $`(m-1)/(n-2)`$ as in the [adjacent-powers
argument](linear.md). Each ordered triple is produced by merging
either of its two adjacent pairs in reverse. Its multiplier is
$`4/(n-2)\le2`$, so

```math
 |[z^n](a_2 f^3-f^2)|\le2V-W .
```

Write the first series of (1) as
$`a_2(a_2 f^3-f^2)+B_1 f^3+f`$. The assertion follows.

## 2. Keeping the slack in the quadratic estimate

Suppose $`n\ge6`$. Fix a unit $`\zeta`$, put $`d(w)=1-\Re w`$
for $`|w|\le1`$ and $`d_j=j\,d(\zeta u_j)`$. Define

```math
 X=\sum_{i+j=n}ij\,d(\zeta A u_i u_j),\qquad
 Y(v)=\sum_{i+j+k=n}ijk\,d(\zeta v u_i u_j u_k)
```

over ordered positive indices. By (1) the required first-column
bound is equivalent to proving, for all $`\zeta`$,

```math
 2X\le4Y(A^2)+Y(B_1)+d_n .
\tag{2}
```

Since $`X\le W(1+A)`$ and $`Y(A^2)\ge V(1-A^2)`$ it suffices to
work under the restriction

```math
 \delta\le D=W/V=20/(n^2-4),\qquad A\ge a=1-D/2 .
\tag{3}
```

Set $`J_m=a_2[z^m] f^2-a_m`$ and $`T_m=m(m^2-4)/3`$.
The quadratic proof gives $`|J_m|\le T_m`$ for $`m\ge3`$,
and $`J_2=T_2=0`$. Expanding the sums by their first parts gives

```math
 2Y(A^2)-X=
 \sum_{i=1}^{n-2}i\big(T_{n-i}-\Re(\zeta A u_i J_{n-i})\big)
 -(n-1)d(\zeta A u_{n-1}).
\tag{4}
```

Each summand in the sum is at least $`i T_{n-i}\delta/2`$.
At $`i=2`$ we have $`u_2=A`$, so the lower bound can be increased
by $`A T_{n-2}\delta`$. Since $`T_1=-1`$, summing the Koebe
coefficients gives
$`\sum_{i=1}^{n-2}iT_{n-i}=2V-W+n-1`$. Put

```math
 S=V-\frac{W-n+1}{2}.
```

For the endpoint in (4) use the third-difference identity
[quadratic (9)](quadratic.md). With $`N=n-1`$, set

```math
 E=2N-1+2C_N+\frac{2U_n}{\sqrt{2N-1}}+
 \frac4{n(2N-1)}+3\sqrt{N-1}+\sqrt{D}\,V_N .
```

Here $`C_N`$ uses $`\rho=(2N-3)/(2N+1)`$, and $`U_n,V_N`$ mean
the constants $`U,V`$ of Section 4 of the quadratic proof with
their defining index set to $`n,N`$, respectively. In particular
$`V_N`$ is distinct from the Koebe coefficient $`V`$.

The absolute value of the last real term in that identity is at most
$`d_n/2+E\delta`$. Indeed use the two-sided bound (4) of the
quadratic proof and $`|1-\zeta|\le\sqrt{2d_n/n}+U_n\sqrt{\delta}`$
in the estimate there. The cross term
$`2\sqrt{2d_n\delta/(n(2N-1))}`$ is at most
$`d_n/2+4\delta/(n(2N-1))`$. Solving the identity for
$`d_{n-1}`$ and dropping $`-d_{n-3}/3`$ now gives

```math
 (n-1)d(\zeta A u_{n-1})
 \le \frac{n-1}{2}\delta+d_{n-1}
 \le \frac{d_n}2+d_{n-2}
       +\left(\frac{n-1}{2}+\frac E3\right)\delta .
\tag{5}
```

The comparison rule in Section 3 of the quadratic proof, with
multiplier $`3/2`$, gives

```math
 d_{n-2}
 \le\frac32(n-2)d(\zeta B_1 u_{n-2})+12(n-2)\delta .
```

The first term is covered exactly by the three permutations of
$`(1,1,n-2)`$ in $`Y(B_1)/2`$. Combining these estimates with (4)
proves (2) if

```math
 (n-1)/2+12(n-2)+E/3\le S .
\tag{6}
```

For $`n=6`$ we will also keep the gain at $`i=2`$ and the other
triples of $`Y(B_1)/2`$ on the right.

## 3. Numerical inequalities

When $`n\ge8`$, the bounds of Section 5 of the quadratic proof give
$`2C_N\le3n^2/2`$, $`U_n\le n^{3/2}`$, $`V_N\le n^{5/2}`$.
As $`\sqrt D\le5/n`$, we have

```math
 E\le 3n^2/2+4n+1+3\sqrt n+5n^{3/2}\lt4n^2.
```

Divide by $`n^2`$ and check at eight. The left side of (6) is less
than $`3n^2`$, whereas $`S\ge n(n^2-1)(n^2-14)/120\ge3n^2`$.

At $`n=7`$ the defining sums give $`C_6\lt16`$,
$`U_7^2=167008/3773\lt45`$ and $`V_6^2=27971/945\lt30`$.
Thus $`E\lt60`$ and the left side is less than $`83`$ against
$`S=101`$.

At $`n=6`$ they give $`C_5\lt10`$, $`U_6^2=84083/2835\lt30`$,
$`V_5^2=209/15\lt14`$. Thus $`E\lt42`$, and the left side is less
than $`129/2`$. Now $`S=41`$, $`a=11/16`$ and $`T_4=16`$.
The permutations of $`(1,2,3)`$ in $`Y(B_1)/2`$ contribute at least
$`18(1-A)=9\delta`$, and $`(2,2,2)`$ contributes at least
$`4(1-A^3)\ge2(1+a+a^2)\delta`$. With the gain at $`i=2`$
in (4), the available right side becomes

```math
 41+16a+9+2(1+a+a^2)=8361/128>129/2 .
```

This proves (2) and the theorem. These are written calculations with
no independent review or Lean verification.
