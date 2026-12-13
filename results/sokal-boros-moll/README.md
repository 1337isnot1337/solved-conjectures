# Sokal’s Boros–Moll conjecture

**Partial result on an open problem.** Take any square minor of the Hankel matrix with entries $`B_{i+j}(1+y)`$. Let $N$ be the sum of its row and column indices, starting at zero. The determinant has degree $N$. For every fixed $`\epsilon\gt0`$, once $N$ is sufficiently large, its coefficient of $y^k$ is **strictly positive** throughout

```math
0\le k\le N,\qquad |k-N/2|\ge\epsilon N.
```

The threshold depends only on $`\epsilon`$. The order of the minor may grow, and neither index set needs to be consecutive. In particular the proportion of coefficients still in question tends to zero uniformly over the minors. The theorem leaves the middle range and possible finite exceptions open.

- The [proof below the midpoint](lower-half.md) uses a [weighted Vandermonde comparison](weighted-comparison.md) and the [lowest coefficients](lower-layers.md).
- The [proof above the midpoint](upper-half.md) uses the [highest coefficients](upper-layers.md). The top coefficient is a strictly positive central-binomial minor.
- A [joint moment representation](linear-moments.md) gives a separate obstruction to a possible proof by ordering random variables.
- The [scope, sources and checks](AUDIT.md) distinguish the written proof from the finite identity checks. No Lean formalization, independent review or external refereeing is claimed.

## Full target and sources

The primary [positivity-problems page maintained by Bishal Deb](https://bishaldeb.com/positivity/themes/SMSCHTP/hankel.html), problem P1.6, attributes this conjecture to Alan Sokal.
```math
 B_n(x)=\sum_{k=0}^n \binom{n+k}{k}\binom{2n-2k}{n-k}x^k,
 \qquad
 (B_n(1+y))_{n\ge0}\text{ is coefficientwise Hankel totally positive.}
```
Every minor of $[B_{i+j}(1+y)]_{i,j\ge0}$ must have nonnegative coefficients in $y$. This includes arbitrary increasing row and column index sets.

Sokal's [July 2025 lecture](https://clisby.net/guttmann2025/talks/Alan_Sokal.pdf), slide 28, lists the Boros–Moll coefficientwise Hankel problem among unresolved examples. Numerical Stieltjes-moment positivity for fixed $x>0$ is already due to Boros and Moll. The question here is about the individual coefficients.

The usual Boros–Moll convention $P_n(a)$ satisfies
```math
 B_n(x)=4^nP_n(x/2-1).
```
Thus source normalizations must be compared before using a theorem about $P_n$.

## Generating function

Let $C(z)=(1-\sqrt{1-4z})/(2z)$, with the formal branch having $C(0)=1$. Put $j=n-k$. The classical binomial generating identity
```math
 \sum_{k\ge0}\binom{2k+j}{k}z^k
 =\frac{C(z)^j}{\sqrt{1-4z}}
```
gives
```math
 \begin{aligned}
 G(z,x)&=\sum_{n\ge0}B_n(x)z^n
 \\ &=\frac1{\sqrt{1-4xz}}
   \sum_{j\ge0}\binom{2j}{j}\bigl(zC(xz)\bigr)^j
 \\ &=\frac1{\sqrt{1-4xz}\sqrt{1-4zC(xz)}}.
 \end{aligned}
```

Set $f=zC(xz)$ and $q=fC(f)$. Then
```math
 f=z+xf^2,\qquad q=f+q^2,\qquad G=q',
```
and eliminating $f$ gives
```math
 z=q(1-q)\bigl(1-xq(1-q)\bigr).
```
The last identity expresses the generating series as the derivative of two composed quadratic inverses. It is not an all-minor positivity theorem.

## Differential recurrence

Direct coefficient comparison proves, for every $n\ge0$,
```math
 (n+1)B_{n+1}(x)
 =\bigl(2(n+1)x+4n+2\bigr)B_n(x)
  +2x(x-2)B_n'(x),\qquad B_0=1.
```
To check this uniformly, write
$t_{n,k}=\binom{n+k}{k}\binom{2n-2k}{n-k}$.
The coefficient identity is
```math
 (n+1)t_{n+1,k}
 =(4(n-k)+2)t_{n,k}+2(n+k)t_{n,k-1}.
```
For $0\le k\le n$, substitute the factorial expressions, or use
```math
 \frac{t_{n,k-1}}{t_{n,k}}
 =\frac{2k(2(n-k)+1)}{(n+k)(n-k+1)}.
```
The boundary $k=n+1$ follows from
$(n+1)\binom{2n+2}{n+1}=2(2n+1)\binom{2n}{n}$.
At $x=1+y$ the derivative multiplier $2(y^2-1)$ has a negative constant term, which prevents a direct argument using a positive differential operator.

## A two-state matrix integral

Define polynomials $F_n(s)$ by
```math
 F_0(s)=1,\quad F_1(s)=1+s,\quad
 F_{n+1}(s)=(s+2)F_n(s)-F_{n-1}(s).
```
Equivalently,
```math
 F_n(s)=\sum_{k=0}^n\binom{n+k}{2k}s^k.
```
Then
```math
 B_n(x)=\frac{4^n}{\pi}\int_0^1
 (1-v)^nF_n\!\left(\frac{xv}{1-v}\right)
 \frac{dv}{\sqrt{v(1-v)}}.
```
This is a polynomial integrand after multiplication by $(1-v)^n$.
Indeed, the coefficient of $x^k$ on the right is
```math
 \frac{4^n}{\pi}\binom{n+k}{2k}
 B\!\left(k+\frac12,n-k+\frac12\right)
 =\binom{n+k}{k}\binom{2n-2k}{n-k}.
```

For $s\ge0$, the symmetric matrix
```math
 J(s)=
 \begin{pmatrix}s+1&\sqrt{s}\\ \sqrt{s}&1\end{pmatrix}
```
is positive definite, has trace $s+2$, and has determinant 1. Cayley–Hamilton and the initial values therefore give
$F_n(s)=e_1^\mathsf TJ(s)^ne_1$.
Consequently, with
```math
 K(v,x)=4
 \begin{pmatrix}
 1-v+xv&\sqrt{xv(1-v)}
 \\ \sqrt{xv(1-v)}&1-v
 \end{pmatrix},
```
we have
```math
 B_n(x)=\frac1\pi\int_0^1
 e_1^\mathsf TK(v,x)^ne_1
 \frac{dv}{\sqrt{v(1-v)}}.
```
For every fixed $x\ge0$, $K(v,x)$ is positive semidefinite. The spectral theorem and positive integration thus give a positive moment measure. This recovers the known numerical moment property.

For example,
```math
 B_0(x)B_2(x)-B_1(x)^2=2x^2-2x+2.
```
The unshifted determinant has a negative coefficient despite numerical moment positivity for every $x\ge0$. At $x=1+y$ it becomes $2+2y+2y^2$, but this single determinant does not prove the conjecture.

Averaging moment families that individually have coefficientwise positive Hankel minors does not automatically preserve that coefficientwise property. Any proposed use of the matrix integral must address this gap.

## An implicit-series sufficient route fails

The inverse equation is $q=z\Phi(q)$, where
```math
 \Phi(u)=\frac1{(1-u)(1-xu(1-u))}.
```
After $x=1+y$,
```math
 [y]\Phi(u)=\frac{u}{(1-u+u^2)^2}
 =u+2u^2+u^3-2u^4-4u^5-2u^6+\cdots.
```
Thus $\Phi$ is not even coefficientwise nonnegative in $u,y$. A criterion requiring a coefficientwise Pólya-frequency implicit series cannot be invoked for this representation.

Multiplying $B_n$ by $n!$ produces a simpler exponential generating-function problem. Dividing a Stieltjes-moment sequence by $n!$ is not a general positivity-preserving operation, so a theorem about $n!B_n$ would not settle the stated target.
