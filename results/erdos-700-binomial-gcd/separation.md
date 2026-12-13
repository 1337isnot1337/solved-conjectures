# Integer values near a short Laurent expansion

This lemma supplies the uniformity in the [simultaneous digit argument](digits.md) for [Erdős #700(iii)](https://www.erdosproblems.com/700). The polynomial part has an arbitrary real coefficient, potentially depending on all the other primes. The inverse powers have small integer coefficients times a common integer. Both features matter.

## Lemma

Fix positive integers $`a,T`$ and $`0\lt\eta\lt1`$. For all sufficiently large fixed integers $`B`$ and all sufficiently small fixed $`\kappa>0`$, the following holds as $`P\to\infty`$. Suppose

```math
P^T\le A\le (2P)^T,\quad A\in\mathbb Z,\qquad
C\in\mathbb R,\quad |C|\le P^{T-a},
```

and $`c_1,\ldots,c_{B-1}`$ are integers of absolute value at most $`P^\kappa`$, not all zero. Put

```math
f(x)=Cx^a+A\sum_{j=1}^{B-1}c_j x^{-j},
\qquad \tau=P^{T-B+\eta/4}.
```

Then the number of integers $`x\in[P,2P]`$ with $`\|f(x)\|_{\mathbb R/\mathbb Z}\le\tau`$ is $`O_{a,T,\eta,B}(P^{\eta/2})`$.

The proof has three parts. A determinant puts any large cluster on a curve of bounded degree. Interpolation at the reciprocals of the integers in the cluster forces $`C`$ very close to a rational with bounded height in terms of $`P`$. A rational approximation to the negative powers then reduces the count to divisors of a single nonzero integer.

### 1. From near values to a curve

Write $`m`$ for the nearest integer to $`f(x)`$ at any of the points being counted. We use $`\kappa\le 1/2`$. Fix $`d`$ large in terms of $`T,\eta`$. Let

```math
s=\binom{d+2}{2},\qquad
W=\sum_{i+j\le d}(i+Tj).
```

Take $`d`$ so large that $`(\eta/4)\binom{s}{2}>W+2`$. This is possible since the left side grows as the fourth power of $`d`$ and the right side as the third. We will take $`B>W+T+4`$.

Partition $`[P,2P]`$ into $`O(P^{\eta/4})`$ intervals of length at most $`P^{1-\eta/4}`$. On each, evaluate the $`s`$ monomials $`x^i m^j`$ at any $`s`$ different points. Divide the columns by $`P^{i+Tj}`$. Replacing $`m`$ by $`f(x)`$ then changes the determinant by $`O(\tau)`$, since all scaled entries are bounded. The resulting columns are evaluations at $`v=x/P`$ of functions

```math
v^i\bigl(P^{-T} f(Pv)\bigr)^j
```

whose first $`s`$ derivatives and values on $`[1,2]`$ are bounded independently of $`P,A,C,c_j`$. The determinant is $`O(P^{-(\eta/4)\binom{s}{2}})`$. Indeed, replacing successive rows of values by divided differences divides by the Vandermonde product, and the divided differences are bounded by the derivative bounds. Thus the original integer determinant is $`o(1)`$ and vanishes. This is the local determinant argument of [Bombieri and Pila](https://arxiv.org/abs/2312.12890), with the perturbation included.

Consequently all points in an interval lie on a polynomial of degree at most $`d`$, unless there are fewer than $`s`$ points, which we can ignore. Factor over $`\mathbb C`$ and treat each irreducible factor separately. There are at most $`d`$ factors. If one contains more than $`d^2`$ points of the interval, the vector space of polynomials of degree at most its degree through those points is one-dimensional by Bézout's theorem. The evaluation matrix has integer entries. Maximal minors give an integer generator $`R(X,Y)`$ for that space, absolutely irreducible, of height at most $`P^{W+1}`$ for large $`P`$. Here and below height means the largest absolute coefficient. A vertical line contains at most one point, so $`R`$ depends on $`Y`$.

### 2. A rational polynomial part

We show that for any fixed $`J>0`$, by requiring $`B`$ sufficiently large in terms of $`a,T,d,J`$, either this factor has only boundedly many points or

```math
|C-\alpha|\le P^{-J}
\quad\text{for some rational }\alpha\text{ with denominator at most }P^H.
\tag{1}
```

The constant $`H`$ here depends only on $`a,T,d`$, independently of $`J,B`$.

Write

```math
S(u,v)=u^{ad}R(1/u,u^{-a}v),\qquad
w(u)=A\sum_{j=1}^{B-1} c_j u^{a+j},\qquad
S(u,z+w(u))=\sum_i L_i(z)u^i.
```

The polynomial $`S`$ has degree at most $`ad`$ in $`u`$ and at most $`d`$ in $`v`$. Each $`L_i`$ is an integer polynomial of degree at most $`d`$. Its height and $`|L_i(C)|`$ are bounded by $`P^H`$, where for example $`H=W+10(d+1)(T+a+1)`$ suffices for each fixed $`B`$ and large $`P`$. This follows by expanding products of at most $`d`$ coefficients of $`w`$ and bounding $`|C|`$ by $`P^T`$. The lowest nonzero coefficient polynomial has index at most $`ad`$ because $`S(u,z)`$ is nonzero and $`w(0)=0`$.

Set $`N=2ad^2+1`$. For any prescribed $`M`$ we can ensure

```math
|L_i(C)|\le P^{-M}\qquad(0\le i\le N)
\tag{2}
```

by taking sufficiently many points on the factor and taking $`B`$ sufficiently large. Here are the details. Choose a fixed integer $`K>H+N+M+3`$ and take $`K`$ distinct $`x`$ on the factor. At $`u_x=1/x`$,

```math
|S(u_x,C+w(u_x))|=|u_x^{ad} R(x,f(x))|
\le P^H\tau
```

by $`R(x,m)=0`$ and the degree and coefficient bounds. The $`u_x`$ are separated by at least $`1/(4P^2)`$. The remainder on division by $`\prod_x(u-u_x)`$ has coefficients $`O_K(P^{2K+H}\tau)`$ by Lagrange interpolation. For $`l\ge K`$ the coefficient at $`u^i`$ of the remainder of $`u^l`$ is $`O_{K,l}(P^{i-l})`$. To see this, substitute $`v=Pu`$ and divide $`v^l`$ by the monic polynomial with roots $`Pu_x\in[1/2,1]`$. Its remainder has bounded coefficients by polynomial division. Thus the terms of index at least $`K`$ in the original polynomial contribute $`O_{K,B,d,a}(P^{H+i-K})`$ to the coefficient of its remainder. This proves (2) for $`B>2K+H+T+M+4`$.

Take a nonzero $`L_i`$ among these coefficients. By (2) it cannot be a constant. Factoring it and using its nonzero integer leading coefficient gives a root $`\alpha`$ with $`|C-\alpha|\le P^{-M/d}`$. Every conjugate has absolute value at most $`1+P^H`$, and multiplying $`\alpha`$ by the leading coefficient makes it an algebraic integer. For any of the other $`L_j`$ under consideration, a nonzero $`L_j(\alpha)`$ therefore has absolute value at least $`P^{-5(d+1)^2H}`$ for large $`P`$. Indeed multiply the value by the $`d`$-th power of that leading coefficient and use the nonzero integer norm, bounding each of the other at most $`d-1`$ conjugates by $`P^{(2d+2)H}`$. On the other hand, (2) and the mean value bound along the segment from $`C`$ to $`\alpha`$ give

```math
|L_j(\alpha)|\le P^{-M}+P^{(d+2)H-M/d}.
```

Choose $`M/d>J+10(d+1)^2H`$. All the $`L_j`$ with $`j\le N`$ vanish at $`\alpha`$ and at every conjugate.

If $`\alpha'`$ were a distinct conjugate, the two polynomials $`S(u,v)`$ and $`S(u,v+\alpha'-\alpha)`$ would have nonzero resultant in $`v`$. Indeed $`S`$ is irreducible over $`\mathbb C(u)`$ as a polynomial in $`v`$, by the corresponding property of $`R`$ and the invertible change of variables. A nonconstant polynomial in characteristic zero cannot be proportional to a nonzero translate, as seen by comparing its two highest coefficients. The resultant has degree at most $`2ad^2`$ in $`u`$. But substituting $`v=\alpha+w(u)`$ makes both polynomials vanish modulo $`u^{N+1}`$. The polynomial Bézout identity for the resultant then makes the resultant divisible by $`u^{N+1}`$, a contradiction. Thus $`\alpha`$ is rational. The rational root theorem proves the denominator bound in (1).

### 3. Counting the remaining integral points

Let $`j_0`$ be the first index with $`c_{j_0}\ne0`$. Fix $`L=4(H+T+a+2)`$, $`J=4(L+H+T+a+2)`$, and choose $`M,K,B`$ as in part 2, also taking $`B>2J`$. Take $`0\lt\kappa\lt1/(4L)`$. We may assume (1), as factors with fewer than $`K`$ points already give an acceptable bound.

Suppose first that $`j_0>L`$. The quantity $`A\sum c_j x^{-j}`$ has absolute value at most $`O(P^{T+\kappa-L-1})`$. Together with (1) this gives $`|m-\alpha x^a|\lt P^{-H}`$ for all large $`P`$. Hence $`m=\alpha x^a`$. Consequently, at all our points,

```math
\left| C-\alpha+A\sum_j c_j x^{-a-j}\right|\le \tau P^{-a}.
```

The first nonzero term dominates the derivative of the sum on the entire interval. Indeed the remaining terms have relative size $`O_{a,B}(P^{\kappa-1})`$ in the derivative. Its absolute value, including $`A`$, is at least a constant times $`P^{T-a-j_0-1}`$. Thus within any such factor the points lie in an interval of length $`O(P^{j_0+1-B+\eta/4})=O(P^{\eta/4})`$.

Now suppose $`j_0\le L`$. Choose a nonzero integer polynomial $`Q`$ of degree at most $`L`$ so that the coefficients at $`x^{-1},\ldots,x^{-L}`$ of

```math
Q(x)\sum_{j=1}^{B-1} c_j x^{-j}
```

vanish. These are $`L`$ homogeneous linear equations in $`L+1`$ unknowns. A maximal minor construction, using a maximal set of independent columns and one more column, gives height $`O_L(P^{L\kappa})`$. Write $`U`$ for the polynomial part of the product. The lead term shows $`\deg Q\ge j_0`$, since otherwise a nonzero negative power among the first $`L`$ would survive. Therefore $`U\ne0`$ and $`\deg U=\deg Q-j_0\lt\deg Q`$.

At each point on this factor,

```math
\left|(m-\alpha x^a)Q(x)-A U(x)\right|
\ll P^{L+L\kappa}(\tau+P^{a-J})
    +P^{T+(L+1)\kappa-L-1}
\lt P^{-H}.
```

By (1) the quantity inside absolute values is zero. Outside at most $`L`$ zeros of $`Q`$, the ordinate is therefore the value of the rational function $`\alpha x^a+A U(x)/Q(x)`$. This function is not a polynomial since $`U/Q`$ is proper and nonzero.

Write it in reduced form $`V(x)/D(x)`$ with coprime integer polynomials of bounded degree and height $`P^{O(1)}`$. To obtain these bounds, clear the denominator in (1) and use the Euclidean algorithm over the rationals, which takes a bounded number of rational operations in fixed degree. The denominator $`D`$ is nonconstant. Whenever $`V(x)/D(x)`$ is integral, $`D(x)`$ divides the fixed nonzero integer $`\mathop{\mathrm{Res}}(V,D)`$, of size $`P^{O(1)}`$. The ordinary divisor bound and the bounded number of preimages of each value give $`P^{o(1)}`$ such integers $`x`$ per factor.

There are boundedly many factors on each of $`O(P^{\eta/4})`$ intervals, with at most $`O(P^{\eta/4})`$ points per factor. This proves the lemma.
