# The first sharp Goodman inequality for rational compositions

[Goodman project](README.md) · [Source record](all-degrees-audit.md) · [Exact checks](check_rational.py) · [Issue 1516](https://github.com/1337isnot1337/solved-conjectures/issues/1516)

**Research continuation, 12 December 2026.** Written argument. No independent review or Lean verification.

## Theorem

Let $`p\ge1`$ be an integer, $`f`$ a univalent meromorphic function
on the unit disk, and $`R`$ a rational function of degree at most $`p`$
on the sphere. Suppose $`R\circ f=\sum b_j z^j`$ is holomorphic on the
disk. Then

```math
 |b_{p+1}|\le \sum_{k=1}^p
 \frac{k}{p+1}\binom{2p+2}{p+1-k}|b_k|.
\tag{1}
```

Every multiplier is sharp. This is the first index of
[Goodman's conjecture, `3](https://doi.org/10.1090/S0002-9947-1948-0023910-X)
for this class. The [all-degree polynomial proof](all-degrees.md)
allows all indices when the outer function has one pole on the
sphere. A change of coordinates can put any one pole at infinity.
Here the outer function can have several different poles. The proof
uses a separate moment estimate for each pole.

## 1. Interpolation at infinity

Apply a fractional linear change to the range of $`f`$, absorbed
into $`R`$, so the inner function becomes

```math
 h(1/z)=1/z+c_0+c_1 z+\cdots .
```

Write $`K`$ for the compact complement in the sphere of the
image of $`h`$ on $`|w|>1`$ including infinity. This is a bounded
subset of the plane. Subtract $`b_0`$. The new outer function vanishes
at infinity and all its poles $`a_i`$ are in $`K`$. Write it as

```math
 \frac{P(x)}{D(x)},\qquad D(x)=\prod_{i=1}^p(x-a_i),\qquad \deg P\lt p .
```

We include multiplicities and may pad the denominator and numerator
with common factors at any point of $`K`$. The case of a constant
composition is immediate.

Let $`W`$ denote the inverse germ of $`h`$ at infinity, with
$`W(x)=x+O(1)`$. Since $`P(x)=D(x)\sum_{j\ge1} b_j W(x)^{-j}`$
has no negative powers, extracting $`x^{-1}`$ gives

```math
 b_{p+1}=-\sum_{k=1}^p L_k b_k,\qquad
 L_k=[x^{-1}]\frac{\prod_{i=1}^p(x-a_i)}{W(x)^k}.
\tag{2}
```

Each $`L_k`$ is symmetric and affine separately in every $`a_i`$.

## 2. A bound for mixed moments

Write $`\mathcal M B=[w^0]B(h(w))`$ for polynomials $`B`$ in one
variable. Equivalently, this is the normalized integral on any
circle $`w=\rho e^{it}`$, $`\rho>1`$. For $`s\ge1`$ and any
$`a_1,\ldots,a_s\in K`$ we have

```math
 \left|\mathcal M\left(\prod_{i=1}^s(x-a_i)\right)\right|
 \le \binom{2s}{s}.
\tag{3}
```

In fact $`f_i(z)=1/(h(1/z)-a_i)`$ is normalized univalent on the
disk. By [Baernstein's integral means theorem, Theorem 27.1 in these notes](https://integraali.com/courses/univalent_functions/unis2015.pdf#page=127),
the integral mean of $`|f_i|^{-s}`$ on $`|z|=1/\rho`$ is bounded by
that of $`|z/(1-z)^2|^{-s}`$. To apply the theorem with a nondecreasing
convex function of $`u=\log|f_i|`$, add $`C u`$ to $`e^{-su}`$ on
an interval containing the log moduli of both maps on the fixed
circle. Choose $`C`$ large enough and extend by tangent lines at
the two ends. The added terms have identical means by the mean
value property for the log modulus after division by $`z`$.

Now apply Hölder with all exponents $`s`$ on $`|w|=\rho`$.
The resulting majorant is the mean of
$`\rho^s|1-\rho^{-1}e^{it}|^{2s}`$. Letting $`\rho`$ decrease to one
gives (3) by the binomial theorem. No boundary values of $`h`$ are required.

## 3. Polarization

First put all $`a_i=a`$ and write $`\ell=p+1-k`$.
The logarithmic expansion at infinity is

```math
 \log\frac{X}{W(X+a)}
 =\sum_{j\ge1}\frac{\mathcal M((x-a)^j)}{j X^j}.
\tag{4}
```

Indeed the coefficient of $`X^{-j-1}`$ in $`W'(X+a)/W(X+a)`$
is the residue coefficient of $`X^j W'(X+a)/W(X+a)`$.
Substituting $`X=h(w)-a`$ gives $`[w^0](h(w)-a)^j`$.
Integrate the series using the zero constant in (4).
The residue coefficient is invariant under translation, so (2) gives

```math
 L_k(a,\ldots,a)=[t^\ell]
 \exp\left(k\sum_{j\ge1}\frac{\mathcal M((x-a)^j)}{j}t^j\right).
\tag{5}
```

Expand this exponential. In a term with part sizes
$`j_1+\cdots+j_m=\ell`$, replace the $`\ell`$ occurrences of $`a`$
by distinct slots among $`a_1,\ldots,a_p`$ and average over all
injections. Occurrences inside one moment are kept together under
$`\mathcal M`$. This gives the exact expression for (2) at arbitrary
poles. Indeed the result is symmetric and separately affine, and has
the right diagonal by (5). Such a polynomial is a linear combination
of the elementary symmetric polynomials, uniquely determined by its diagonal.

All scalar multipliers in (5) are positive. Apply (3) to each
moment, then the triangle inequality, to get

```math
 |L_k|\le [t^\ell]\exp\left(k\sum_{j\ge1}
                    \binom{2j}{j}\frac{t^j}{j}\right)
 = [t^\ell] C(t)^{2k}
 =\frac{k}{p+1}\binom{2p+2}{\ell}.
```

Here $`C=1+tC^2`$. The middle identity follows by differentiating
$`2\log C`$ and using $`1/\sqrt{1-4t}=\sum\binom{2j}{j}t^j`$.
The last step is Lagrange inversion. This proves (1).
For $`h(w)=w+w^{-1}`$ and all $`a_i=2`$ we get
$`\mathcal M((x-2)^j)=(-1)^j\binom{2j}{j}`$. Every summand has
the same sign for a fixed $`\ell`$. The functions
$`(h(1/z)-2)^{-k}`$ for $`1\le k\le p`$ are powers of Koebe with
unit leading terms, so each initial coefficient can be isolated.
This proves sharpness.

## Scope and checks

The rational-composition hypothesis guarantees valence at most $`p`$
for a nonconstant composition. For example, a composition with a degree-two
rational function has at most two critical points, since the inner
map is one-to-one and the outer map has total ramification two.
There are bivalent analytic functions with more critical points,
as noted in [Goodman (1958), opening paragraph](https://doi.org/10.1090/S0002-9947-1958-0099435-9).
See also [Richards and Younsi, Section 2](https://math.hawaii.edu/~myounsi/Model.pdf)
on obstructions to low-degree polynomial models.
No converse is used. The argument extracts the first negative power
in (2). Later powers also involve intermediate unknown coefficients.

The [arithmetic script](check_rational.py) compares the moment formula
with direct triangular inversion at distinct and repeated poles and
with the exact Koebe multipliers. Its examples test the algebra only.
The [prior-work audit](all-degrees-audit.md) concerns the main
polynomial problem. A supplementary search for rational functions of
univalent maps, omitted poles, inverse coefficients, Goodman,
Lyzzaik and Styer did not locate this statement. No priority claim
or resolution of the general multivalent conjecture is intended here.
