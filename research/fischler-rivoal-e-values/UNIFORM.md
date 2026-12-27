# Uniform approximation to tuples in algebraic extensions of the E-value field

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/3111>.
OpenAI Codex developed this argument for Cinna Davis's project.

Let $`L\subseteq\mathbb R`$ satisfy the box hypothesis of the
[degree estimate](https://github.com/1337isnot1337/solved-conjectures/blob/2b5363493b71150f81f038a2bd11d6a0a406d8d0/research/fischler-rivoal-e-values/DEGREES.md).
Take real $`\xi_1,\ldots,\xi_n`$ algebraic over $`L`$ such that
$`1,\xi_1,\ldots,\xi_n`$ are linearly independent over $`\mathbb Q`$.
Write $`\xi=(\xi_1,\ldots,\xi_n)`$, where $`n\ge1`$.
Assuming [Barez, Theorem 9](https://hexagonmath.org/pdf/2612.05926v1#page=9),
this includes arbitrary such tuples algebraic over the field of broad
$`E`$-values. Indeed each individual broad $`E`$-value at an algebraic
argument belongs to a finite extension of the field of rational broad
$`E`$-values by the descent in the degree estimate. Each algebraic
equation involves just finitely many generators.

**Theorem.** Fix $`\lambda\gt1/n`$ and $`\omega\gt n`$. Each of the
following two sets of positive integers $`h`$ has logarithmic density
zero, meaning its sum of $`1/h`$ up to $`Y`$ is $`o(\log Y)`$.

1. Those $`h`$ for which some integers $`q,p_1,\ldots,p_n`$ satisfy
   $`1\le q\le e^h`$ and $`\max_i |q\xi_i-p_i|\le e^{-\lambda h}`$.
2. Those $`h`$ for which there is a nonzero $`a\in\mathbb Z^n`$ with
   $`\|a\|_\infty\le e^h`$ and $`\|a\cdot\xi\|_{\mathbb R/\mathbb Z}\le e^{-\omega h}`$.
   Here the second norm means distance to the nearest integer.

The statements allow fixed positive multiplicative constants in the
bounds. In particular the simultaneous and dual uniform exponents of
$`\xi`$ equal $`1/n`$ and $`n`$, respectively. Uniform means that the
respective inequalities, with $`e^h`$ replaced by $`X`$ and the right
side by the corresponding negative power of $`X`$, are solvable at every
sufficiently large real $`X`$. The exponents are the suprema of the
powers for which this holds.

For example any real number $`\theta`$ transcendental over
$`\mathbb Q`$ and algebraic over $`L`$ has

```math
\widehat\lambda_n(\theta)=1/n,\qquad
\widehat w_n(\theta)=n\qquad(n\ge1)
\tag{1}
```

for its vector of powers $`(\theta,\theta^2,\ldots,\theta^n)`$.
For the polynomial height convention in $`\widehat w_n`$, the constant
term is automatically bounded by a fixed multiple of the maximum
absolute nonconstant coefficient when the value has magnitude at most
one. [Barez, Theorem 7](https://hexagonmath.org/pdf/2612.05926v1#page=8)
already gives the simultaneous uniform exponent for a transcendental
number and its square. We use the product estimate on algebraic sets
proved in the companion note [A product estimate on the algebraic sets
of exceptional approximations](https://github.com/1337isnot1337/solved-conjectures/blob/4b250b95264a4c5e5a5f7d5d57922d3f9cba9d9f/research/fischler-rivoal-e-values/PRODUCTS.md).

[Long, Proposition 4](https://hexagonmath.org/pdf/2612.05973v1#page=5)
already implies the simultaneous conclusion for tuples in the
broad $`E`$-value field. See the
[comparison of the arguments](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fischler-rivoal-e-values/OVERLAP.md)
for the deduction and for the finite-extension step in Long's
proof. We make no priority claim for these uniform exponents.

## 1. A mean weight estimate at a point

For the simultaneous problem let $`W\subseteq\mathbb P^n_{\mathbb C}`$
be an irreducible variety with dense rational points. As in the
product lemma, let $`R_t`$ denote the degree-$`t`$ piece of its
rational homogeneous coordinate ring and put
$`H_t=\dim_{\mathbb Q}R_t`$. Suppose $`W`$ contains

```math
P=[1:\xi_1:\cdots:\xi_n].
```

We establish the mean weight condition of the product lemma for the
linear forms

```math
\ell_0=X_0,\qquad
\ell_i=X_i-\xi_i X_0\ (1\le i\le n)
\tag{2}
```

with weights $`1,-\lambda,\ldots,-\lambda`$. In particular only a
finite real extension $`K=L(\xi_1,\ldots,\xi_n)`$ is needed.

For a complex point $`U`$ of $`W`$, consider monomial bases of
$`R_t\otimes\mathbb C`$ made from a basis of linear forms, one
nonvanishing at $`U`$ and the other $`n`$ vanishing there.
Write $`S_t(U)`$ for the maximum possible total number of vanishing
factors, counted with multiplicity over all monomials of such a
monomial basis. This number is independent of the choice of linear
forms. In fact,

```math
S_t(U)=\sum_{j=1}^t \dim_{\mathbb C} V_{t,j}(U),
\tag{3}
```

where $`V_{t,j}(U)`$ is the image in the degree-$`t`$ quotient of the
degree-$`t`$ part of the $`j`$-th power of the homogeneous ideal of the
point in ambient projective space. These are nested spaces, spanned
by the monomials with at least $`j`$ factors vanishing there. A basis
can have at most $`\dim V_{t,j}(U)`$ such elements. Starting with
the deepest space and extending upward by the indicated spanning
monomials attains every bound at once.

There exist $`n+1`$ linearly independent representatives
$`v_0,\ldots,v_n`$ of conjugates of $`P`$ under automorphisms of
$`\mathbb C`$ fixing $`\mathbb Q`$. Indeed the complex span of the
orbit of $`v=(1,\xi_1,\ldots,\xi_n)`$ is invariant under all these
automorphisms. Its unique reduced row echelon basis is therefore
rational. The fixed field is $`\mathbb Q`$, since a nonrational
algebraic number has a distinct conjugate and a transcendental
element can be moved by changing a transcendence basis. In either
case extend the isomorphism to the algebraic closure. If the span
were proper, $`v`$ would satisfy a nonzero rational linear equation.

Write $`P_i=[v_i]`$. The variety $`W`$ is rationally defined, so
all $`P_i`$ lie on it and (3) gives $`S_t(P_i)=S_t(P)`$.
Use coordinates dual to $`v_0,\ldots,v_n`$. Take any degree-$`t`$
monomial basis of the quotient in these coordinates. Each linear
factor of every monomial vanishes at exactly $`n`$ of the $`P_i`$.
Thus this basis has a total of $`ntH_t`$ vanishing factors summed
over the points. It follows that

```math
(n+1) S_t(P)\ge ntH_t.
\tag{4}
```

Now use the original forms (2) and take a basis attaining the maximum
at $`P`$. Its elements are defined over $`K`$ and independence is
unchanged on extending the field to $`\mathbb C`$. The mean weight
is at most

```math
t-(1+\lambda) S_t(P)/H_t
\le -\frac{n\lambda-1}{n+1}\,t.
```

This is the required strict bound, valid in every positive degree.
It also holds when $`P`$ is singular on $`W`$.

## 2. Simultaneous approximation

Apply the product lemma and its density conclusion to the pairs
$`(h,x)`$ from the first assertion, with $`x=(q,p_1,\ldots,p_n)`$.
Allowing fixed constants, their linear forms satisfy the bounds with
the weights in (2). If an irreducible closed variety contains
$`[x]`$ for arbitrarily large $`h`$, it contains $`P`$ because
$`q\ge1`$ and the affine ratios converge to $`\xi`$. A zero-dimensional
irreducible variety with dense rational points would be a single
rational point, impossible for $`P`$. Thus all varieties required by
§5 of the product lemma satisfy (4) and its weight consequence.
The first density assertion follows.

## 3. Dual approximation

For $`n=1`$ the two assertions coincide after a sign change. For
$`n\ge2`$ write $`H=e^h`$. After decreasing $`\omega`$ slightly
as necessary, a solution from the second assertion, allowing fixed
constants, gives

```math
0\lt \|a\|_\infty\ll H,\qquad
\|a\cdot\xi\|_{\mathbb R/\mathbb Z}\le H^{-n-\delta}
```

for some fixed $`\delta\gt0`$ and all sufficiently large relevant
$`h`$. Set

```math
Q=H^{n+\delta/2},\qquad
b=\frac{\delta}{2n-1},\qquad
M=\lceil H^{1+b}\rceil .
```

Divide the unit cube into $`M^n`$ equal half-open cubes. Look at the
fractional parts of $`j\xi`$, $`0\le j\le\lfloor Q\rfloor`$.
Every occupied cube lies in

```math
\{x\in[0,1)^n:\|a\cdot x\|_{\mathbb R/\mathbb Z}
\le H^{-\delta/2}+n\|a\|_\infty/M\}.
```

The term $`H^{-\delta/2}`$ bounds the distance at the given point,
and the second term allows movement within its cube. This set has
volume $`O(H^{-b})`$. Indeed integrate in a coordinate with nonzero
integer coefficient, in which the scalar product runs through an
integer number of periods. Here $`b\lt\delta/2`$.
The number of occupied cubes is therefore
$`O(H^{n+(n-1)b})=o(Q)`$, since $`(n-1)b\lt\delta/2`$.
Two points share a cube. Subtraction yields a simultaneous
approximation with denominator at most $`Q`$ and errors
$`\le1/M\le H^{-1-b}`$.

Since $`(1+b)/(n+\delta/2)\gt1/n`$, these are solutions from the
first assertion with fixed constants at integer scales
$`h'=\lceil(n+\delta/2)h\rceil`$. The map $`h\mapsto h'`$ is
injective and $`h'\asymp h`$. Comparing the harmonic sums therefore
proves the second density assertion.

The lower uniform exponents follow from Dirichlet's pigeonhole
argument. For simultaneous approximation take $`N=\lfloor X^{1/n}\rfloor`$
and the $`N^n+1`$ multiples starting at zero in $`N^n`$ cubes. For
the dual assertion use the fractional parts of $`a\cdot\xi`$ with
$`a\in\{0,\ldots,\lfloor X\rfloor\}^n`$ and $`\lfloor X\rfloor^n`$
equal intervals. Constants are absorbed by arbitrarily small losses
in the exponents. The density conclusions give the opposite
inequalities.

## Scope

In particular, if a real number has a uniform exponent of simultaneous
approximation to its first $`n`$ powers strictly larger than $`1/n`$,
and is transcendental over $`\mathbb Q`$, it is transcendental over
the field of broad $`E`$-values under the stated preprint input.
For $`n=1`$ exceptionally close rational approximations may still
occur on a very sparse set of scales. [Fischler and Rivoal's
Conjecture 1](https://www.numdam.org/item/10.5802/jep.249.pdf#page=6)
would have to exclude them altogether.

## Review record

On 27 December 2026 a separate OpenAI Codex session reviewed
SHA-256
`9ebd2b2dc726c6f6325bd94706c24be7d1dfe71efdb1137fef1aa3875592e83b`.
It checked the rational span of the conjugates, the filtration
at possibly singular points, the basis count over a finite real
extension, the cube count and exponent inequalities, the
pullback of logarithmic density, the one-dimensional case,
constants and lower bounds. It found no gap assuming the companion
product estimate, reviewed separately. The text now links to
that estimate and credits Long's overlapping work. The review
did not verify the preprint input
or priority and did not include a formalization.
