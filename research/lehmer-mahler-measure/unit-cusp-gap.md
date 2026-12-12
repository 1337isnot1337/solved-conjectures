# A uniform Mahler gap from one integral cusp pairing

**Partial theorem, 2026-11-29.** There is an absolute uniform gap for
every integral Lorentz isometry admitting a null vector whose pairing
with its image is minus one. The proof removes all restrictions on
the later cusp pairings and on divisibility of the positive-lattice
orbit correlations. It combines the exact cusp determinant with the
Green–Sanders quantitative idempotent theorem and Dobrowolski's
bounded-term Mahler theorem. The existence of such a cusp vector
for arbitrary small Salem isometries remains unproved, so this does
not resolve [the full Mahler target](README.md). The matrix extensions
below give a gap for any fixed number of unit-paired isotropic cusp
channels, without symmetry assumptions. Symmetric channels and negative
index two retain the sharper correlation bound proved separately below.
The final bounded-witness argument removes dependence on the channel
count for all symmetric channels: every expansion is witnessed by at
most ten columns. It gives a uniform gap for the spectral radius itself,
without norm or divisibility restrictions and regardless of expanding
multiplicities. The earlier root-lattice dilation retains a sharper
bound on its stated signed-permutation subclasses.

## Statement and arithmetic dependencies

Let $`L`$ be an integral lattice of signature $`(n+1,1)`$, and let
$`C\in O(L)`$ preserve a component of the timelike cone. Suppose
$`b\in L`$ satisfies

```math
\langle b,b\rangle=0,\qquad -\langle b,Cb\rangle=1.
```

**Theorem.** There is an absolute $`\eta>0`$, independent of the
lattice, its rank, and the isometry, such that

```math
\rho(C)=1\quad\text{or}\quad \rho(C)\ge1+\eta.
```

In the expanding case, the curvature-minus-one translation length is
$`\log\rho(C)`$, so the same class has translation length at least
$`\log(1+\eta)`$. No numerical or sharp value of $`\eta`$ is asserted.
Neither evenness nor unimodularity of $`L`$, and no restriction on
$`\det C`$, is required.

We use two established arithmetic theorems.

* For a finite abelian group $`G`$, an integer-valued function with
  Fourier algebra norm at most $`M`$ is a signed sum of at most
  $`\exp(\exp(A M^4))`$ coset indicators, for an absolute constant
  $`A`$. The representation uses at most $`M+1/100`$ distinct
  subgroups. This is the finite, integer-valued statement of
  [Green–Sanders, Theorem 1.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v168-n3-p09.pdf).
* For every positive integer $`k`$ there is $`\delta(k)>0`$ such that
  a monic integer polynomial with nonzero constant term, at most
  $`k`$ nonzero coefficients, and Mahler measure greater than one
  has measure at least $`1+\delta(k)`$. The version with exactly
  $`k`$ coefficients implies this formulation by taking a finite
  minimum. This is
  [Dobrowolski's bounded-term theorem, p. 186](https://doi.org/10.4153/CMB-1991-030-5),
  which improves the earlier Dobrowolski–Lawton–Schinzel bound.

The second theorem allows arbitrary coefficient sizes and arbitrary
exponents. These are essential freedoms here. We do not replace it
by a degree-dependent Mahler bound.

Choose $`A`$ as in Green–Sanders and set

```math
L_8=\left\lceil\exp(\exp(A\,8^4))\right\rceil,\qquad
K_8=2^8(L_8+3),\qquad
\eta=\min\{1,\delta(K_8)\}.
```

These finite constants suffice. Their numerical evaluation is not
part of the argument.

## The integral cusp determinant

Here is the part of the
[positive-lattice cusp construction](hyperbolic-geodesics.md#an-integral-cusp-and-a-positive-lattice-trace-operator)
needed for this proof. Put $`e=b`$ and $`f=Cb`$. Their span is an
integral unimodular hyperbolic plane, so
$`L=(\mathbb Ze+\mathbb Zf)\perp K`$ integrally, with $`K`$ positive
definite. Indeed, the plane component of $`v\in L`$ is
$`-\langle v,f\rangle e-\langle v,e\rangle f`$.

Composing $`C`$ with the reflection that exchanges $`e,f`$ gives an
isometry fixing $`e`$. Its block form yields

```math
C=
\begin{pmatrix}
0&1&0
\\1&q&t^*R
\\0&t&R
\end{pmatrix},
\qquad
t\in K,\quad
R\in O(K),\quad
t^*(v)=\langle t,v\rangle,\quad
q=\tfrac12\langle t,t\rangle\in\mathbb Z_{\ge0}.
```

For completeness, the image of $`f`$ under the isometry fixing
$`e`$ has the form $`f+t+qe`$. Its zero norm gives $`t^2=2q`$,
and its pairings with the images of $`K`$ give the row $`t^*R`$.
All coordinates are integral. The group $`O(K)`$ is finite:
an integral isometry has only finitely many choices for the images
of a fixed basis, whose norms are prescribed. Thus $`R^N=I`$ for
some positive integer $`N`$.

Write $`\chi_T(z)=\det(zI-T)`$. Taking the Schur complement of
$`zI-R`$ in $`zI-C`$ gives the exact rational identity

```math
\chi_C(z)
=\chi_R(z)\left[z^2-1
-z\left(q+\langle t,R(zI-R)^{-1}t\rangle\right)\right].
```

Put $`S=R+R^{-1}`$. On each eigenspace of the complexified unitary
operator $`R`$, or by pairing its conjugate eigenvalues, one has

```math
q+\langle t,R(zI-R)^{-1}t\rangle
=\frac{z-z^{-1}}2
\langle t,((z+z^{-1})I-S)^{-1}t\rangle.
```

If $`C`$ expands, let $`\tau=\rho(C)>1`$. A Lorentz isometry
preserving the timelike cone has just one expanding eigenvalue
$`\tau`$ and its reciprocal, both positive and simple; all remaining
eigenvalues have modulus one. One way to see uniqueness is that
the real expanding generalized eigenspace is totally isotropic:
apply $`C^{-j}`$ to both arguments of the invariant pairing and
let $`j`$ tend to infinity. Its dimension is at most one in
Lorentz signature. Reciprocity gives the contracting space, and
cone preservation fixes the positive sign.

Since $`\chi_R(\tau)\ne0`$, the determinant identity implies

```math
\lambda=\tau+\tau^{-1}>2,\qquad
\langle t,(\lambda I-S)^{-1}t\rangle=2.
```

Equivalently, $`\lambda`$ is the unique eigenvalue above two of
$`S+\tfrac12t\otimes t`$. The spectrum of $`S`$ lies in
$`[-2,2]`$ and the perturbation is positive of rank one.
Its Rayleigh quotient at $`t`$ gives $`\lambda\ge q-2`$.
The case $`q=0`$ has $`t=0`$ and no expanding spectrum.

If $`\tau\ge2`$, the stated theorem already follows from
$`\eta\le1`$. Hence it remains to consider $`1\lt\tau\lt2`$.
Then $`\lambda\lt5/2`$, so $`q\le4`$ and

```math
0\lt \langle t,t\rangle=2q\le8.
```

This is the only small-translation estimate needed.

## Positive orbit correlations have bounded coset complexity

On $`G=\mathbb Z/N\mathbb Z`$ define the integer-valued function

```math
c(j)=\langle t,R^jt\rangle.
```

Use normalized Fourier coefficients
$`\widehat c(\chi)=N^{-1}\sum_{j\in G}c(j)\overline{\chi(j)}`$.
Complexify the positive inner product to a Hermitian inner product,
and decompose $`t`$ orthogonally into the eigenspaces of $`R`$.
The Fourier coefficients are exactly the squared norms of these
projections, with zero coefficients for absent characters. Thus

```math
\widehat c(\chi)\ge0,\qquad
\|c\|_{A(G)}
=\sum_{\chi\in\widehat G}|\widehat c(\chi)|
=c(0)=2q\le8.
```

Apply Green–Sanders to $`c`$. There are $`L\le L_8`$ signed
cosets such that, for every integer $`j`$,

```math
c(j)=\sum_{i=1}^{L}\epsilon_i
\,1_{\{j\equiv a_i\pmod{d_i}\}},
\qquad
\epsilon_i\in\{-1,1\},\quad d_i\mid N.
```

Every subgroup of a cyclic group has this form. The number $`J`$
of distinct divisors $`d_i`$ is at most eight, since it is an
integer at most $`8+1/100`$. The number of cosets is bounded,
although their periods and residues need not be bounded.

For each coset choose its first positive representative
$`s_i\in\{1,\ldots,d_i\}`$. In particular a zero residue has
$`s_i=d_i`$. For $`|r|\lt1`$ the full correlation series is

```math
\sum_{j\ge1}c(j)r^j
=\sum_{i=1}^{L}\epsilon_i\frac{r^{s_i}}{1-r^{d_i}}.
```

Let $`\mathcal D`$ be the set of distinct periods and put

```math
D(r)=\prod_{d\in\mathcal D}(1-r^d),
```

```math
P(r)=(1-qr-r^2)D(r)
-\sum_{i=1}^{L}\epsilon_i r^{s_i+1}
 \frac{D(r)}{1-r^{d_i}}.
```

This is an integer polynomial. It has constant term one. If
$`T=\deg D=\sum_{d\in\mathcal D}d`$, then $`-r^2D(r)`$ is
the unique contribution of degree $`T+2`$:
every coset summand has degree at most $`T+1`$ because
$`s_i\le d_i`$. Therefore $`P`$ has leading coefficient
$`(-1)^{J+1}`$ and is monic up to sign.

Expanding the products gives the coefficient-count bound

```math
\#\{j:[r^j]P\ne0\}
\le 3\cdot2^J+L\,2^{J-1}
\le 2^8(L_8+3)=K_8.
```

Repeated exponents and cancellations can only reduce this count.
The denominator uses each distinct period once even when many
cosets have that period.

## The sparse polynomial preserves the whole expanding spectrum

Define the reciprocal characteristic polynomials
$`\chi_C^*(r)=r^{n+2}\chi_C(1/r)`$ and
$`\chi_R^*(r)=r^n\chi_R(1/r)`$.
The block determinant and the geometric series for
$`R(zI-R)^{-1}`$ imply

```math
\frac{\chi_C^*(r)}{\chi_R^*(r)}
=1-r^2-qr-r\sum_{j\ge1}c(j)r^j
=\frac{P(r)}{D(r)}.
```

Consequently the following is an exact polynomial identity:

```math
P(r)\chi_R^*(r)=D(r)\chi_C^*(r).
```

Both $`D`$ and $`\chi_R^*`$ have Mahler measure one, since
$`R`$ has finite order. Taking Mahler measures and using
multiplicativity therefore gives

```math
M(P)=M(\chi_C^*)=M(\chi_C)=\tau.
```

No claim that the unit-circle eigenvalues of $`C`$ are individually
cyclotomic is needed. The only inserted or cancelled factors come
from $`D`$ and $`\chi_R^*`$, whose roots are roots of unity.
In particular this step preserves $`\tau`$ itself; it does not
replace $`C`$ by a power or repeat its expanding eigenvalue.

Negate $`P`$ if needed to make it monic. Its nonzero constant term
and coefficient-count bound meet Dobrowolski's hypotheses, and
$`M(P)=\tau>1`$. Hence

```math
\tau\ge1+\delta(K_8)\ge1+\eta,
```

which proves the theorem.

## An exact characterization by circular interlacing

The remaining normalization has an equivalent polynomial formulation.
Use the established **CC-interlacing** terminology: $`P,Q\in\mathbb Z[z]`$
are coprime, have the same positive degree, have positive leading coefficients,
and their simple roots strictly alternate on the unit circle.
The numerator need not be monic, so its roots need not be roots of
unity. The definition and the Salem equation
$`(z^2-1)P-zQ=0`$ are classical.
[McKee–Smyth, Sections 2.2 and 3.1](https://arxiv.org/abs/1008.0731).

**Characterization.** Every such quotient $`Q/P`$ with $`P`$ monic
has an integral unit-cusp realization with characteristic polynomial

```math
\chi_C(z)=(z^2-1)P(z)-zQ(z).
```

Conversely, every expanding unit-cusp realization has this form
after removing the inactive orthogonal complement of the orbit of
$`t`$. The removed characteristic factors are cyclotomic. In
particular the realization and its inverse preserve the original
expanding eigenvalue, with no power or Mahler-measure loss.

To prove the forward construction, put $`d=\deg P`$ and let
$`q>0`$ be the integer leading coefficient of $`Q`$. One of the
interlacing polynomials is reciprocal and the other antireciprocal.
Thus $`H=Q/P`$ satisfies $`H(1/z)=-H(z)`$, with
$`H(\infty)=q`$ and $`H(0)=-q`$. For every root $`\zeta`$ of
$`P`$ put

```math
w_\zeta=\frac{1}{\zeta}
\lim_{z\longrightarrow\zeta}(z-\zeta)H(z).
```

These weights are real: $`H(e^{i\theta})`$ is purely imaginary
where defined. The real function $`-iH(e^{i\theta})`$ has exactly
one simple zero between successive poles. Near the pole with
argument $`\theta_\zeta`$ its leading term is
$`-w_\zeta/(\theta-\theta_\zeta)`$. Comparing signs on each
interval forces all $`w_\zeta`$ to have the same sign.
Evaluation of the partial fraction expansion at zero gives
$`\sum_\zeta w_\zeta=2q>0`$, so all weights are positive and

```math
H(z)=\sum_{P(\zeta)=0}
 w_\zeta\frac{z+\zeta}{2(z-\zeta)}
=q+\sum_{j\ge1}c_jz^{-j},
\qquad c_j=\sum_\zeta w_\zeta\zeta^j.
```

Since $`P`$ is monic with simple unit-circle roots, it is
cyclotomic. Choose $`N`$ with $`\zeta^N=1`$ for all its roots.
Division of the reciprocal integer polynomials, whose denominator
has constant term one, shows $`c_j\in\mathbb Z`$ for $`j\ge1`$.
Set $`c_0=2q`$. The sequence $`c_j`$ is periodic of period $`N`$,
symmetric under $`j\mapsto-j`$, and positive definite.

Define on $`\mathbb Z^N`$ the integral Gram matrix
$`B_{ij}=c_{j-i}`$, with indices modulo $`N`$.
It is positive semidefinite, of rank exactly $`d`$, since its
Fourier eigenvalues are the $`d`$ positive weights above,
multiplied by $`N`$, and otherwise zero.
Its rational kernel has saturated intersection with $`\mathbb Z^N`$.
Consequently

```math
K=\mathbb Z^N/(\ker B\cap\mathbb Z^N)
```

is a free integral positive lattice. The cyclic shift descends
to a finite-order integral isometry $`R`$, and $`t=[e_0]`$
has norm $`2q`$. Its orbit spans $`K`$, and the eigenvalues of
$`R`$ are exactly the distinct roots of $`P`$, so $`\chi_R=P`$.
The integral cusp block on $`U\perp K`$ now has the claimed
characteristic polynomial by the determinant formula.
It preserves a timelike-cone component: for the timelike vector
$`e+f`$ its pairing with its image is $`-q-2\lt0`$.

For the converse, replace $`K`$ by the integral orbit lattice
$`K_0=\sum_j\mathbb ZR^jt`$. The orthogonal complement is
$`C`$-invariant and has only the finite-order spectrum of
$`R`$. On $`K_0`$ the vector $`t`$ is cyclic, so $`R`$ has
distinct eigenvalues and the denominator $`P=\chi_R`$ is
monic cyclotomic. The scalar function

```math
H(z)=q+\langle t,R(zI-R)^{-1}t\rangle
```

has a positive weight at every pole. Its numerator $`Q=PH`$
is integral, of degree $`\deg P`$, with leading coefficient
$`q`$. There is no pole cancellation. On each circular interval
the function $`-iH(e^{i\theta})`$ is strictly increasing:
each term is a negative positive-weight multiple of a cotangent.
It runs from minus infinity to plus infinity and has exactly one
simple zero. These are all the zeros of $`Q`$, proving
CC-interlacing.

Thus the theorem gives a uniform gap for the entire classical
CC construction with monic denominator, including nonmonic
numerators. It does not convert arbitrary Salem polynomials to
that construction. The all-Salem classification in
[McKee–Smyth, Theorem 7.3](https://arxiv.org/abs/1008.0731)
also allows SS-interlacing quotients with extra Salem poles.
Such poles cannot occur in the positive finite-orbit correlation
used here. Removing them while controlling the original Mahler
measure is an additional problem, not a consequence of the
classification.

## Successful normalizations from product interlacing and expansive seeds

Two established constructions admit explicit reductions to the preceding
CC realization. These are applications of the preceding unit-cusp gap, not
claims that the underlying Salem constructions are new or that every
Salem number belongs to either input class.

First take the product construction in
[McKee–Smyth, Theorem 3.2(ii)](https://arxiv.org/abs/1008.0731).
Let $`h_i=Q_i/P_i`$ be CC quotients with $`P_i`$ monic, and let
$`\tau>1`$ be the Salem root produced by

```math
h_1(z)h_2(z)=\frac{(z-1)^2}{z}.
```

**Product normalization.** If $`\tau+\tau^{-1}\lt\sqrt6`$, the same
$`\tau`$ has a monic-denominator CC realization, with no power loss.

Use the exact real transformation from McKee–Smyth, Section 2.5:

```math
x=\sqrt z+\frac1{\sqrt z},\qquad
f_i(x)=\frac{\sqrt z}{z-1}h_i(z)=\frac{u_i(x)}{v_i(x)}.
```

The reduced $`v_i`$ are monic integral, the $`u_i`$ are integral, and
the quotients are odd with positive simple residues at poles in
$`[-2,2]`$. If $`q_i\ge1`$ is the leading coefficient of $`Q_i`$,
their Laurent expansions are

```math
f_i(x)=\frac{q_i}{x}+\frac{m_{2,i}}{x^3}
       +\frac{m_{4,i}}{x^5}+\cdots,
\qquad m_{2j,i}\in\mathbb Z_{\ge0}.
```

Integrality follows by division by monic $`v_i`$; positivity follows
from the symmetric positive pole measure. If $`m_{2,i}=0`$, that
measure is supported at zero, so $`f_i=q_i/x`$ exactly.
At the positive solution $`x=\sqrt\tau+1/\sqrt\tau>2`$ one has
$`f_1f_2=1`$. If both $`q_i\ge2`$ and $`q_1q_2\ge6`$, then
$`x^2\ge q_1q_2\ge6`$, contrary to the stated range.
The remaining possibility is $`q_1=q_2=2`$. Both second moments
cannot vanish, since that would give $`x=2`$. Hence

```math
1=f_1(x)f_2(x)\ge\frac4{x^2}+\frac2{x^4},
\qquad x^2\ge2+\sqrt6,
```

again a contradiction. Thus, after exchanging indices, $`q_2=1`$.

Now $`u_2`$ is monic. Put $`g(x)=x-1/f_2(x)`$. Strict interlacing
gives positive residues
$`-v_2(\beta)/u_2'(\beta)`$ at the zeros $`\beta`$ of $`u_2`$,
all in $`(-2,2)`$. The function is odd and tends to zero at infinity;
it is either zero or another positive Stieltjes quotient. Its inverse
circular transformation is explicit:

```math
h_g(z)=\frac{z-1}{\sqrt z}g(x)
=\frac{(z-1)((z+1)Q_2(z)-(z-1)P_2(z))}{zQ_2(z)}.
```

Both $`P_2,Q_2`$ are monic and one is reciprocal while the other is
antireciprocal, so $`P_2(0)+Q_2(0)=0`$. The numerator is divisible
by $`z`$ over the integers. After cancellation the denominator divides
the monic cyclotomic polynomial $`Q_2`$. The only possible nonzero
common root before reduction is $`z=1`$: at any other root of $`Q_2`$
the remaining numerator is a nonzero multiple of $`P_2`$. The positive
real residues give CC-interlacing after this endpoint cancellation,
unless $`h_g=0`$.

The sum $`h=h_1+h_g`$ is therefore CC with monic cyclotomic
denominator $`D`$ and integral numerator $`N`$. Finally,

```math
f_1f_2=1
\quad\Longleftrightarrow\quad f_1+g=x
\quad\Longleftrightarrow\quad h(z)=z-z^{-1}
```

away from the unit circle. All introduced denominators have only
unit-circle roots. Thus $`(z^2-1)D-zN`$ retains the original Salem
pair and has only cyclotomic extras. Its integral unit cusp has the
same $`\tau`$, so $`\tau\ge1+\eta`$ in the stated range. The
complementary range already has the explicit positive lower bound
$`\tau\ge(\sqrt6+\sqrt2)/2`$.

The second application covers the classical class $`A_2`$ of Salem
numbers obtained from a monic expansive integer polynomial with
constant term of absolute value two, using the Bertin–Boyd
Q-construction. The precise input is their Theorem A, restated as
[Guichard–Verger-Gaugry, Theorem 2.1](https://arxiv.org/abs/1402.6681).
For a Salem minimal polynomial $`T`$, that theorem supplies
$`S=KT`$, with $`K`$ cyclotomic, $`S`$ simple and $`S(1)\ne0`$,
and a reciprocal $`L\in\mathbb Z[z]`$ of degree $`\deg S-1`$.
At $`q=2`$, $`L`$ is monic, all its roots are on the unit circle,
and its upper-half-circle roots occur immediately before the
corresponding unit roots of $`S`$. Its endpoint condition is
$`L(1)\ge-S(1)>0`$. The construction below also handles equality
in this endpoint condition.

**Expansive-seed normalization.** Every $`\tau\in A_2`$ admits an
integral Lorentz unit cusp with characteristic polynomial exactly
$`(z-1)K(z)T(z)`$. In particular $`\tau\ge1+\eta`$.

The construction is

```math
D(z)=L(z),\qquad
N(z)=\frac{(z-1)((z+1)L(z)-S(z))}{z}.
```

The numerator is integral because $`S(0)=L(0)=1`$. To check its
positive residues and both parity cases, put $`y=z+z^{-1}`$.
If $`\deg S=2d`$, write

```math
S=z^dp(y),\qquad L=(z+1)z^{d-1}a(y),\qquad
\frac ND=(z-z^{-1})\left(1-\frac{p(y)}{(y+2)a(y)}\right).
```

The monic $`a`$ strictly interlaces $`p`$ and has all its roots in
$`(-2,2)`$. The real quotient in parentheses tends to zero and
has positive residues
$`-p(\beta)/((\beta+2)a'(\beta))`$ at its $`a`$-roots and
$`-p(-2)/a(-2)`$ at minus two.

If $`\deg S=2d+1`$, the simple root at minus one instead belongs
to $`S`$, and

```math
S=(z+1)z^dp(y),\qquad L=z^da(y),\qquad
\frac ND=(z-z^{-1})\left(1-\frac{p(y)}{a(y)}\right).
```

Writing $`\lambda_1<\cdots<\lambda_d`$ for the roots of $`p`$
and $`\beta_1<\cdots<\beta_d`$ for those of $`a`$, the supplied
ordering is

```math
-2\lt\beta_1\lt\lambda_1\lt\beta_2\lt\cdots
\lt\lambda_{d-1}\lt\beta_d\lt2\lt\lambda_d.
```

Hence every residue $`-p(\beta_i)/a'(\beta_i)`$ is positive.
The quotient again tends to zero. In either parity the circular
quotient therefore has positive simple pole weights and is CC.
Their positive sum gives a positive leading coefficient for $`N`$
and $`\deg N=\deg D`$.
There is no common factor of $`N,D`$: $`L(1)\ne0`$, and at every
root $`\zeta`$ of $`L`$ the numerator is
$`-(\zeta-1)S(\zeta)/\zeta\ne0`$. Directly,

```math
(z^2-1)D(z)-zN(z)=(z-1)S(z)=(z-1)K(z)T(z).
```

The preceding inverse construction supplies the asserted integral
lattice, finite positive orbit and exact target spectrum. The factor
$`K`$ permits nonconstant finite-order additions, so this application
goes beyond the fixed-direction interlacer criterion in the
[completion note](periodic-cusp-completion.md).
For $`A_q`$ with $`q>2`$, the same primary theorem only gives
leading coefficient $`q-1`$ for $`L`$; unit-circle roots then need
not be roots of unity. No normalization or uniform gap for those
classes is asserted here.

The [exact replay](verify_unit_cusp_gap.py) reconstructs the positive
integral orbit lattices in both parity cases for
$`T=z^4-z^3-z^2-z+1`$, with $`K=1`$ and $`K=z+1`$. It checks the
isometry, Lorentz signature, unit pairing and characteristic polynomial.
The same target exercises a product quotient with a nonzero Schur
complement and $`\tau+\tau^{-1}\lt\sqrt6`$. These are algebraic
controls of the constructions; the general assertions follow from
the proofs above.

## Several symmetric cusp channels

The same method gives a uniform Mahler gap for each fixed number of
coupled channels. The arithmetic cost is derived from the small-measure
assumption; it is not an additional bounded-coefficient hypothesis.

Fix $`k\ge1`$. Let $`L`$ be an integral lattice of signature
$`(n+k,k)`$ and $`C\in O(L)`$. Suppose there are totally isotropic
integral frames $`e_1,\ldots,e_k`$ and $`f_i=Ce_i`$ such that
$`\langle e_i,f_j\rangle=-\delta_{ij}`$. Their span is unimodular,
so it splits off integrally and has positive definite orthogonal
complement $`K`$. Exchanging the two frames gives the block form

```math
C=\begin{pmatrix}
0&I_k&0
\\I_k&Q&T^*R
\\0&T&R
\end{pmatrix},
\qquad
R\in O(K),\quad T:\mathbb Z^k\longrightarrow K,\quad
Q\in M_k(\mathbb Z),\quad Q+Q^{\mathsf T}=T^*T.
```

Here $`T^*`$ is the adjoint for the positive inner product on
$`K`$ and the usual inner product on the port space.
Impose the following symmetry conditions:

```math
Q=Q^{\mathsf T},\qquad
T^*R^jT=(T^*R^jT)^{\mathsf T}\quad(j\in\mathbb Z).
```

They hold, for example, if $`Q`$ is symmetric and a positive-lattice
involution conjugates $`R`$ to $`R^{-1}`$ while acting on every
column of $`T`$ by the same sign. The conditions allow noncommuting
correlation matrices, as the control below shows.

**Theorem.** For each fixed $`k`$ there is an absolute
$`\eta_k>0`$ such that every isometry with these geometric and
symmetry properties satisfies

```math
M(\chi_C)=1\quad\text{or}\quad M(\chi_C)\ge1+\eta_k.
```

The conclusion concerns the entire Mahler measure, including all
expanding pairs with multiplicity. It does not replace the target
by a power, and does not require that there be only one pair.

As before $`R`$ has finite order. Put $`S=R+R^{-1}`$ and
$`H=S+\tfrac12TT^*`$ on the positive space. The block determinant
and the symmetry of all compressed moments give, for $`y=z+z^{-1}`$,

```math
\chi_C(z)=\chi_R(z)(z^2-1)^k
\det\left(I_k-\tfrac12 T^*(yI-S)^{-1}T\right).
```

Indeed, the initial Schur complement is
$`(z^2-1)I_k-z[Q+T^*R(zI-R)^{-1}T]`$.
Transpose symmetry allows averaging the resolvent of $`R`$ with
that of $`R^{-1}`$, giving the displayed expression exactly.
The matrix determinant lemma then gives

```math
z^n\chi_H(z+z^{-1})
=\frac{\chi_C(z)\chi_R(z)}{(z^2-1)^k}.
```

The spectrum of $`H`$ lies above or at minus two, since
$`S\ge-2I`$ and the perturbation is positive.
All nonunit roots of $`\chi_C`$ therefore correspond, with
multiplicity, to eigenvalues $`\lambda>2`$ of $`H`$ via
$`\lambda=\tau+\tau^{-1}`$, $`\tau>1`$.
There are at most $`k`$ such eigenvalues by the rank of the
perturbation, and $`M(\chi_C)`$ is the product of these $`\tau`$.

Suppose $`1\lt M(\chi_C)\lt2`$; the case at least two is immediate.
Every expanding $`\tau`$ is less than two, so the largest
eigenvalue of $`H`$ is less than $`5/2`$. It follows that

```math
\tfrac12TT^*=H-S\lt\tfrac92 I.
```

Every column $`t_i`$ of $`T`$ has squared norm less than nine.
Its squared norm is the even integer $`2Q_{ii}`$, hence at most
eight. For a common period $`N`$ define
$`c_{ij}(a)=\langle t_i,R^at_j\rangle`$ on $`\mathbb Z/N\mathbb Z`$.
Spectral projections $`E_\zeta`$ of the unitary complexification
of $`R`$ and Cauchy–Schwarz give

```math
\|c_{ij}\|_A
=\sum_\zeta |\langle E_\zeta t_i,E_\zeta t_j\rangle|
\le \|t_i\|\,\|t_j\|\le8.
```

Each entry is integer-valued. Apply Green–Sanders to all $`k^2`$
entries, with at most $`L_8`$ signed cosets for each entry.
Let $`D(x)`$ be the product of $`1-x^d`$ over all distinct
coset periods occurring. There are at most $`J=8k^2`$ such
periods; a smaller actual number only improves the bound.
The integer matrix polynomial

```math
B(x)=D(x)\left[(1-x^2)I_k-xQ
-x\sum_{a\ge1}(T^*R^aT)x^a\right]
```

is obtained entrywise by the same finite coset denominator clearing.
Its constant matrix is $`I_k`$. If $`d_D=\deg D`$, its unique
coefficient of degree $`d_D+2`$ is a scalar unit times $`I_k`$;
all off-diagonal entries have degree at most $`d_D+1`$.
Consequently $`P_k(x)=\det B(x)`$ has constant term one and
leading coefficient of absolute value one. Each entry has at
most $`2^{8k^2}(L_8+3)`$ nonzero coefficients, so

```math
\#\{a:[x^a]P_k\ne0\}
\le K^{(k)}
:=k!\left[2^{8k^2}(L_8+3)\right]^k.
```

The reciprocal block determinant gives the exact identity

```math
P_k(x)\chi_R^*(x)=D(x)^k\chi_C^*(x).
```

Thus $`M(P_k)=M(\chi_C)`$, since both other factors are
cyclotomic. Dobrowolski applies after a possible sign change,
and $`\eta_k=\min\{1,\delta(K^{(k)})\}`$ proves the theorem.
This argument alone retains dependence on $`k`$. The final
bounded-witness theorem removes it for symmetric channels by selecting
at most ten expanding columns. The next theorem removes
the symmetry assumptions for $`k=2`$ with the same correlation
bound. The later spectral-count argument removes them for every
fixed $`k`$, with a larger arithmetic cost.

**A coupled control.** Take $`K=\mathbb Z^8`$, cyclic shift
$`Re_i=e_{i+1}`$ with indices modulo eight, and

```math
t_1=e_0-e_1,\qquad t_2=e_7-e_2,\qquad Q=I_2.
```

The involution $`e_i\mapsto e_{1-i}`$ reverses $`R`$ and
negates both columns, proving the required symmetry for every
moment. The first two moments are

```math
T^*RT=\begin{pmatrix}-1&1\\1&0\end{pmatrix},
\qquad
T^*R^2T=\begin{pmatrix}0&-1\\-1&0\end{pmatrix}.
```

They do not commute, so no orthogonal change of port basis
diagonalizes all correlations into independent scalar channels.
The exact replay checks

```math
\chi_C(z)=(z-1)^3(z+1)(z^8-z^5-z^4-z^3+1),
```

```math
\chi_H(y)=y(y-2)(y^2-2)(y^4-4y^2-y+1),
```

and the full matrix denominator-clearing identity.
Exact inertia gives one eigenvalue of $`H`$ above two and
none at or above $`5/2`$, so this is an expanding coupled
example in the nontrivial range $`1\lt M(\chi_C)\lt2`$.

The replay includes a second designed control with two expanding
pairs. Use the cyclic shift on $`\mathbb Z^{26}`$ and
$`t_1=e_{21}-e_6`$, $`t_2=e_{24}-e_3`$, again with $`Q=I_2`$.
The same involution negates both columns and reverses the shift.
Exact inertia gives two eigenvalues of $`H`$ above two, exactly
one above $`a+a^{-1}`$, and none at or above $`b+b^{-1}`$, where
$`a=231/200`$ and $`b=173/100`$. Neither cutoff is an eigenvalue.
Thus the smaller expanding root is less than $`a`$ and the
larger less than $`b`$, proving

```math
1\lt M(\chi_C)\lt ab=\frac{39963}{20000}\lt2.
```

The full denominator-clearing identity is checked for this
thirty-dimensional integral isometry as well. Its two expanding
pairs cannot both occur in a Lorentz isometry, so the fixed-rank
theorem applies to actual full spectra beyond the scalar setting.

## Two negative directions without the symmetry assumptions

For a two-dimensional cusp frame, the symmetry assumptions can be
removed entirely. Retain the integral frame and block form above
with $`k=2`$, so $`Q+Q^{\mathsf T}=T^*T`$, but impose no symmetry
on $`Q`$ or on $`T^*R^jT`$.

**Theorem.** Every such isometry of signature $`(n+2,2)`$ satisfies

```math
M(\chi_C)=1\quad\text{or}\quad M(\chi_C)\ge1+\eta_2,
```

with the same constant $`\eta_2`$ as in the fixed-rank theorem.
The unit pairing of the two isotropic frames remains an explicit
geometric hypothesis.

Only the column-norm estimate requires a new argument. The initial
Schur determinant, entrywise Fourier bound, and denominator clearing
never required symmetry. In particular, once the column norms are
at most $`\sqrt8`$, they give exactly
$`P_2\chi_R^*=D^2\chi_C^*`$ and $`M(P_2)=M(\chi_C)`$.
The skew part of $`Q`$ need not be bounded: its coefficient sizes
do not enter the bounded-term theorem. If $`T=0`$, all correlations
vanish and the empty product $`D=1`$ is allowed. Unlike the scalar
case, a nonzero skew $`Q`$ can still give expansion in this case.

Assume $`1\lt M(\chi_C)\lt2`$. First, no expanding real eigenvalue
can be negative. For $`|z|>1`$ define

```math
\mathcal H(z)=Q+T^*R(zI-R)^{-1}T.
```

The relation $`Q+Q^{\mathsf T}=T^*T`$ gives

```math
\frac{\mathcal H(z)+\mathcal H(z)^*}{2}
=\frac{|z|^2-1}{2}\,
T^*(zI-R)^{-*}(zI-R)^{-1}T\ge0.
```

If $`z`$ is an eigenvalue of $`C`$ outside the unit circle, the
Schur determinant has a nonzero kernel vector for
$`(z-z^{-1})I_2-\mathcal H(z)`$.
Taking its Hermitian quadratic form shows
$`\Re(z-z^{-1})\ge0`$, and therefore $`\Re z\ge0`$.
Real expanding eigenvalues are positive.

Write $`\mathcal A=C+C^{-1}`$, self-adjoint for the indefinite
lattice pairing. For each frame vector, the block form gives

```math
\langle e_i,e_i\rangle=0,\qquad
\langle e_i,\mathcal A e_i\rangle=-2,\qquad
\langle e_i,\mathcal A^2e_i\rangle=-2Q_{ii}.
```

Consequently, if a real monic quadratic $`p(x)=x^2-sx+t`$ makes
the quadratic form $`\langle v,p(\mathcal A)v\rangle`$ nonnegative,
then $`Q_{ii}\le s`$.

The real generalized expanding and contracting spaces of $`C`$
are totally isotropic and pair nondegenerately with each other.
If their common dimension is $`m`$, their sum has signature
$`(m,m)`$ and its orthogonal complement is invariant.
Since the negative index is two, $`m`$ is one or two.
These assertions include Jordan blocks: invariance of the pairing
and decay under the appropriate positive or negative iterates give
isotropy, while nonreciprocal generalized eigenspaces are orthogonal.

**Two expanding directions.** Here the orthogonal unit-spectrum
complement is positive definite. On the two-dimensional expanding
space, let $`\lambda_1,\lambda_2`$ be the eigenvalues of
$`\mathcal A`$, with algebraic multiplicity. The polynomial

```math
p(x)=(x-\lambda_1)(x-\lambda_2)
```

annihilates both expanding and contracting spaces. This follows
from Cayley–Hamilton on the expanding space: the contracting
restriction of $`C`$ is dual to its inverse, so the two
restrictions of $`\mathcal A`$ have the same polynomial.
On the positive unit-spectrum complement, $`\mathcal A`$ is
self-adjoint with spectrum in $`[-2,2]`$.
Either both $`\lambda_j>2`$, or they are nonreal conjugates.
In either case $`p`$ is positive on $`[-2,2]`$. Thus
$`\langle v,p(\mathcal A)v\rangle\ge0`$ on the whole space.

If the expanding roots are real $`\tau_1,\tau_2>1`$, put
$`m_0=\tau_1\tau_2=M(\chi_C)\lt2`$. Then

```math
s=\tau_1+\tau_1^{-1}+\tau_2+\tau_2^{-1}
\le 2+m_0+m_0^{-1}\lt\tfrac92.
```

The first inequality follows from
$`(\tau_1-1)(\tau_2-1)\ge0`$.
If the expanding roots are nonreal conjugates of modulus
$`a>1`$, then $`a^2=M(\chi_C)\lt2`$, and

```math
s=2\Re(\tau+\tau^{-1})
\le2(a+a^{-1})\lt3\sqrt2\lt\tfrac92.
```

Hence $`Q_{ii}\le4`$ in both cases.

**One expanding direction.** There is one positive root
$`\tau>1`$, with $`\lambda=\tau+\tau^{-1}\lt5/2`$.
The orthogonal unit-spectrum complement is Lorentz. Its restriction
$`U`$ preserves a component of the timelike cone and fixes a
nonzero vector $`w`$ of nonpositive norm, as follows.

First, any nonzero eigenvector $`(x,y,v)`$ of the full block
matrix for eigenvalue minus one has $`y=-x`$, and hence norm
$`2\|x\|^2+\|v\|^2>0`$. Second, a Lorentz isometry preserving
the future cone induces a continuous self-map of its compact
section $`\{(1,u):\|u\|\le1\}`$, by dividing the image by its
positive time coordinate. Brouwer's fixed-point theorem gives
a nonzero future vector of nonpositive norm with a positive
eigenvalue. For a unit-spectrum isometry that eigenvalue must
be one. If $`U`$ instead reversed the cone, apply this argument
to $`-U`$; it would give a nonpositive-norm eigenvector of
$`U`$ for minus one, contrary to the block calculation.
Thus $`U`$ preserves the cone and has the claimed fixed $`w`$.

On this complement put $`B=2I-(U+U^{-1})`$.
The orthogonal complement of $`w`$ is positive semidefinite,
and both $`(I-U)v`$ and $`Bv`$ belong to it. Consequently

```math
\langle v,Bv\rangle
=\langle (I-U)v,(I-U)v\rangle\ge0,\qquad
\langle v,B^2v\rangle=\langle Bv,Bv\rangle\ge0.
```

It follows that $`p(x)=(x-\lambda)(x-2)`$ gives

```math
\langle v,p(U+U^{-1})v\rangle
=(\lambda-2)\langle v,Bv\rangle+\langle v,B^2v\rangle
\ge0.
```

This proof also covers parabolic Jordan blocks. The polynomial
annihilates the expanding and contracting plane, so the full
quadratic form $`p(\mathcal A)`$ is nonnegative.
Therefore $`Q_{ii}\le\lambda+2\lt9/2`$ in this case as well.

In all cases $`\|t_i\|^2=2Q_{ii}\le8`$. The existing entrywise
Green–Sanders decomposition and exact determinant transfer now
prove the stated gap without reversibility.

**Nonsymmetric control.** In the twenty-six-cycle example,
replace only the second column by $`t_2=e_{25}-e_4`$, leaving
$`t_1=e_{21}-e_6`$ and $`Q=I_2`$ unchanged. The second moment is

```math
T^*R^2T=\begin{pmatrix}0&1\\0&0\end{pmatrix},
```

so the previous symmetry hypothesis fails. Exact characteristic
polynomials nevertheless agree with the symmetric control.
The new isometry therefore has the same two expanding pairs and
the same bound $`M(\chi_C)\lt39963/20000`$. The replay checks
this equality, integral isometry, and the full nonsymmetric
denominator-clearing identity. It also checks the empty-denominator
case with $`T=0`$ and nonzero skew $`Q`$.

## Any fixed number of cusp channels

The symmetry restriction can also be removed in arbitrary fixed
negative index. Keep only the geometric unit-frame hypotheses and
the integral block form from the preceding sections.

**Theorem.** For every fixed $`k\ge1`$ there is a constant
$`\gamma_k>0`$, independent of the positive rank, lattice and
isometry, such that

```math
M(\chi_C)=1\quad\text{or}\quad M(\chi_C)\ge1+\gamma_k.
```

No symmetry of $`Q`$ or of the orbit correlations is required.
The measure is preserved exactly in the arithmetic transfer. The
unit-paired maximal isotropic frame remains a hypothesis; the
theorem does not supply such a frame for an arbitrary isometry.

The new estimate is

```math
1\lt M(\chi_C)\lt2
\quad\Longrightarrow\quad
\mathop{\rm tr}Q\le21k,\qquad \|t_i\|^2\le42k.
```

It follows from finite-dimensional spectral counting in an
indefinite inner product. The underlying rank-plus-twice-index
counting principle is established spectral theory; see
[Philipp, 2011](https://arxiv.org/abs/1111.3011).
Here is the elementary matrix argument, including generalized
eigenspaces, to specify exactly what is used.

**Counting lemma.** Let $`J`$ be a nonsingular Hermitian matrix of
negative index $`k`$, and suppose $`A^*J=JA`$. For real $`x`$
outside the real spectrum of $`A`$, let $`N_A(x)`$ count the real
eigenvalues below $`x`$, with algebraic multiplicity. Then

```math
\left|N_A(x)-\nu_-\bigl(J(A-xI)\bigr)\right|\le k,
```

where $`\nu_-`$ denotes the negative inertia of a Hermitian form.

To prove this, decompose into real generalized eigenspaces and
pairs of nonreal conjugate generalized eigenspaces. On the real
space for $`\lambda`$, let the signature of $`J`$ be
$`(p_\lambda,q_\lambda)`$. The restriction is
$`A=\lambda I+N`$ with $`N`$ nilpotent and self-adjoint for
that form. The Hermitian family
$`J[(\lambda-x)I+tN]`$, $`0\le t\le1`$, is nonsingular.
Its negative inertia is therefore $`p_\lambda`$ if
$`\lambda\lt x`$, and $`q_\lambda`$ if $`\lambda>x`$.
A conjugate nonreal pair has signature $`(m,m)`$.
Its contribution to $`\nu_-(J(A-xI))`$ is $`m`$: it is constant
as $`x`$ varies on the real line, and has that value for large
positive $`x`$.

Write $`q_{\lt x}`$ for the sum of the $`q_\lambda`$ below
$`x`$. The negative indices of all primary spaces add to $`k`$,
so the preceding contributions give the exact identity

```math
N_A(x)-\nu_-\bigl(J(A-xI)\bigr)=2q_{\lt x}-k.
```

This proves the lemma without a diagonalizability assumption.
In particular, for two matrices self-adjoint for the same form,
the Hermitian rank perturbation bound gives

```math
|N_A(x)-N_{A_0}(x)|
\le \mathop{\rm rank}(A-A_0)+2k.
```

**Comparison on the unit circle.** In the cusp coordinates, set

```math
C_0=\begin{pmatrix}
0&I_k&0
\\I_k&0&0
\\0&0&R
\end{pmatrix}.
```

For the positive inner product that makes both frames orthonormal
and retains the given positive metric on $`K`$, this matrix is
orthogonal. It also preserves the original indefinite form.
Whitening the positive metric for this argument gives a Hermitian
signature matrix $`J`$ with negative index $`k`$. No integral
change of basis is needed or asserted. The difference $`C-C_0`$
has image in $`\mathop{\rm span}\{f_i\}\oplus\mathop{\rm im}T`$,
so its rank is at most $`2k`$.

Choose $`|\xi|=1`$ outside both spectra, and put

```math
A=i(I+\xi^{-1}C)(I-\xi^{-1}C)^{-1},\qquad
A_0=i(I+\xi^{-1}C_0)(I-\xi^{-1}C_0)^{-1}.
```

Both are self-adjoint for $`J`$. The resolvent identity implies
$`\mathop{\rm rank}(A-A_0)\le2k`$. For
$`z=\xi e^{i\theta}`$, $`0\lt\theta\lt2\pi`$, the scalar Cayley
transform is $`-\cot(\theta/2)`$, strictly increasing from minus
infinity to infinity. Consequently the difference between the
two cumulative eigenvalue counts along that cut unit circle is
bounded in absolute value by $`4k`$. Counts use algebraic
multiplicity, and one-sided limits cover the finitely many
eigenvalue angles.

Let $`\mu`$ be the unit-circle eigenvalue counting measure of
$`C`$ minus that of $`C_0`$. If $`m`$ is the dimension of the
generalized expanding space of $`C`$, then $`m\le k`$: that space
is totally isotropic, as is the contracting space, and their
dimensions agree. Hence

```math
\mu(\mathbb T)=-2m,\qquad |\mu(\mathbb T)|\le2k.
```

The function $`\theta\mapsto\Re(\xi e^{i\theta})`$ has total
variation four. Stieltjes integration by parts, using the
cumulative-count bound and the endpoint mass, therefore gives

```math
\left|\Re\mathop{\rm tr}_{|z|=1}C-\mathop{\rm tr}C_0\right|
\le 2k+4(4k)=18k.
```

Here the first trace sums only the unit-circle eigenvalues, with
multiplicity. All eigenvalues of $`C_0`$ lie on that circle.
If $`M(\chi_C)\lt2`$, each expanding root has modulus less than
two, and each of its contracting partners has modulus less than
one. The absolute value of the real part of their total sum is
at most $`3m\le3k`$. Since the block form gives
$`\mathop{\rm tr}C-\mathop{\rm tr}C_0=\mathop{\rm tr}Q`$, it follows
that $`\mathop{\rm tr}Q\le21k`$.
Finally, $`2Q_{ii}=\|t_i\|^2\ge0`$, so
$`\|t_i\|^2\le2\mathop{\rm tr}Q\le42k`$, as claimed.

**Arithmetic conclusion.** Put $`M_k=42k`$ and
$`L_{M_k}=\lceil\exp(\exp(A M_k^4))\rceil`$, using the same
Green–Sanders constant as before. Spectral Cauchy–Schwarz bounds
every entry's Fourier algebra norm by $`M_k`$. The previously
proved entrywise denominator clearing thus uses at most
$`M_k k^2`$ distinct periods and produces the same exact identity
$`P_k\chi_R^*=D^k\chi_C^*`$, with $`P_k`$ integral, monic up to
sign, and constant term one. The number of its nonzero
coefficients is at most

```math
\widetilde K_k
=k!\left[2^{M_k k^2}(L_{M_k}+3)\right]^k.
```

Thus $`M(P_k)=M(\chi_C)`$, and
$`\gamma_k=\min\{1,\delta(\widetilde K_k)\}`$ proves the theorem.
The sharper cost eight from the scalar, symmetric-channel and
index-two arguments is retained on those subclasses.
The dependence on $`k`$ and the unit-frame normalization remain
unresolved for general inputs. Even a uniform realization for all
Salem numbers would address the Salem gap; unrestricted Mahler
measure, with arbitrarily many expanding conjugates, requires a
further reduction.

**Exact spectral-count control.** The replay uses a cyclic shift
on $`\mathbb Z^6`$ with three columns
$`t_j=e_{2j}-e_{2j+1}`$, $`j=0,1,2`$, and coupling

```math
Q=\begin{pmatrix}1&1&-1\\-1&1&1\\1&-1&1\end{pmatrix}.
```

Both the coupling and the first compressed moment are nonsymmetric.
The replay verifies integral isometry, the rank-six comparison
with $`C_0`$, the rational realification of the complex Cayley
transform, and its exact inertia counts against Sturm counts.
It also checks the complete three-channel determinant transfer.
This finite algebraic control is not used as a proof of the
uniform spectral-count or Mahler bound.

## A gap independent of the number of norm-two symmetric channels

For norm-two columns, the symmetry assumptions give a stronger
conclusion that is uniform in the number of channels as well.
Retain the unit-frame block form, assume $`Q=Q^{\mathsf T}`$ and
$`T^*R^jT=(T^*R^jT)^{\mathsf T}`$ for every $`j`$, and suppose
every nonzero column of $`T`$ has squared norm two.

**Theorem.** There is an absolute $`\sigma_*>1`$, independent of both
lattice rank and channel count, such that

```math
\rho(C)=1\quad\text{or}\quad \rho(C)\ge\sigma_*.
```

On the signed-permutation root-lattice blocks described below,
the spectral-radius lower bound is Lehmer's number $`\tau_{\mathrm L}`$.
The construction uses an actual integer symmetric matrix, with
exactly the same expanding spectrum and only cyclotomic extra
factors. It does not use a reflection-group quotient or an
unbounded power of the target.
We first give the Mahler bound $`1+\varepsilon_*`$ and then prove
the spectral-radius conclusion, which also allows arbitrarily many
expanding pairs.

**The orbit lattice and its reversal.** Zero columns split off
two-dimensional swap blocks and contribute only unit roots.
Let

```math
\Lambda=\mathop{\rm span}_{\mathbb Z}\{R^jt_i:i,j\}
```

for the remaining columns. It is a positive integral lattice
generated by norm-two roots, hence an orthogonal sum of ADE root
lattices. This is the standard simply-laced root-system
classification, recalled in
[McMullen, Section 6](https://people.math.harvard.edu/~ctm/papers/home/text/papers/cox/cox.pdf).
The positive orthogonal complement of its real span is inactive
and contributes only the finite-order spectrum of $`R`$.

Define $`I`$ on the spanning roots by

```math
I(R^jt_i)=R^{-j}t_i.
```

The symmetry of all compressed moments makes this map preserve
every pairwise inner product. Any relation maps to a vector of
norm zero, so positivity makes it well-defined. It is an integral
isometric involution of $`\Lambda`$, fixes every column, and
satisfies $`IRI=R^{-1}`$.

Because $`T^*T=2Q`$ is even entrywise, two norm-two columns are
parallel or orthogonal: the possible nonparallel root pairings
are minus one, zero and one, and only zero is even.
Repeated parallel columns are allowed throughout the proof.

**An exact integer symmetric dilation.** First suppose the active
root components have standard coordinate realizations in which
both $`R`$ and $`I`$ are signed permutation matrices.
This includes components of type $`A_r`$ and $`D_r`$ with
$`r\ne4`$, with permutations of isomorphic components allowed.
For $`A_r`$, extend the usual sum-zero realization to its full
$`r+1`$ coordinate space using the signed-permutation representation
of its automorphism group. This is a group representation, so the
reversing relation is preserved. For $`A_1`$, use the transposition
of its two coordinates for the nontrivial automorphism.
The added constant lines are unmarked and invariant, and their
finite-order trace spectrum adds only cyclotomic factors.
The $`D_4`$ triality case is retained among the exceptional
components below unless a signed-permutation realization is
already available.

Put $`J=RI`$. It is a signed-permutation involution, hence a
symmetric orthogonal matrix. The operator
$`S=R+R^{-1}`$ commutes with $`I`$. On the positive eigenspace
$`V_+`$ of $`I`$, with orthogonal projection $`P_+`$,

```math
S|_{V_+}=2P_+JP_+.
```

Every column lies in $`V_+`$. On $`V_-`$ the update
$`TT^*/2`$ vanishes, leaving only the cyclotomic trace spectrum
of $`S`$.

An orthonormal basis of $`V_+`$ initially consists of coordinate
vectors fixed positively by $`I`$ and normalized two-coordinate
vectors belonging to its signed transpositions. A fixed root
has either the support of one such transposition or two
positively fixed coordinates. In the latter case, pair those
coordinates whenever they support a marked root, and replace
them by both normalized vectors
$`(e_a+e_b)/\sqrt2`$ and $`(e_a-e_b)/\sqrt2`$.
These pairs are disjoint: overlap in exactly one coordinate
would give an odd pairing between two columns.
Type $`D`$ may mark both orthogonal roots on the same pair;
both normalized vectors have been retained.

Group all normalized two-coordinate vectors first and all
remaining singleton coordinates second. Each mark is now
$`\pm\sqrt2`$ times one basis vector in the first group.
Thus $`TT^*/2`$ adds integer diagonal multiplicities there.
Since $`J`$ is a signed permutation, the trace operator
$`H=S+TT^*/2`$ on $`V_+`$ has the form

```math
H_+=
\begin{pmatrix}
A&\sqrt2 B
\\\sqrt2 B^{\mathsf T}&2D
\end{pmatrix},
\qquad
A=A^{\mathsf T},\ D=D^{\mathsf T},\quad A,B,D\text{ integral}.
```

Indeed, twice the inner product of two normalized pair vectors
against $`J`$ is integral; the pair-to-singleton entries are
$`\sqrt2`$ times integers; and the singleton-to-singleton
entries are twice integers.

Now take the ordinary integer symmetric matrix

```math
\widehat H=
\begin{pmatrix}
A&B&B
\\B^{\mathsf T}&D&D
\\B^{\mathsf T}&D&D
\end{pmatrix}.
```

On the subspace where the last two coordinate blocks agree,
its matrix in the normalized basis is exactly $`H_+`$.
On their difference subspace it is zero. These extra zero
trace eigenvalues give only factors $`z^2+1`$ in the associated
reciprocal polynomial.
Combining this with the inactive $`V_-`$ and ambient constant
directions, the previously proved symmetric-channel determinant
identity gives

```math
M\!\left(z^{\dim\widehat H}
\chi_{\widehat H}(z+z^{-1})\right)=M(\chi_C).
```

The established
[integer symmetric matrix theorem of McKee–Smyth](https://arxiv.org/abs/0907.0371)
therefore gives $`M(\chi_C)=1`$ or $`M(\chi_C)\ge\tau_{\mathrm L}`$
on these blocks, with no rank or channel-count loss.

**Exceptional components have bounded active rank near one.**
It remains to handle component cycles of types $`D_4,E_6,E_7,E_8`$.
Assume $`1\lt M(\chi_C)\lt\tau_{\mathrm L}`$.
If a component containing a mark $`t`$ has cycle length $`m`$
under $`R`$, then
$`\langle t,R^jt\rangle=0`$ unless $`m`$ divides $`j`$.
The normalized scalar resolvent

```math
F_t(y)=\tfrac12\langle t,(yI-S)^{-1}t\rangle
```

satisfies $`F_t(2)=mF_0(2)\ge m/4`$, where $`F_0`$ is the
corresponding probability-weighted resolvent for $`R^m`$ on
one component. Its spectral support is in $`[-2,2]`$.
The formula includes infinite endpoint values.

If $`m\ge5`$, the scalar update $`S+tt^*/2`$ therefore has
an eigenvalue above two. Writing that eigenvalue as
$`2\cosh\ell`$, its circular resolvent and the Poisson lower
bound give

```math
2\sinh\ell\ge\tanh(m\ell/2)\ge\tanh(5\ell/2).
```

The [previous exact inequality](cyclotomic-root-sections.md#sharp-bound-for-the-norm-two-cusp)
excludes this for $`1\lt e^\ell\le5/4`$.
But $`S+tt^*/2\le H`$, so this expanding root is at most
$`M(\chi_C)\lt\tau_{\mathrm L}\lt5/4`$, a contradiction.
Every active component cycle consequently has length at most four.

The reversal $`I`$ fixes the component of each marked root and
reverses its $`R`$-cycle. Each component cycle and its attached
ports therefore form an invariant orthogonal block.
The original positive lattice need not split into root lattices
integrally: the invariant lattice $`\Lambda`$ itself supplies an
integral root lattice for each block, with the same rational
spectrum. The inactive positive complement is cyclotomic.

An exceptional block has positive rank at most $`4\cdot8=32`$.
The earlier inequality $`TT^*\lt9I`$ implies that a root line
has multiplicity at most four: a line marked $`a`$ times gives
eigenvalue $`2a`$ of $`TT^*`$.
There are at most thirty-two orthogonal root lines.
Thus an exceptional block has at most $`128`$ nonzero ports,
and its integral characteristic polynomial has degree at most
$`32+2\cdot128=288`$. It has at most $`289`$ nonzero coefficients.
If the full measure exceeds one, some block has measure exceeding
one. The signed-permutation blocks have already been treated,
and every expanding exceptional block has measure at least
$`1+\delta(289)`$ by the cited bounded-term theorem.
Hence the explicit choice

```math
\varepsilon_*=
\min\{\tau_{\mathrm L}-1,\delta(289)\}>0
```

proves the theorem. No exceptional-case enumeration is needed.
This deduction does not require the Green–Sanders theorem or
the general fixed-index estimate.
The condition that the nonzero columns have norm two and the
compressed-moment symmetry remain; they have not been derived
for arbitrary integer polynomials.

**Uniform divisible norms.** More generally, let $`q\ge1`$ be
an integer. Suppose every nonzero column has squared norm $`2q`$,
all matrix orbit correlations are divisible by $`q`$, and the
same coupling and compressed-moment symmetry conditions hold.
Then there is an absolute spectral-radius gap independent of $`q`$,
rank and channel count. On the signed-permutation blocks the lower
bound is again $`\tau_{\mathrm L}`$.

Indeed, divide the form on the orbit lattice by $`q`$.
Divisibility of all orbit correlations makes the resulting
lattice integral, and its marked vectors $`u_i`$ have norm two,
so it is an ADE root lattice. In this scaled metric the trace
operator is

```math
H=R+R^{-1}+\frac q2\sum_i u_i u_i^*.
```

If $`q`$ is even, the standard A/D coordinate realization makes
this an integer symmetric matrix directly.
If $`q`$ is odd, integrality of the original coupling implies
that every $`\langle u_i,u_j\rangle`$ is even. The columns are
therefore parallel or orthogonal, and the preceding reversal
and twin construction applies, with integer diagonal charges
$`q`$ times each multiplicity.

On an exceptional component cycle, the scalar update equation is
$`qF_t(\lambda)=1`$. A cycle of length at least five still has
$`qF_t(2)>1`$, and the same Poisson argument excludes an expanding
root at most $`5/4`$. Hence the exceptional positive rank remains
at most thirty-two in the range below $`\tau_{\mathrm L}`$.
For $`k_0`$ nonzero columns on such a block, the operator
inequality $`H-S\lt(9/2)I`$ gives

```math
qk_0=\mathop{\rm tr}(H-S)\lt\tfrac92\dim K\le144.
```

Thus its integral cusp characteristic polynomial has degree at
most $`320`$ and at most $`321`$ nonzero coefficients.
Taking $`\min\{\tau_{\mathrm L}-1,\delta(321)\}`$ proves the
absolute Mahler gap. This is a common divisibility condition
on the full orbit matrix; arbitrary columns of different norms
have not been included.

**The spectral-radius upgrade.** First let $`A`$ be an integer
symmetric matrix with spectrum bounded below by minus two and
with an eigenvalue greater than two. Choose an inclusion-minimal
principal submatrix $`B`$ having an eigenvalue greater than two.
Every proper principal submatrix of $`B`$ has its spectrum in
$`[-2,2]`$. If $`B`$ had two eigenvalues greater than two,
Cauchy interlacing would force an eigenvalue greater than two
after deleting any one row and matching column. Hence $`B`$
has exactly one eigenvalue $`\beta>2`$, and all its other
eigenvalues lie in $`[-2,2]`$. Its reciprocal polynomial has
Mahler measure

```math
\frac{\beta+\sqrt{\beta^2-4}}2.
```

The cited McKee–Smyth theorem bounds this number below by
$`\tau_{\mathrm L}`$. Interlacing with $`A`$ then gives

```math
\lambda_{\max}(A)\ge\beta
\ge\tau_{\mathrm L}+\tau_{\mathrm L}^{-1}.
```

Apply this to the integer symmetric dilation on an A/D block.
Its spectrum is bounded below by minus two: the original
$`H=S+TT^*/2`$ has this property, and the added trace
eigenvalues are zero or cyclotomic. The exact spectral transfer
therefore gives $`\rho(C)\ge\tau_{\mathrm L}`$ on every
expanding A/D block, even when that block has several expanding
pairs.

Now assume only $`1\lt\rho(C)\lt\tau_{\mathrm L}`$, without a
bound on $`M(\chi_C)`$. The spectral transfer still gives
$`\lambda_{\max}(H)\lt5/2`$, so $`TT^*\lt9I`$ and all the
preceding column, multiplicity and trace bounds remain valid.
The exceptional-cycle argument uses a scalar expanding root at
most $`\rho(C)`$, so it again restricts the cycle length to four.
Every expanding exceptional block has an integral characteristic
polynomial $`P`$ of degree at most $`320`$ in the common
divisible-norm case. Its roots have modulus at most $`\rho(C)`$,
and consequently

```math
1+\delta(321)\le M(P)\le\rho(C)^{320}.
```

The norm-two case uses degree $`288`$ and $`\delta(289)`$ instead.
Thus valid spectral-radius constants are

```math
\sigma_*=
\min\{\tau_{\mathrm L},(1+\delta(289))^{1/288}\}>1
```

for norm-two channels, and

```math
\sigma_{\mathrm{div}}=
\min\{\tau_{\mathrm L},(1+\delta(321))^{1/320}\}>1
```

for common divisible norms. These bounds do not depend on the
number or multiplicity of expanding eigenvalues.
In particular, a future realization could repeat a target Salem
spectrum an unbounded number of times and still give a lower
bound for that Salem number, provided the realization satisfies
the stated integral root-channel hypotheses and introduces no
larger expanding eigenvalue. Such a realization for arbitrary
Salem inputs has not been constructed here.

**Exact dilation controls.** The replay uses the permutation
$`R=(0\,1\,2)(3\,4)(5\,6)`$, reversal $`I=(1\,2)`$, and
roots $`t_1=e_0-e_3`$, $`t_2=e_4-e_5`$, with a second copy
of $`t_1`$. Their orbit lattice is $`A_6`$.
Coordinate six is an unmarked positive singleton, so the
twin construction is actually used, and the repeated mark
checks an integer diagonal charge.
A second control uses $`R=(0\,2)(1\,4)`$, $`I=I_5`$, and
$`e_0-e_1,e_0+e_1,e_2-e_3`$ in $`D_5`$.
It checks both marked orthogonal roots on one coordinate pair.
Both controls verify the complete characteristic identities,
including the inactive and zero trace eigenvalues.
The replay also checks the even-$`q`$ construction with
$`q=2`$ and two nonorthogonal $`A_2`$ roots, including the
original integral cusp operator before rescaling.

## Ten channels witness every symmetric expansion

Retain the integral unit-frame block form and the symmetry assumptions
of the several-channel theorem, with no restriction on the number
or norms of the columns. Thus

```math
Q=\tfrac12T^*T\in M_k(\mathbb Z),\qquad
A_j:=T^*R^jT=A_j^{\mathsf T}\quad(j\in\mathbb Z),
\qquad H=R+R^{-1}+\tfrac12TT^*.
```

**Bounded-witness theorem.** If $`H`$ has an eigenvalue greater
than two, there is a set $`J`$ of at most ten columns such that

```math
H_J=R+R^{-1}+\tfrac12T_JT_J^*
```

also has an eigenvalue greater than two. The bound is independent
of the positive rank, the order of $`R`$, and all column norms.

The graph-theoretic input is the following established theorem:
a symmetric hollow integer matrix with an eigenvalue below minus
two has a principal submatrix of order at most ten with the same
property. Equivalently, a symmetric integer matrix with diagonal
two which is not positive semidefinite has such a principal
submatrix of order at most ten. This is
[Vijayakumar's theorem, Theorem 4.2](https://doi.org/10.1016/S0195-6698(87)80024-0).
The exact matrix statement, its signed-graph origin, and a
clarification of the reduction involving entries of absolute
value two are given in
[Jiang, Sections 1 and 2.1, version 2](https://arxiv.org/html/2408.16860v2).
The number ten is this external theorem's bound.

**Removing the fixed space.** Put $`S=R+R^{-1}`$. If a column
$`t_i`$ has nonzero orthogonal projection $`v`$ onto the fixed
space of $`R`$, then

```math
\langle v,(S+\tfrac12t_it_i^*)v\rangle
=2\|v\|^2+\tfrac12\|v\|^4>2\|v\|^2.
```

That single column is an expanding witness. Otherwise all columns
are perpendicular to the fixed space. Work on its orthogonal
complement $`K_1`$, where $`I-R`$ is invertible and
$`2I-S`$ is positive definite. The discarded space has trace
eigenvalue two and does not affect expansion.

Define

```math
W=(I-R)^{-1}T,\qquad
M_j=W^*R^jW,\qquad D_j=M_0-M_j,\qquad
B=2I_k-M_0.
```

All these matrices are real. Since

```math
M_j=T^*R^j(2I-S)^{-1}T,
```

every $`M_j`$ is symmetric: on the finite-dimensional space
$`K_1`$, the inverse of $`2I-S`$ is a real polynomial in
$`S`$, and each compressed Laurent polynomial in $`R`$ is
symmetric by the hypotheses. Also $`M_{-j}=M_j^{\mathsf T}=M_j`$.
The identity $`T=(I-R)W`$ gives

```math
A_j=2M_j-M_{j+1}-M_{j-1},\qquad
D_0=0,\qquad D_1=\tfrac12A_0=Q.
```

Consequently

```math
D_{j+1}-2D_j+D_{j-1}=A_j
```

makes every $`D_j`$ an integer matrix. This integrality holds
even though $`W`$ and $`B`$ need not have integral entries.

The nonzero singular values of
$`(2I-S)^{-1/2}T`$ show that

```math
H\le2I
\quad\Longleftrightarrow\quad
2I_k-T^*(2I-S)^{-1}T\ge0
\quad\Longleftrightarrow\quad B\ge0.
```

The same equivalence holds for every column subset, with the
corresponding principal submatrix $`B_J`$.

**The finite orbit Gram matrix.** Let $`R^N=I`$. On the direct
sum of $`K_1`$ with a real coordinate space having bilinear
form $`B`$, set

```math
u_{i,a}=(R^aw_i,e_i)
\quad(1\le i\le k,\ 0\le a\lt N),
```

where $`w_i`$ is column $`i`$ of $`W`$. The second form may
be indefinite or degenerate; no quotient or nondegeneracy
assumption is needed. Their Gram matrix is

```math
G_{(i,a),(j,b)}
=2\delta_{ij}-(D_{b-a})_{ij}.
```

Thus $`G`$ is symmetric, integral, and has diagonal two.
If $`B\ge0`$, then $`G\ge0`$. Conversely, the average of the
$`N`$ vectors with a fixed label $`i`$ is $`(0,e_i)`$,
because $`K_1`$ has no fixed vectors. Every negative direction
of $`B`$ therefore gives a linear combination of the $`u_{i,a}`$
with negative squared norm. Hence

```math
G\ge0\quad\Longleftrightarrow\quad B\ge0.
```

In particular, an expanding $`H`$ makes $`G`$ fail positive
semidefiniteness. Apply the cited matrix theorem to find a
principal submatrix on at most ten orbit vectors which also
fails positivity. Let $`J`$ be their column labels. It has size
at most ten. If $`H_J\le2I`$, then $`B_J\ge0`$, making
the Gram matrix of all orbit vectors with labels in $`J`$
positive semidefinite. That contradicts the selected principal
submatrix. This proves the bounded-witness theorem.

**An absolute spectral-radius gap.** Set

```math
\eta_{\mathrm{sym}}
=\min_{1\le j\le10}\eta_j>0,
```

using the fixed-channel constants proved above. Then every
symmetric integral unit-frame model, with arbitrary channel
count, satisfies

```math
\rho(C)=1
\quad\text{or}\quad
\rho(C)\ge1+\eta_{\mathrm{sym}}.
```

To prove this, choose an inclusion-minimal expanding column
subset $`J`$ inside the witness above, and put $`j=|J|\le10`$.
Deleting any column removes a positive rank-one update and
leaves a trace operator at most $`2I`$. Rank-one interlacing
therefore gives exactly one eigenvalue $`\lambda_J>2`$ of
$`H_J`$, counted with multiplicity. Since $`H_J\ge-2I`$,
the symmetric determinant transfer gives exactly one expanding
pair in the integral unit-frame model $`C_J`$ formed from
$`T_J,Q_{JJ},R`$. Thus

```math
M(\chi_{C_J})=\rho(C_J)
=\frac{\lambda_J+\sqrt{\lambda_J^2-4}}2
\ge1+\eta_j.
```

Finally $`H_J\le H`$, so their largest eigenvalues and the
increasing map $`\lambda\mapsto(\lambda+\sqrt{\lambda^2-4})/2`$
give $`\rho(C)\ge\rho(C_J)`$. No power or root of the
fixed-channel gap is lost. The same constant is a Mahler gap,
because $`M(\chi_C)\ge\rho(C)`$.

This deduction removes all column-norm, common-divisibility and
index restrictions from the symmetric unit-frame class. It
retains integrality, the geometric unit pairing, and symmetry
of the compressed orbit matrices. It does not construct such a
model for an arbitrary Salem number or arbitrary Mahler measure.
The signed-graph theorem is a dependency; no new proof of that
classification or sharp value of the resulting gap is claimed.

**Exact bounded-witness control.** On $`\mathbb Z^{12}`$, let
$`R`$ cyclically permute coordinates zero through seven and
negate coordinates eight through eleven. Take

```math
t_1=e_0-e_1+e_8+e_9,\qquad
t_2=e_7-e_2,\qquad
t_3=2e_{10}+2e_{11}.
```

Their squared norms are four, two and eight; all compressed
moments are symmetric, and $`\langle t_1,Rt_1\rangle=-3`$
is odd. Each individual column is nonexpanding, while the
first two together expand. The exact replay obtains

```math
W^*W=
\begin{pmatrix}
11/8&5/8&0
\\5/8&15/8&0
\\0&0&2
\end{pmatrix},
\qquad
B=
\begin{pmatrix}
5/8&-5/8&0
\\-5/8&1/8&0
\\0&0&0
\end{pmatrix}.
```

Thus the auxiliary form has a genuine radical. The replay
checks the entire integer recurrence, the twenty-four-vector
Gram matrix, orbit averaging, and the positivity equivalence
for every label subset. Deleting redundant orbit vectors
gives a negative principal submatrix of size at most ten
whose labels are precisely the first two columns. Exact
inertia and the full characteristic identity verify that
this subset has exactly one expanding pair.
An additional ten-by-ten $`T_{2,3,7}`$ Cartan matrix has
signature $`(9,1)`$ while every one-vertex deletion is positive
semidefinite. This checks the relevance of the external
ten-vertex threshold; it is not a replay of its classification.

## Scope, source check, and exact controls

The arithmetic section here is the full orbit correlation, rather
than a selected expanding eigenspace. Positivity bounds its Fourier
algebra norm, integrality gives bounded coset complexity, and the
characteristic identity controls every extra factor. This closes the
entire single-unit-cusp class, including norm-four orbits with odd
correlations and the remaining norm-six and norm-eight cases.
The two-channel theorem handles every unit-paired isotropic frame
in negative index two with arithmetic cost eight. The general
spectral-count theorem covers every fixed negative index without
symmetry, with cost $`42k`$.
The bounded-witness theorem then gives one absolute spectral-radius
and Mahler gap for all symmetric unit-frame models, independent
of the index and with no norm or divisibility restrictions.
It combines the finite integral orbit Gram construction with the
established ten-vertex obstruction theorem and the fixed-channel
arithmetic gap. Symmetric unit-frame normalization for arbitrary
Salem inputs remains unproved; the nonsymmetric gap still depends
on the index.
For symmetric channels whose nonzero columns have a common norm $`2q`$
and whose full orbit correlations are divisible by $`q`$, the
root-lattice dilation gives a gap independent of $`q`$ and of the
index, for the spectral radius as well as the Mahler measure.
That deduction uses the established integer symmetric matrix
bound, interlacing, ADE classification and the bounded-degree exceptional argument;
it does not require Green–Sanders.
The earlier [root-section estimates](cyclotomic-root-sections.md)
retain their sharper constants on their stated subclasses.

A bounded prior-result check on November 29, 2026 inspected the
two primary theorems above and searched combinations of their names
with Salem numbers, Mahler measure, integral Lorentz isometries,
and unit cusp pairings. It did not locate this exact cusp statement.
That search does not establish priority. Both deep arithmetic
inputs are attributed existing results; the claim here is the
specified deduction for the cusp class. No full Lehmer solution
or Lean verification is claimed.
The November 29, 2026 bounded-witness source check read Jiang's
version 2 matrix statement and clarification, and the signed-graph
statement used in
[Jiang–Polyanskii, Section 3.2, version 3](https://arxiv.org/html/2111.10366v3#S3.SS2).
The numerical ten bound was checked through these primary research
papers; the original 1987 publisher copy was not accessible.
A bounded search of unit-cusp, matrix-valued interlacing and finite-rank
cyclotomic-perturbation results, including the cited McKee–Smyth
constructions, did not identify the same bounded-column deduction.
This search is not evidence of priority.

The standard-library
[exact replay](verify_unit_cusp_gap.py) checks the full
characteristic identity after coset denominator clearing, integral
Lorentz preservation, monicity and coefficient counts. Its first
control uses the ordinary positive lattice $`\mathbb Z^{11}`$,
cyclic shift $`R`$, and

```math
t=e_0-e_1+e_3-e_5=(I-R)(e_0+e_3+e_4).
```

Here $`t^2=4`$, $`\langle t,Rt\rangle=-1`$, and the mean-zero
part of $`e_0+e_3+e_4`$ has squared norm $`24/11>2`$.
Thus the critical resolvent value exceeds two, and the associated
cusp is genuinely hyperbolic. This example is outside the
divisible-correlation rescaling criterion. The replay verifies
the expanding trace eigenvalue by exact inertia, without
floating-point root estimates.

A second control has $`R=\mathrm{diag}(1,1,1,-1)`$ and
$`t=(1,1,1,1)`$. Its correlations have two equivalent signed
coset decompositions with periods one and two. They exercise
repeated denominators, the zero-residue convention, and
cancellation of a common factor. These finite controls verify
the transfer algebra; the dimension-independent gap relies on
the stated proofs and cited arithmetic theorems.

The replay also reconstructs the inverse integral Gram lattice
from the nonmonic-numerator example in McKee–Smyth's Section 3.1:

```math
P(z)=(z^7-1)(z^3+1),
```

```math
Q(z)=2z^{10}+z^8+2z^7+z^6+2z^5+z^4+2z^3+z^2+2.
```

It checks the complete period-forty-two correlation sequence, its
rank-ten positive Gram form, the integral shift, and the exact
characteristic factorization

```math
(z^2-1)P(z)-zQ(z)
=(z^4+1)(z^8-2z^7-z^6-3z^4-z^2-2z+1).
```

**Independent review, November 29, 2026.** The coordinating agent
audited the complete written proof, including the two source
statements, grouped denominator bound and exact Mahler identity.
A second agent independently reviewed the proof and primary
sources and ran both exact controls successfully. Neither review
found a mathematical gap. These are session audits, not external
refereeing or Lean verification.
Both agents subsequently audited the saved CC characterization and
inverse Gram construction and independently ran the updated three-control
replay successfully, again without finding a mathematical gap.
Both agents also audited the fixed-rank symmetric-channel extension
against the saved proof and independently ran all five controls,
including the two-pair product bound; both audits passed.
A bounded search using Mahler-gap, finite-rank cyclotomic perturbation,
matrix-valued interlacing and Green–Sanders correlation terminology
located no exact matching statement; no priority claim follows.
Both agents subsequently audited the saved nonsymmetric index-two
extension, including the generalized eigenspace and causal fixed-vector
arguments, and independently ran all six verification groups successfully.
The isospectral nonsymmetric control, zero-coupling exception, and
README scope also passed those November 29, 2026 audits.
Both agents subsequently audited the saved arbitrary fixed-index
extension, including the primary-space inertia proof, Cayley count,
trace estimate and arithmetic constants, and independently ran all
seven verification groups successfully. The November 29, 2026 review
also checked the Philipp attribution and the remaining normalization
and index-dependence limitations; no mathematical gap was found.
Both agents subsequently audited the saved index-independent norm-two
theorem and uniform divisible-norm corollary, including the ADE
decomposition, exact integer symmetric dilation, exceptional-component
degree bounds and primary matrix theorem. Both independently ran all
nine verification groups successfully on November 29, 2026; the proof,
checker and README scope passed without a mathematical correction.
Both agents independently audited the saved spectral-radius upgrade
on November 29, 2026, including minimal-principal-submatrix interlacing,
the exceptional-block bounds under spectral-radius smallness alone,
and the multiplicity-independent normalization scope. Both reviews
passed; this proof-only extension changed no verifier code or identities.
On November 29, 2026, the coordinating agent and an independent
reviewer audited the saved ten-channel theorem, its primary-source
scope, the degenerate orbit Gram construction and the direct
spectral-radius corollary. The coordinating agent replayed all ten
verification groups successfully; the independent reviewer read and
ran the new mixed-norm witness control separately, also successfully.
The saved proof, control and README scope passed without a
mathematical correction.
