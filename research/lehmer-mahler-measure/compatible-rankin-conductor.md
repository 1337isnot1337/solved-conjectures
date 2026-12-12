# A conductor and archimedean budget for the compatible Rankin source

**Reviewed research, 2026-12-01.** This applies the
[varying-field edge-value bound](uniform-tempered-edge-lower-bound.md)
under precise source hypotheses. The
[actual determinant realization](compatible-theta-rankin-realization.md)
now supplies them. No lower bound for a ramified Rankin contraction
or the actual product norm is asserted.

## 1. The explicit source hypothesis

Retain the Salem fields $`F,E`$, quaternion $`B`$, literal rank-six
seed and direct [DC character](cm-induced-torus-parameter.md)
$`\psi=\psi_c`$. Write $`d=[F:\mathbb Q]`$,
$`\Delta=D_F`$, $`R_E=N_F\mathfrak d_{E/F}`$,
$`R_B=\prod_{B_v\ {\rm division}}q_v`$,
$`R_\psi=N_E\mathfrak f_\psi`$ and $`R_P=|P(1)P(-1)|`$.
The saved bounds give

```math
R_E\le R_P,\quad R_B\le3^d,\quad R_\psi\le16^dR_P,\quad
N_F\mathfrak f_\rho\le16^dR_P^2,\quad
\rho=\mathop{\mathrm{AI}}_{E/F}\psi.
\tag{SC1}
```

Let $`\Pi`$ be unitary cuspidal on $`\mathrm{GL}_2(\mathbb A_F)`$,
of parallel holomorphic weight three and center
$`\delta=\chi_{-1,F}`$. Require the following exact facts for
the compatible literal binary-times-genus source:

1. At each finite place it contains a nonzero vector fixed by
   $`K_{\mathrm{SL}_2}(\pi^{2A+2e+1})`$ from SC3, where $`A`$
   is the largest trace-polar exponent of the lattice below.
   An unspecified deeper fixer is insufficient.
2. Outside $`S`$ it has a conjugate-$`\mathrm{GL}_2(O_v)`$ fixed
   vector. Here $`S`$ contains only primes dividing two, the
   absolute different, the relative discriminant, the finite
   quaternion discriminant or lying below $`\mathfrak f_\psi`$.

The second hypothesis is separate: a ramified quadratic determinant
twist preserves both $`\mathrm{SL}_2(O_v)`$ invariants and the center.
The actual unit-similitude construction in GS proves the required
full compact invariance; it is not inferred from the first hypothesis.

Put $`e=v(2)`$, $`t=v(\mathfrak D_F)`$, $`b=v(\mathfrak d_{E/F})`$,
and $`j=1`$ at division places of $`B`$, zero elsewhere.
An additive-constancy lattice is
$`L=\mathfrak m_E\perp2O_B`$, with the intrinsic CT modulus.
Its largest trace-polar exponent satisfies

```math
A\le t+4e+2b+j.
\tag{SC2}
```

At unramified binary places the modulus is $`4O_E`$ above two
and $`O_E`$ elsewhere; scaling adds $`4e`$.
At ramified binary places it is $`4\mathfrak P_E`$ above two
and $`\mathfrak P_E`$ elsewhere. Multiplication by a uniformizer
of $`E`$ scales its norm by an element of valuation one, so
the largest exponent is at most $`4e+1+b\le4e+2b`$.
The maximal quaternion order has exponents zero when split,
and largest exponent one at its odd division places.
Scaling by two adds $`2e`$. The trace character adds $`t`$.
The quaternion algebra is split at two. The literal vector is
supported in $`L^\vee`$ and constant on $`L`$.

The [PC1–2 Gauss decomposition](relative-projective-conductor.md)
fixes the entire finite module by

```math
K_{\mathrm{SL}_2}(\pi^m),\qquad m=2A+2e+1.
\tag{SC3}
```

Upper unipotent parameters kill quadratic values on $`L^\vee`$;
Fourier conjugation gives the lower ones. A diagonal unit
congruent to one modulo $`\pi^m`$ is a square and fixes every coset.
This is sufficient, with no minimality claim.

## 2. Prescribed center turns a deep SL2 fixer into a GL2 fixer

Suppose a representation over a characteristic-zero local field
has center $`\omega`$ of conductor $`c_\omega`$ and a
$`K_{\mathrm{SL}_2}(\pi^m)`$ fixed vector. That same vector is
$`K_{\mathrm{GL}_2}(\pi^n)`$ fixed if

```math
n>2e,\qquad n-e\ge m,\qquad n-e\ge c_\omega.
\tag{SC4}
```

For such a matrix $`g`$, Hensel at one gives
$`u^2=\det g`$ with $`v(u-1)\ge n-e`$.
Then $`u^{-1}g`$ lies in the stated determinant-one fixer, and
$`\omega(u)=1`$.

For $`\omega=\chi_{-1,k}`$, its conductor is at most $`2e+1`$
because all units in $`1+\pi^{2e+1}O`$ are squares.
It suffices to take

```math
n=m+2e+1\le2t+12e+4b+2j+2.
\tag{SC5}
```

[Miyauchi–Yamauchi, arXiv:2107.08130v2](https://arxiv.org/pdf/2107.08130v2),
Theorems 1.1–1.2 and their complete Sections 2–3 proofs imply
$`a(\Pi_v)\le2n`$. For a generic rank-two representation, the
essentially square-integrable inducing factors have conductor at
most $`n`$ times their dimensions, and conductors add.
Conjugating a compact does not change this conclusion.

Outside $`S`$, the second hypothesis gives conductor zero.
The radical of $`S`$ has norm at most
$`\Delta\,2^dR_ER_BR_\psi`$. Summing SC5 gives

```math
\log N_F\mathfrak f_\Pi
\le8\log\Delta+28d\log2+12\log R_E+8\log R_B+4\log R_\psi.
```

In particular,

```math
N_F\mathfrak f_\Pi\le\Delta^8\,2^{44d}3^{8d}R_P^{16}.
\tag{SC6}
```

No uncontrolled center or good-place quadratic ramification is hidden.

## 3. The Rankin parameter and its standard conductor

Set $`\kappa=\mathop{\mathrm{BC}}_{E/F}(\Pi^\vee)\otimes\psi`$.
Local induction/restriction, including all ramified
Weil–Deligne parameters, gives

```math
L_E(s,\kappa)=L_F(s,\Pi^\vee\times\rho).
\tag{SC7}
```

The PC tensor-conductor inequality
$`a(V\otimes W)\le(\dim W)a(V)+(\dim V)a(W)`$ gives

```math
q_\kappa
\le\Delta^4(N_F\mathfrak f_\Pi)^2(N_F\mathfrak f_\rho)^2
\le\Delta^{20}2^{96d}3^{16d}R_P^{36}.
\tag{SC8}
```

The absolute arithmetic conductor agrees under restriction of scalars:
$`D_E^2N_E\mathfrak f_\kappa
=D_F^4N_F\mathfrak f_{\Pi^\vee\otimes\rho}`$.

Base change is cuspidal. Otherwise quadratic base change would have
two character constituents. At the primary split real place it
would then be a sum of real characters, hence principal series;
strong local base change instead retains $`D_3`$.
This uses [Arthur–Clozel](https://www.math.toronto.edu/arthur/pdf/30.pdf),
Chapter 3 Theorem 4.2(a)–(b) and Theorem 5.1.
Twisting by $`\psi`$ preserves cuspidality.

The saved Blasius input gives finite temperedness of the actual
paritious holomorphic source with finite-order center.
Base change and unitary twists preserve it.
At the two real places of $`E`$, $`\kappa`$ has $`D_3`$ type,
unchanged by sign twists. At every complex place its angular
characters are $`(z/|z|)^2`$ and $`(z/|z|)^{-2}`$.
The direct $`\psi`$ is trivial at complex places.
Consequently all real gamma shifts for $`\kappa`$, its dual,
adjoint and the twisted symmetric cube and fourth in UL lie
between zero and five. Tensor weights have absolute angular
exponents at most eight, hence $`\Gamma_{\mathbb C}(s+4)`$
and real shifts at most five; real characters have shifts zero
or one. No continuous archimedean twist occurs.

## 4. All auxiliary conductors are retained

For a two-dimensional parameter and $`r\le4`$,
$`\mathop{\mathrm{Sym}}^rV`$ is a direct summand of $`V^{\otimes r}`$.
The PC inequality gives

```math
a(\mathop{\mathrm{Sym}}^rV)\le r2^{r-1}a(V).
```

The determinant is a summand of $`V\otimes V`$ and has conductor
at most $`4a(V)`$. Its fixed powers introduce only an absolute
constant multiplier. Monodromy and dyadic places are included.
Thus every standard function in the fixed UL list has arithmetic
conductor at most $`q_\kappa^C`$, including its discriminant power.

In the dihedral case write $`\kappa=\mathop{\mathrm{AI}}_{H/E}\theta`$.
The inducing quadratic character occurs in the adjoint, so
$`D_H\le q_\kappa^C`$. The induction formula gives exactly

```math
q_\theta=D_HN_H\mathfrak f_\theta
 =D_E^2N_E\mathfrak f_\kappa=q_\kappa.
```

The conductor of $`\theta^2`$ divides that of $`\theta`$.
At a real place of $`E`$, the $`D_3`$ type forces $`H`$ complex
and an inducing angular exponent of absolute value two.
Thus $`\theta^2\ne1`$, and the dihedral UL alternative applies.
Its gamma shifts are bounded and nonnegative.

Finally $`\log R_P=o(d)`$ in the stated Salem family.
Minkowski gives $`\log\Delta\ge2d-O(\log d)`$, so every auxiliary
arithmetic conductor, including the exponential degree factor, obeys

```math
Q\le\Delta^C\exp(o(d)).
\tag{SC9}
```

The [LF Euler bound](relative-lvalue-damping.md#3-an-euler-product-with-subexponential-growth)
gives the sparse-prime hypothesis over $`E`$ and the quadratic $`H`$.
UL with arbitrarily small exponent yields, for fixed $`\epsilon>0`$,

```math
|L_F(1,\Pi^\vee\times\rho)|
\ge\Delta^{-\epsilon}\exp(-o_\epsilon(d)).
\tag{SC10}
```

## 5. The Rankin value has a positive sign

DC5 contains $`\delta`$ in the adjoint, so $`\rho\otimes\delta\simeq\rho`$:
a nonzero $`\delta`$-valued endomorphism gives an intertwiner between
irreducibles. This also follows from the real D4 matrices.
For the given center, $`\Pi^\vee\simeq\Pi\otimes\delta`$.
Thus $`\Pi^\vee\otimes\rho`$ is self-dual everywhere.

Its bounded Weil parameters are unitary, their tensor product is
unitary, and the Weil–Deligne $`\mathrm{SL}_2`$ factors remain
algebraic. The Euler polynomial is conjugated by taking the dual;
self-duality makes it real. Its reciprocal roots have absolute
value at most one, also with monodromy.
Every real root contributes a positive $`1-\alpha q^{-s}`$
for real $`s>1`$, and each conjugate pair a positive squared modulus.
Absolute convergence therefore gives a positive global value there.
SC7 makes the function entire; SC10 and continuity at one give

```math
L_F(1,\Pi^\vee\times\rho)
\ge\Delta^{-\epsilon}\exp(-o_\epsilon(d))>0.
\tag{SC11}
```

This fixes the spectral value's sign, not the signs of ramified
test-vector contractions. The determinant-one norm and finite
paired factors remain separate. In particular $`D_F^{-\epsilon}`$
cannot be silently replaced by an exponential-in-degree lower
bound when the root discriminant is unbounded.

## Written-proof review

The coordinating author derived and read SC1–11. The tensor and
five-flow reviewers independently read and passed SC1–10 with its
exact hypotheses, then the complete SC11 sign delta at SHA-256
`403f04541d71d664f78b9258454e842a76e133056b12b9f733c5f12a88db826f`.
The current PC, DC and TS dependencies were reopened.
Actual primary reads included Miyauchi–Yamauchi v2 Theorems 1.1–1.2
and their complete Sections 2–3 proofs, and Arthur–Clozel
Chapter 3 Theorem 4.2 statement and full Theorem 5.1 proof,
printed pp. 202 and 212–213. Their entire base-change construction
is an external input, not a new audit.
The separately passed GS construction supplies both hypotheses
for its actual constituents.

The author and five-flow reviewer read and passed the complete saved
proof, including the dependency-link and display-format deltas. The
coordinating reviewer had read the complete underlying proof and source
interfaces, and then checked the final display, link, review-receipt and
navigation corrections; this is not a third complete saved-format read.
All local targets and scoped Markdown and repair-idempotence checks
passed. No formal verification is claimed.
