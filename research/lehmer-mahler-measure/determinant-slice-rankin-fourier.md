# The determinant-one probability pairing as a quadratic-twist sum

**Reviewed research, 2026-12-01.** This continues the
[actual product](compatible-theta-rankin-realization.md)
$`Z=\Xi_{\psi_c}E(1,\phi_B)`$. It compares probability quotients
exactly. It does not replace a finite Rankin factor by its
standard $`L`$-function or assert positivity of each pairing.

## 1. The determinant quotient and its identity fiber

Put $`G=\mathop{\mathrm{GL}}_2`$, $`S=\mathop{\mathrm{SL}}_2`$,
and let $`Z_G`$ be the center. Give
$`X=Z_G(\mathbb A_F)G(F)\backslash G(\mathbb A_F)`$
Haar probability and $`[S]=S(F)\backslash S(\mathbb A_F)`$
Tamagawa probability. Define

```math
C=\mathbb A_F^\times/(F^\times\mathbb A_F^{\times2}).
\tag{DP1}
```

This is a compact abelian group of exponent two, with Haar
probability. Indeed squares kill the idele-class norm, and the
norm-one idele-class group is compact. Determinant surjects
from $`X`$ onto $`C`$. Its identity-fiber stabilizer is exactly

```math
Z_G(\mathbb A_F)G(F)\cap S(\mathbb A_F)
 =\mu_2(\mathbb A_F)S(F).
\tag{DP2}
```

If $`z\gamma`$ has determinant one, then
$`\det\gamma=z^{-2}\in F^\times`$ is a square at every completion.
The local-global principle for squares makes it $`a^2`$ for some
$`a\in F^\times`$. Thus $`\gamma/a\in S(F)`$ and
$`za\in\mu_2(\mathbb A_F)`$. The converse is immediate.
Equivalently, the quadratic class-field character shows that
an everywhere split quadratic extension is trivial.

The identity fiber is therefore $`[S]`$ modulo its compact central
$`\mu_2(\mathbb A_F)`$ action. Its probability is the pushforward
of the stated probability on $`[S]`$, with no factor two.
The pushforward of $`X`$ probability to $`C`$ is Haar probability
because right translation induces every translation of $`C`$.
Conditional probability on the identity fiber is the one above
by invariance and uniqueness; translating by a representative
gives the same convention on every fiber.
This does not identify the unnormalized Tamagawa numbers of the
two groups.

## 2. A finite component group for the literal forms

Let $`f,Z`$ be smooth cusp forms with the same unitary central
character $`\delta`$ and common finite compact open right fixer
$`K`$. Their product descends to $`X`$. Define

```math
F_{f,Z}(c)=\int_{[S]}Z(sg_c)\overline{f(sg_c)}\,dm_S(s).
\tag{DP3}
```

It is independent of the representative $`g_c`$.
Representatives in the same fiber differ by rational left
translation, an adelic scalar and left $`S`$ translation.
Rational conjugation preserves $`S`$ probability, central
characters cancel, and translation preserves the quotient measure.

Right invariance gives $`F(c\det k)=F(c)`$. Hence it factors through

```math
C_K=C/\mathop{\mathrm{image}}(\det K).
\tag{DP4}
```

This is a finite abelian two-group. The determinant image contains
principal unit groups of a finite ideal, so its image is open
in the compact group $`C`$ and has finite index.
Its characters are precisely the quadratic Hecke characters
trivial on $`\det K`$, possibly with archimedean signs.
No bound on its order is needed for Fourier inversion:

```math
\int_{[S]}Z(s)\overline{f(s)}\,dm_S(s)
 =\sum_{\chi\in\widehat C_K}
       \langle Z,f\otimes\chi\rangle_{X,\mathrm{prob}}.
\tag{DP5}
```

Here $`(f\otimes\chi)(g)=\chi(\det g)f(g)`$ and inner products
are linear in the first slot. The characters are real.
There is no group-order divisor in this **sum**: each Fourier
coefficient already includes $`|C_K|^{-1}`$, and summing all
coefficients evaluates the function at the identity.
In particular,

```math
\|Z|_{S(\mathbb A_F)}\|_{S,\mathrm{prob}}^2
 =\sum_{\chi\in\widehat C_K}
       \langle Z,Z\otimes\chi\rangle_{X,\mathrm{prob}}.
\tag{DP6}
```

Neither identity says that each summand is nonnegative.
They retain the determinant-one slice.

## 3. Controlled twists of the actual compatible source

For the actual GS product, take its full conjugate
$`\mathop{\mathrm{GL}}_2(O_v)`$ fixer at good places and the
explicit deep principal fixer from
[SC3–5](compatible-rankin-conductor.md#2-prescribed-center-turns-a-deep-sl2-fixer-into-a-gl2-fixer)
elsewhere. Let $`\Pi`$ be a nonzero spectral constituent of the
product, and take $`f`$ in its $`K`$-fixed space.
That space is nonzero. The projection of the product also
supplies the exact SC3 principal-$`\mathrm{SL}_2`$ invariant
vector; this does not say every $`K`$-fixed vector is fixed
by that possibly larger subgroup.

For every $`\chi\in\widehat C_K`$, $`f\otimes\chi`$ is still
$`K`$-fixed. Its $`\mathrm{SL}_2`$ restriction and literal
unit-index coefficient are unchanged. Its center is still
$`\delta`$, since $`\chi(z^2)=1`$, and its holomorphic weight
is still three. At good places it has the same maximal-compact
fixer, hence is unramified; at bad places the representation
contains the same exact SC3 invariant vector.
Thus every $`\Pi\otimes\chi`$ obeys the same SC hypotheses
and conductor budget, even if it does not occur in the product.

No uncontrolled character conductor is inserted:
$`\chi`$ is trivial on $`O_v^\times`$ at good places and on
$`1+\pi^nO_v`$ wherever $`K`$ contains the corresponding
principal group. Equivalently the invariant-vector argument
bounds the representation directly.
The $`\delta`$ self-twist of $`\rho`$ and SC11 give, for fixed
$`\epsilon>0`$,

```math
L_F\bigl(1,(\Pi\otimes\chi)^\vee\times\rho\bigr)
 \ge D_F^{-\epsilon}\exp(-o_\epsilon(d))>0.
\tag{DP7}
```

The estimate is uniform in this finite family because all
conductor and gamma budgets are the same.

## 4. The exact remaining positivity question

The [coupled UF calculation](common-different-rankin-factor.md)
applies to every DP5 term at the good common-different places.
Its unit-index scalar is unchanged by the quadratic twist.
Its Satake data and Euler factor belong to the twisted representation.
The omitted finite places retain their full character-dependent
sections and Whittaker contractions. Archimedean factors and
the probability-to-physical conversion also remain.

Positive values in DP7 do not establish positive DP5 summands.
An actual compatible-phase or positive-operator identity is needed.
No overlap lower bound is asserted. The
[common-line refinement](coupled-quadratic-source-normalization.md#4-the-determinant-fourier-identity-allows-common-line-covariance)
retains this Fourier identity with larger line stabilizers;
the [direct probability budget](direct-probability-norm-budget.md)
states a sufficient, still unproved norm target.

## Written-proof review

The author derived and read the complete DP1–7 draft at SHA-256
`501451dc319afb57a72b7594ab7a9ca6100f6c609227af8441ef0d9c328c23a9`.
The coordinating researcher independently supplied the same
fiber and Fourier identities before the draft.
The coordinating and five-flow researchers then independently
read and passed the entire mathematical/dependency proof.
The five-flow reviewer reopened GS/SC/UF and the probability
conventions, including the precise inherited SC fixer.
No new external analytic theorem or positive contraction is claimed.

The author and five-flow reviewer read and passed the complete saved
proof, including the dependency-link and display-format deltas. The
coordinating reviewer had read the complete underlying proof and source
interfaces, and then checked the final display, link, review-receipt and
navigation corrections; this is not a third complete saved-format read.
All local targets and scoped Markdown and repair-idempotence checks
passed. No formal verification is claimed.
