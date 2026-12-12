# Projected cusp coefficients and the Petersson diagonal

**Research continuation, 1 December 2026.** The coefficient test in
[the adapted cusp ray](finite-cusp-frequencies-with-varying-field.md)
retains a projected Petersson norm. This note computes the full-space
identity contribution with the actual measure and character. A
near-diagonal trace formula would leave a discriminant cost; it would
not prove the required smaller projected norm. No near-diagonal
estimate or multiplication lower bound is asserted here.

## 1. The actual scalar level and its unit character

Write $`D=D_F`$, $`h=|C_E|`$, and $`L=\log\beta`$. Use the
even-degree, finite-split quaternion source and the specified compact
unit/sign fiber of [CS](aligned-genus-displacement-and-binary-cusp-support.md).
After the different translation its binary line has the standard
$`K_0(\mathfrak n)`$ fixer of
[SU1--2](binary-multiplier-and-centered-covariance.md). At a finite
place put $`e=v(2)`$ and $`\delta=v(\mathfrak d_{E/F})`$; its exponent is

```math
n_v=\begin{cases}
0,&e=\delta=0,
\\ 4e,&e>0,\ \delta=0,
\\ 4e+\delta+1,&\delta>0.
\end{cases}
```

The line character on the upper-left entry is
$`\delta_0=\chi_{-1,F}`$. The relative split-quaternion section is
$`K_0(\varpi^{2e})`$-fixed, by
[KS](split-quaternion-rankin-section.md), so the same binary level
works for the product. Finite diagonal units normalize this level
and preserve its character. Put

```math
K=K_0(\mathfrak n),\qquad \kappa=\mathop{\rm vol}(K),\qquad
V_F=D^{3/2}\zeta_F(2)/\pi^d.
```

The volume is [PN2](direct-probability-norm-budget.md). For the full
weight-three cusp space $`\mathcal Y_K`$ with this line character and
the specified mixed lowest/highest types, its probability norm is

```math
\|f\|^2=\frac{\kappa}{2V_F}
 \int_{\Gamma\backslash\mathbb H_u^d}|f(z)|^2
                \prod_j y_j^3\frac{dx_j\,dy_j}{y_j^2},
\qquad \Gamma=\mathrm{SL}_2(F)\cap K.
\tag{PD1}
```

Here $`z_j=x_j+i u_jy_j`$, $`y_j>0`$, and the weight is three in
each signed holomorphic coordinate. The factor two is the rational
central stabilizer, as in PN; it is not $`2^d`$.

For every $`\epsilon\in O_F^\times`$, the rational diagonal
$`m(\epsilon)`$ belongs to $`\Gamma`$. The global quadratic
character gives

```math
\delta_{0,f}(\epsilon)=\prod_j\mathop{\rm sgn}\sigma_j(\epsilon)
                         =N\epsilon.
```

The weight-three diagonal factor is $`(N\epsilon)^3`$, including
the same parity at a highest-weight place. These factors cancel
in the classical transformation law. Thus

```math
f(\epsilon^2z)=f(z),\qquad a_{\epsilon^2\xi}(f)=a_\xi(f).
\tag{PD2}
```

This also holds after the specified finite unit and different
translations, since those diagonals commute with $`m(\epsilon)`$.
These coefficient functionals are identical, not independent tests.
A different line character could leave a unit phase.

## 2. The full-space identity contribution

At the principal finite cusp the translation ideal is $`O_F`$,
of covolume $`\sqrt D`$, and the index ideal is
$`\mathcal J=\mathfrak D_F^{-1}`$. Let $`\xi\in\mathcal J`$ lie
in the actual sign cone. Normalize the holomorphic Poincare series
$`P_\xi`$ with seed $`e_F(\xi z)`$, summing over translations and
the rational center, with the inverse line character in its summands.
Its identity seed has coefficient one. The seed is not quotiented by
the whole unit stabilizer. Its zero lower-left terms are exactly

```math
\sum_{\epsilon\in O_F^\times/\{1,-1\}}e_F(\epsilon^2\xi z).
\tag{PD3}
```

Each coefficient on this orbit occurs once. There is no regulator
multiplier in its individual diagonal coefficient.

Parallel weight three is above the absolute-convergence threshold.
Here is a direct convergence check. On a compact set of signed
half-planes, each absolute summand with primitive bottom row
$`(c,d)`$ is bounded by
$`C\prod_j(1+|c_jz_j+d_j|)^{-3}`$: the exponential seed controls
the negative powers when a denominator tends to zero. This product
is integrable on $`\mathbb R^{2d}`$. Bounded fundamental cells for
the fixed bottom-row lattice compare its sum with that integral,
giving normal convergence. At any cusp the zero-frequency integrals
of the nonzero lower-row terms vanish by closing their horizontal
contours in the signed holomorphic half-planes; the zero lower-row
terms have positive frequencies. Thus $`P_\xi`$ is cuspidal.
This is fixed-field convergence, not a uniform coefficient estimate.

Unfolding against $`f\in\mathcal Y_K`$, horizontal Parseval and
$`\int_0^\infty y e^{-4\pi |\xi_j|y}\,dy=(4\pi|\xi_j|)^{-2}`$
give

```math
\langle f,P_\xi\rangle=c_\xi a_\xi(f),\qquad
c_\xi=\frac{\kappa\sqrt D}{2V_F}
                     (4\pi)^{-2d}|N\xi|^{-2}.
\tag{PD4}
```

Inner products are linear in the first slot. The coefficient Riesz
vector is $`q_\xi=P_\xi/c_\xi`$, and its full squared norm is
$`a_\xi(P_\xi)/c_\xi`$. The identity contribution alone is

```math
\Delta_\xi=c_\xi^{-1}
 =\frac{2V_F}{\kappa\sqrt D}(4\pi)^{2d}|N\xi|^2.
\tag{PD5}
```

It is not an upper or lower bound for the full coefficient norm:
the nonidentity terms have not been estimated. For
$`m=N((\xi)\mathfrak D_F)`$, this becomes

```math
\Delta_\xi=\frac{2m^2}{\kappa D}(16\pi)^d\zeta_F(2).
\tag{PD6}
```

As a source cross-check, Zhang--Zhang,
[arXiv:2312.04169v1, Section 2, PDF pp. 3--5](https://arxiv.org/pdf/2312.04169v1),
uses the translation-covolume factor and an explicit unit-orbit
diagonal. Its stated setting has even weight and trivial character;
its later estimates retain field-dependent constants. Those estimates
are not imported. PD4 follows from the displayed unfolding with the
present probability measure and line character.

## 3. Projection, the norm-one case, and a conditional comparison

Choose the nonzero binary row $`\xi_0`$ minimizing
$`n_0=N((\xi_0)\mathfrak D_F)`$ as in the adapted-ray argument.
Let $`\mathcal F`$ be the other ambient frequencies with
$`\mathrm{Tr}(\xi/\xi_0)\le d`$, and put

```math
\mathcal Y_0=\{f\in\mathcal Y_K:a_\xi(f)=0\ (\xi\in\mathcal F)\}.
```

This is a finite set of conditions, and the actual products satisfy
them. Let $`v_0`$ be the coefficient Riesz vector on this kernel.
Form the coefficient Gram matrix $`G_{ij}=a_i(q_j)`$, with index
zero denoting $`\xi_0`$. Orthogonal projection gives

```math
\|v_0\|^2=G_{00}-G_{0\mathcal F}
              G_{\mathcal F\mathcal F}^{\dagger}G_{\mathcal F0}
 =\inf_c\left\|q_{\xi_0}-\sum_{\xi\in\mathcal F}c_\xi q_\xi\right\|^2.
\tag{PD7}
```

The Moore--Penrose inverse retains dependencies. Before comparing
with a positive diagonal matrix, remove the identical unit-square
rows in PD2. No deleted row is a different representative of
$`\xi_0`$'s orbit: its trace would be $`\mathrm{Tr}(\epsilon^2)\ge d`$,
with equality only at that index.

If $`n_0=1`$, then $`\mathcal J=\xi_0O_F`$. Every ambient index
has $`\xi/\xi_0`$ totally positive integral, hence trace at least
$`d`$, with equality only when it equals one. Thus $`\mathcal F`$
is empty: this low-index projection does nothing.

The exact conditional comparison is as follows. If, on the distinct
coefficient orbits,

```math
G\succeq c\,\mathop{\rm diag}(\Delta_\xi),\qquad c>0,
```

then PD7 gives $`\|v_0\|^2\ge c\Delta_{\xi_0}`$. In particular,
normalized Gram error at most $`\varepsilon<1`$ from the identity
would give $`(1-\varepsilon)\Delta_{\xi_0}\le\|v_0\|^2
\le(1+\varepsilon)\Delta_{\xi_0}`$.

The sufficient bound in the adapted-ray test is instead

```math
M_{\rm target}=\frac{4\,16^d e^{o(d)}}{LD^3},\qquad
\frac{\Delta_{\xi_0}}{M_{\rm target}}
 =\frac{n_0^2LD^2\pi^d\zeta_F(2)}{2\kappa}\,e^{-o(d)}.
\tag{PD8}
```

Thus such a near-diagonal estimate would not supply this sufficient
bound. The Gram estimate itself has not been proved. A smaller
source-matched ambient space can have a smaller Riesz vector; the
full-space lower comparison is not inherited by that smaller space.
A strong correlation of the deleted rows with $`q_{\xi_0}`$ could
also reduce PD7. Both possibilities remain open.

## 4. Level refinement and rational cusp coordinates

Replacing $`K`$ by a smaller fixer, with the restricted character,
does not improve this upper-bound strategy by itself. The old space
embeds isometrically in the new one for the same adelic probability
norm. Imposing the same Fourier zero conditions leaves that inclusion,
so the coefficient functional's norm cannot decrease. Additional
source-specific constraints would be additional input.

At another singular rational cusp choose
$`g\in\mathrm{SL}_2(F)`$ with translation ideal $`\Lambda`$.
Its horizontal covolume is $`\sqrt D N\Lambda`$, and the index
ideal is $`\mathfrak D_F^{-1}\Lambda^{-1}`$. The same unfolding gives

```math
\Delta_{\xi,g}
 =\frac{2V_F}{\kappa\sqrt D\,N\Lambda}
                    (4\pi)^{2d}|N\xi|^2.
\tag{PD9}
```

At maximal level, if the first column is $`(a,c)^t`$ and
$`I=(a,c)`$, then $`g n(x)g^{-1}=1+x(a,c)^t(-c,a)`$ gives
$`\Lambda=I^{-2}`$. Replacing $`g`$ by $`g m(t)`$ changes
$`\Lambda`$ to $`t^{-2}\Lambda`$, $`\xi`$ to $`t^2\xi`$, and the
coefficient by $`(Nt)^3`$ up to the sign frame. Both sides of PD9
scale by $`|Nt|^6`$; a width change is not a free reduction.

More invariantly, put $`m=N((\xi)\mathfrak D_F\Lambda)`$ and
normalize the coefficient by $`(N\Lambda)^{3/2}`$. Its identity
contribution is again $`2m^2(16\pi)^d\zeta_F(2)/(\kappa D)`$.
For a nonsingular cusp one must retain its translation character
and affine Fourier support; PD9 asserts only the singular-cusp
formula. Multiple cusp tests require their actual coefficient Gram,
as in [the source-specific dual certificate](source-specific-modular-dual-certificate.md).

## Written-proof and source scope

The author derived and read the complete argument, reopening the
actual SU line character, PN Haar, CS coefficients and the adapted-ray
projection. The primary read of Zhang--Zhang is Section 2's definitions,
unfolding and unit-orbit formula; no later trace-formula bound is used.
The probability unfolding, unit orbit, Schur complement and cusp-width normalization received a separate written review. The conditional Gram
comparison, exact level monotonicity and cusp-coordinate covariance
do not resolve the source-specific projected norm.
