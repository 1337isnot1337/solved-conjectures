# The full binary class domain and its compact determinant fiber

**Reviewed research, 1 December 2026.** This extends the
[direct-character different/fiber reduction](genus-different-and-compact-fiber.md)
to the [all-binary genus-mean operator](all-binary-genus-covariance.md).
Every packet character has a compatible finite-order Hecke extension.
Its finite norm-unit phases act unitarily on the full coefficient
domain. The exact $`D_F^{-2}`$ squared-norm scalar and one specified
unit/sign fiber remain. No lower norm or conductor bound is proved.

Use the Salem quadratic extension $`E/F`$, its involution $`\iota`$,
the norm-one torus $`T`$, and the existing quadratic character
$`\chi=\psi_c|_T`$. Its archimedean character is the sign at the
distinguished split real place and is trivial at the other real
places. Put

```math
\mathcal A=T(F)\backslash T(\mathbb A_F),\qquad
C_E=T(F)\backslash T(\mathbb A_F)/(T(F_\infty)K_T),
\qquad h=|C_E|,\quad X=\ell^2(C_E,1/h).
```

The compact abelian group $`\mathcal A`$ is the same anisotropic
torus quotient used in [RN](odd-hilbert-rallis-norm.md) and
[JP](joint-binary-quaternion-packet.md). A character
$`\nu\in\widehat C_E`$ is viewed as a finite-order character of
$`\mathcal A`$, trivial on the full archimedean torus and the actual
maximal finite compact $`K_T`$. Retain the original $`B_0`$ or
even-degree finite-split quaternion source, its auxiliary
$`P=2O_B`$, and the AC mean operator.

## 1. The global kernel, including its local signs

Multiplicative Hilbert 90 induces a topological isomorphism

```math
H:\mathcal G=E^\times\mathbb A_F^\times
       \backslash\mathbb A_E^\times\longrightarrow\mathcal A,
\qquad H(y)=y/\iota(y).
\tag{AB1}
```

Indeed, local Hilbert 90 is a continuous open surjection with
kernel $`F_v^\times`$. At almost every place it maps the unit
subgroup onto $`T(O_v)`$, so the local maps give the adelic
quotient. Rational Hilbert 90 identifies the image of
$`E^\times`$ with $`T(F)`$. These are the actual norm-one and
quotient-torus groups; inclusion of norm-one ideles is a different map.

Write $`j:\mathcal A\to\mathcal G`$ for that inclusion.
Both composites $`Hj`$ and $`jH`$ are squaring: the latter uses
$`y/\iota(y)=y^2/N(y)`$ modulo $`\mathbb A_F^\times`$. Hence

```math
\ker j=\mathcal A[2].
\tag{AB2}
```

Every element of this kernel is represented by an idele in
$`\mu_2(\mathbb A_F)`$. Choose a representative
$`t\in T(\mathbb A_F)`$ and write $`t=za`$ with
$`z\in E^\times`$ and $`a\in\mathbb A_F^\times`$. The equation
$`N(t)=1`$ gives $`N(z)a^2=1`$. Thus $`N(z)`$ is a square in
every completion of $`F`$. It is a global square $`b^2`$:
otherwise the nontrivial quadratic extension
$`F(\sqrt{N(z)})/F`$ has an inert finite place, contradicting
that local condition. Only qualitative Chebotarev is used, with
no effective constant, as in the saved
[HO separation argument](odd-hilbert-packet-orthogonality.md).
Now $`z/b\in T(F)`$ and $`t/(z/b)=ab`$ has square one
at every place. The converse is immediate.

These scalar signs lie in $`K_T`$ at every finite place and in
$`T(F_\infty)`$ at infinity. Therefore

```math
\nu|_{\mathcal A[2]}=1.
\tag{AB3}
```

This concerns the full compact adelic quotient. It does not say
that $`\nu`$ has a square root in $`\widehat C_E`$.

## 2. A compatible finite-order Hecke extension

The subgroup $`2\mathcal A=\{a^2:a\in\mathcal A\}`$ is compact
and closed. Define $`f_\nu(a^2)=\nu(a)`$ on it. This is
well-defined by AB3 and continuous because
$`\mathcal A/\mathcal A[2]\to2\mathcal A`$ is a homeomorphism
of compact Hausdorff groups. The character-extension theorem for
a compact subgroup of a locally compact abelian group extends
$`f_\nu`$ to a continuous character $`\vartheta_\nu`$ of
$`\mathcal A`$. Consequently

```math
\vartheta_\nu^2=\nu.
\tag{AB4}
```

If $`\nu`$ has order $`m`$, then $`\vartheta_\nu`$ has
order dividing $`2m`$. It is therefore trivial on the connected
component of $`T(F_\infty)`$. That archimedean torus has only
one remaining component sign, at the distinguished split real
place. Multiply $`\vartheta_\nu`$ by $`\chi`$ if necessary
to kill that sign. Since $`\chi^2=1`$, AB4 is unchanged.
Henceforth choose $`\vartheta_\nu|_{T(F_\infty)}=1`$ and set

```math
\lambda_\nu(y)=\vartheta_\nu(y/\iota(y)),
\qquad y\in\mathbb A_E^\times.
\tag{AB5}
```

This is a finite-order Hecke character: it is trivial on
$`E^\times`$ by rational Hilbert 90. It is trivial on
$`\mathbb A_F^\times`$ because $`y/\iota(y)=1`$ there,
and on all $`E_\infty^\times`$ by the chosen archimedean
restriction. For $`t\in T(\mathbb A_F)`$ one has
$`t/\iota(t)=t^2`$, so

```math
\lambda_\nu|_T=\nu,\qquad
\lambda_\nu|_{\mathbb A_F^\times}=1,\qquad
\lambda_\nu|_{E_\infty^\times}=1.
\tag{AB6}
```

Choose $`\lambda_1=1`$. The other choices need not be
multiplicative in $`\nu`$. No finite conductor bound, common
unramified locus beyond almost all places, or square root in
the original finite class group is asserted.

The classical extension input is Dikran Dikranjan,
*Introduction to Topological Groups*, version 26 February 2018,
[Corollary 11.3.4, printed p76, and Lemma 12.4.11(a),
printed p94](https://users.dimi.uniud.it/~dikran.dikranjan/ITG.pdf).
The statements and their displayed short proofs, including the
invocation of character separation, were read in the primary PDF.
This is not a full audit of the book's Pontryagin-duality proof.
The local and rational Hilbert-90 inputs are the previously used
GS/RN conventions.

## 3. Common center and unchanged binary restrictions

Put $`\Lambda_\nu=\psi_c\lambda_\nu`$. Its restriction to
$`T`$ is $`\chi\nu`$, its restriction to
$`\mathbb A_F^\times`$ equals that of $`\psi_c`$, and its
archimedean character equals that of $`\psi_c`$. Apply the
literal [GS similitude integral](compatible-theta-rankin-realization.md)
with the same Schwartz function $`\phi`$ and probability
divisor $`hL`$:

```math
\begin{aligned}
\Xi_\nu(g)&=\frac1{hL}\int_{[T]}
 \theta(tu,g;\phi)\Lambda_\nu(tu)^{-1}\,dt,
\qquad Nu=\det g,
\\ g_1&=\mathop{\mathrm{diag}}(1,\det(g)^{-1})g.
\end{aligned}
\tag{AB7}
```

Use GS rational extension on $`GL_2(F)`$ times the
norm-determinant domain and zero outside. The Hasse norm and
rational-invariance proof is unchanged: it requires a Hecke
character, not a quadratic one. Every $`\Xi_\nu`$ has the
common unitary central character
$`\delta=\eta_{E/F}\psi_c|_{\mathbb A_F^\times}`$ and the
same archimedean weight-one type. The inverse character in AB7
causes no new central factor because
$`\psi_c|_{\mathbb A_F^\times}`$ is quadratic and
$`\lambda_\nu|_{\mathbb A_F^\times}=1`$. Exactly,

```math
\Xi_\nu|_{SL_2(\mathbb A_F)}=F_{\chi\nu}.
\tag{AB8}
```

The direct GS constant-term argument proves cuspidality:
$`N_E(x)=0`$ forces $`x=0`$, and the nontrivial torus
character $`\chi\nu`$ kills that term. Nontriviality follows
from its primary sign. No automorphic-induction identification
or conductor estimate is needed. In particular, no SC good-place
hypothesis is inferred for these freely chosen extensions.

The probability-orthonormal basis of $`X`$ is
$`e_\nu(a)=\nu(a)^{-1}`$. For
$`\xi=\sum_\nu c_\nu e_\nu`$,

```math
\sum_\nu|c_\nu|^2=\|\xi\|_X^2,\qquad
\mathcal B\xi=\sum_\nu c_\nu F_{\chi\nu}.
```

This is precisely the AC normalization. The extensions introduce
neither an $`h`$ factor nor a new coefficient normalization.
The distinction between a direct extension and the Hilbert-90
pullback remains the one in [DC7–9](cm-induced-torus-parameter.md).

## 4. Different translation for the entire operator

Use the actual DG objects $`b,f_0,E_0(1,-)`$, so
$`\Theta_{\rm gen}(g)=D_F^{-1}E_0(1,gb)`$ with the original
weight-two section. For every $`\nu`$ define

```math
\Xi_{\nu,0}(g)=\Xi_\nu(gb^{-1}),\qquad
Z_{\nu,0}=\Xi_{\nu,0}E_0(1,-),\qquad
(\mathcal S_kc)(g)=\sum_\nu c_\nu Z_{\nu,0}(gk).
```

All $`Z_{\nu,0}`$ have central character $`\delta`$.
The output of $`\mathcal S_k`$ carries its actual weight,
and its norm is the same invariant probability norm as PN/AC.
Direct substitution, for every coefficient vector, gives

```math
T_{\rm m}c=D_F^{-1}\mathcal S_bc,\qquad
\lambda_{\rm m}=\|T_{\rm m}\|^2
                =D_F^{-2}\|\mathcal S_b\|^2.
\tag{AB9}
```

This is the entire all-binary genus-mean operator. It does not
identify its norm with the full $`GL_2`$ probability norm.

Use DH's factorization $`b=\gamma zsk`$, with $`\gamma`$
rational, $`z`$ central, $`s\in SL_2(\mathbb A_F)`$, and
$`k`$ diagonal with finite unit and real sign entries.
Rational conjugation and right $`s`$-translation preserve
the $`SL_2`$ quotient probability. The common central scalar
$`\delta(z)`$ has modulus one. The same output unitary change
of variables works for all $`\nu`$. Hence

```math
\|\mathcal S_bc\|=\|\mathcal S_kc\|\quad\text{for every }c,
\qquad
\lambda_{\rm m}=D_F^{-2}\|\mathcal S_k\|^2.
\tag{AB10}
```

Hecke's ordinary class-group square theorem is exactly the
previously reviewed DH input. No new narrow/ray square or
global positivity is used.

## 5. Norm units act unitarily on the coefficient domain

Fix a finite $`v`$ and $`u\in U_v=N(O_{E_v}^\times)`$.
Choose $`x\in O_{E_v}^\times`$ with $`Nx=u`$ and put
$`k_u=\mathop{\mathrm{diag}}(1,u)`$. Write
$`\lambda'_v=\psi_{a_vc,v}`$ for the actual quadratic
[CT scalar](odd-twisted-km-period.md). Unit multiplication
preserves the literal CT cutoffs and lattice, giving

```math
L(x)\Phi_v=\lambda'_v(x)^{-1}\Phi_v.
```

The GS convention for $`g_1`$ implies
$`(gk_u)_1=k_u^{-1}g_1k_u`$. Weil covariance is
$`\omega((gk_u)_1)=L(x)^{-1}\omega(g_1)L(x)`$.
Using the norm lift $`t_0x`$ in AB7 gives

```math
\Xi_\nu(gk_u)=\alpha_{\nu,v}(u)\Xi_\nu(g),\qquad
\alpha_{\nu,v}(u)=\Lambda_{\nu,v}(x)^{-1}\lambda'_v(x)^{-1}.
\tag{AB11}
```

The scalar has modulus one and is independent of the norm
lift. Two lifts differ by $`T(O_v)`$, where $`\Lambda_\nu`$
restricts to $`\chi\nu=\chi`$ and $`\lambda'_v`$ restricts
to $`\chi`$. Their product on that ratio is $`\chi^2=1`$.
The rational and zero extensions preserve the equality since
$`k_u`$ has norm determinant.

The diagonal $`b`$ commutes with $`k_u`$, so AB11 also holds
for $`\Xi_{\nu,0}`$. The auxiliary $`E_0`$ is fixed by
$`k_u`$: choose a unit of $`O_{B_v}`$ with reduced norm
$`u`$, use its left multiplication to preserve $`2O_{B_v}`$,
evaluate the same covariance at zero, and sum and continue as
in DH4. This applies to split and division quaternion orders.
Thus AB11 also holds for $`Z_{\nu,0}`$.

Let $`\alpha_\nu(u)`$ be the product of these scalars. It is
defined on the full finite product of $`U_v`$: all but
finitely many local factors are one for each of the finitely
many $`\nu`$. Define the diagonal unitary
$`U(u)c=(\alpha_\nu(u)c_\nu)_\nu`$. For every $`k`$,

```math
\mathcal S_{kk_u}=\mathcal S_kU(u),\qquad
\|\mathcal S_{kk_u}\|=\|\mathcal S_k\|.
\tag{AB12}
```

There is no summation or index loss. The same conclusion holds
for $`\mathop{\mathrm{diag}}(u,1)`$, since it is the central
$`uI`$ times $`\mathop{\mathrm{diag}}(1,u^{-1})`$.
The common central factor is unitary. Phases can depend on
$`\nu`$, so a fixed mixed vector need not retain its norm.
The conclusion uses the full coefficient domain and its
operator norm.

## 6. The remaining family and quantitative gate

At split and relatively unramified finite places,
$`U_v=O_v^\times`$. At every relatively ramified finite place,
the local unit norm index is two, including dyadic places.
Let $`r_E`$ count those places. For its operator norm the
DH compact diagonal can therefore be replaced by one of at most

```math
2^{d+r_E}=2^d\exp(o(d))
\tag{AB13}
```

unit/sign representatives $`k_j`$. All real signs and all
ramified-unit cosets remain. For one actual representative
determined by $`b`$ and its chosen factorization,

```math
\lambda_{\rm m}=D_F^{-2}\|\mathcal S_{k_j}\|^2.
\tag{AB14}
```

This is not their average or maximum, and different representatives
need not have equal norms. The actual even-degree sufficient
target is still

```math
hL\|\mathcal S_{k_j}\|^2
       \ge D_F^2\,16^{-d}\exp(-o(d)).
```

The extensions realize the unchanged $`SL_2`$ family and its
unitary domain action. They give no sparse-conductor theorem,
common compact of controlled volume, positivity of determinant
Fourier pairings or lower norm. Existing source, rank, mass and
centered estimates concern the same actual $`SL_2`$ source.
This does not extend CQ/SU to the unreviewed odd quaternion
source or identify a holomorphic toric test with an angular-trivial
zero-frequency packet.

## Written-proof review and scope

The author, coordinating and three-flow researchers read the complete
AB1–14 argument and reopened its actual GS, DC, AC, CT and DG/DH
interfaces. They read the exact primary character-extension statements
and displayed short proofs specified in Section 2; no full
Pontryagin-duality proof audit is claimed.

The author, coordinating reviewer and three-flow reviewer read and
passed the entire saved proof and both complete navigation diffs.
The local dependency targets, scoped Markdown and repair-idempotence
checks passed. This receipt-only edit records the completed reviews. No lower genus-product bound, conductor estimate,
Salem gap, numerical proof or Lean verification is claimed.
