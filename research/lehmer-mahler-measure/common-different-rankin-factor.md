# The coupled spherical Rankin factor at the actual common different

**Reviewed research, 2026-12-01.** This uses the
[actual good-place source identification](compatible-theta-rankin-realization.md#4-full-good-place-compact-invariance),
not an average of the auxiliary section. It keeps both Whittaker
normalizations and distinguishes fixed quotient Haar from
trace-self-dual quotient Haar. No global determinant-slice norm
comparison is asserted.

## 1. Data and the exact transported vectors

Let $`k`$ be a finite place outside two, relative $`E/F`$ ramification,
ramification of $`B`$ and the conductor of $`\lambda=\psi_c`$.
Write $`O,\pi,q`$ as usual. Choose $`d_0\in k^\times`$ with
$`v(d_0)=t\ge0`$ so that $`\psi(x)=\psi_0(d_0x)`$, where
$`\psi_0`$ has conductor $`O`$. Put

```math
b=\mathop{\mathrm{diag}}(d_0^{-1},1),\qquad
K=\mathop{\mathrm{GL}}_2(O),\qquad K'=bKb^{-1}.
```

The actual binary seed is $`1_{O_E}`$ and the quaternion seed is
$`1_{2O_B}=1_{M_2(O)}`$. Denote its literal section at the
Siegel–Weil point one by $`f_B`$. Let $`f_0`$ be the unramified
section of $`\mathop{\mathrm{Ind}}_B^{\mathrm{GL}_2}
(|\cdot|^{1/2}\otimes|\cdot|^{-1/2})`$, with $`f_0(1)=1`$.
Its triangular law is
$`f_0(\mathop{\mathrm{diag}}(x,y)g)=|x/y|f_0(g)`$.

GS9 gives right $`K'`$ invariance of the actual section.
It has value one at the identity and the same triangular law.
Uniqueness of the conjugated spherical line, or
[KS3](split-quaternion-rankin-section.md#2-exact-evaluation-of-the-section),
therefore gives

```math
f_B(g)=q^{-t}f_0(gb)=f_0(b^{-1}gb).
\tag{UF1}
```

The first equality also follows from $`f_0(b)=q^t`$; the second
uses triangular covariance. This is the section at point one,
not a claim about an arbitrary flat section away from that point.

Let $`\Pi,\rho`$ be the actual unramified representations, both
with central character $`\delta`$. Take their
$`\psi_0`$-spherical Whittaker functions with value one at the
identity. Their actual $`K'`$-fixed lines are

```math
W_\Pi(g)=C_\Pi W_\Pi^0(b^{-1}gb),\qquad
W_\rho(g)=C_\rho W_\rho^0(b^{-1}gb).
\tag{UF2}
```

Conjugation sends $`n(x)`$ to $`n(d_0x)`$, so the character is
$`\psi`$, and sends $`K'`$ to $`K`$. The constants $`C_i`$
are actual unit-index Whittaker values, not unit Hilbert norms.
For the literal binary GS4 integral, $`C_\rho=1`$: its torus
integral is exactly the norm-one unit group of mass one.
The global factor $`1/(h_EL)`$ remains outside the local product.

## 2. Fixed quotient Haar and the conjugation Jacobian

Let $`G=\mathop{\mathrm{GL}}_2(k)`$, with center $`Z`$ and upper
unipotent group $`N`$. First use quotient Haar $`\mu_0`$ on
$`ZN\backslash G`$ with Iwasawa formula

```math
d\mu_0=|y|^{-1}d^\times y\,dk,\qquad
\mathop{\mathrm{vol}}(O^\times,d^\times y)
=\mathop{\mathrm{vol}}(K,dk)=1.
\tag{UF3}
```

Equivalently, give $`G`$ compact mass one, the center unit group
mass one and $`N(O)`$ mass one. These normalizations stay fixed
when the additive character changes.

The automorphism $`T(g)=b^{-1}gb`$ preserves Haar on $`G`$ and
$`Z`$, and scales $`N`$ Haar by $`|d_0|=q^{-t}`$.
Quotient disintegration gives, for an integrable invariant function,

```math
\int_{ZN\backslash G}F(Tg)\,d\mu_0(g)
 =q^{-t}\int_{ZN\backslash G}F(g)\,d\mu_0(g).
\tag{UF4}
```

Indeed changing the inner unipotent variable in
$`\int_G H(Tg)\,dg=\int_GH(g)\,dg`$ contributes
$`|d_0|^{-1}`$, so the outer pushforward contributes $`|d_0|`$.
This is not a compact-index calculation.

The paired integrand $`\overline{W_\Pi}W_\rho f_B`$ is invariant
under $`ZN`$: both unipotent and central characters cancel.
Thus

```math
\begin{aligned}
I_\psi(\mu_0)&=\overline{C_\Pi}C_\rho q^{-t}I_0(\mu_0),
\\ I_0(\mu_0)&=\int_{ZN\backslash G}
\overline{W_\Pi^0(g)}W_\rho^0(g)f_0(g)\,d\mu_0(g).
\end{aligned}
\tag{UF5}
```

This uses the paired source vectors, without substituting an
uncoupled compact mean.

## 3. The unramified integral at unitary point one

Let $`a,b_1`$ be the Satake parameters of $`\Pi^\vee`$, and
$`c,e`$ those of $`\rho`$. Put
$`h_n(x,y)=\sum_{j=0}^n x^jy^{n-j}`$.
They are unitary by temperedness. The spherical Whittaker formula gives

```math
I_0(\mu_0)=\sum_{n\ge0}h_n(a,b_1)h_n(c,e)q^{-n}
 =\frac{L_k(1,\Pi^\vee\times\rho)}{\zeta_k(2)}.
\tag{UF6}
```

Here $`ab_1ce=1`$ because the two central characters are equal.
The elementary identity is

```math
\sum_{n\ge0}h_n(a,b_1)h_n(c,e)X^n
=\frac{1-ab_1ceX^2}
{(1-acX)(1-aeX)(1-b_1cX)(1-b_1eX)}.
```

Sum the geometric expressions for $`h_n`$; repeated parameters
follow by continuity. At $`X=q^{-1}`$ absolute convergence follows
from $`|h_n|\le n+1`$. The section's $`f_0(i(y))=|y|`$ cancels
the quotient $`|y|^{-1}`$, leaving the two Whittaker factors
$`q^{-n/2}`$.

This is also [Popa Lemma 4.2.1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/692499C817F27A30C37241AFA35E5691/S0010437X06002259a.pdf/central-values-of-rankin-l-series-over-real-quadratic-fields.pdf)
with product central character one. No later simultaneous-ramification
restriction or test-vector formula is used. If $`E_v`$ is inert,
the binary Whittaker function vanishes at odd valuations, so
extension of the norm-domain integral adds zero.

## 4. The trace-self-dual additive normalization

The measure self-dual for $`\psi`$ gives $`O`$ volume $`q^{-t/2}`$.
Keeping $`G`$ and $`Z`$ Haar fixed therefore gives

```math
d\mu_\psi=q^{t/2}d\mu_0,\qquad
I_\psi(\mu_\psi)=\overline{C_\Pi}C_\rho q^{-t/2}
 \frac{L_k(1,\Pi^\vee\times\rho)}{\zeta_k(2)}.
\tag{UF7}
```

UF5 and UF7 are different measure conventions for the same literal
section. A global unfolding must specify its actual group, center,
Fourier quotient and compact measures. For local quotient Haar
$`c_v\mu_0`$, the factor is $`c_vq^{-t}`$, not automatically
$`q^{-t/2}`$.

Over a set $`S`$ of these places, UF7 retains
$`D_S^{-1/2}`$, where $`D_S=\prod_{v\in S}q_v^{t_v}`$.
Its squared modulus retains $`D_S^{-1}`$. Neither has been
replaced by an exponential-in-degree estimate.
The $`C_\Pi`$ factors, all omitted finite and archimedean places
and the global probability normalization remain necessary.

[SC11](compatible-rankin-conductor.md#5-the-rankin-value-has-a-positive-sign)
makes the assembled standard value positive; its unramified
self-dual Euler factors are already positive. The phase
$`\overline{C_\Pi}C_\rho`$ is still retained.
No positive global operator identity or lower determinant-one
product norm is proved. The
[all-place transport](relative-rankin-transport-and-division.md)
extends the measure calculation while retaining the other local data.

## Written-proof review

The author derived and read the complete UF1–7 draft at SHA-256
`652dd11f003d34065a1db3239f0be2de532244f2643c1328435f23511001bd1c`.
The coordinating and five-flow researchers independently read and
passed the full mathematical/dependency proof.
The five-flow reviewer reopened Popa's actual Section 4.2 definition
and full Lemma 4.2.1 statement and short power-series proof.
The coordinating reviewer used the displayed derivation and
GS/KS/SC, without claiming a fresh Section 4.2 audit.
The author read those Popa passages and the full SO unfolding.
No global Haar/slice or ramified lower-contraction estimate is inferred.

The author and five-flow reviewer read and passed the complete saved
proof, including the dependency-link and display-format deltas. The
coordinating reviewer had read the complete underlying proof and source
interfaces, and then checked the final display, link, review-receipt and
navigation corrections; this is not a third complete saved-format read.
All local targets and scoped Markdown and repair-idempotence checks
passed. No formal verification is claimed.
