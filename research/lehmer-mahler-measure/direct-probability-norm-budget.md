# A direct probability-norm budget for the joint Salem packet

**Reviewed conditional reduction, 2026-12-01.** A lower bound
$`h_EL S\ge(1/4)^d\exp(-o(d))`$ for the actual weight-three product
would suffice for a Salem gap. Here $`S`$ is its determinant-one
probability norm. This lower bound remains unproved. The reduction
uses no lower bound on the binary coefficient Riesz norm.

Use the Salem construction and $`B_0=(-3,-1)_{\mathbb Q}`$ of
[QP](quaternion-auxiliary-rallis-interface.md),
[QD](quaternion-marked-density.md),
[QO](quaternion-auxiliary-orbit-rank.md) and
[JP](joint-binary-quaternion-packet.md). Write

```math
d=[F:\mathbb Q],\quad D=D_F,\quad
R_E=N(\mathop{\mathrm{disc}}(E/F)),\quad
R_B=N(\mathop{\mathrm{disc}}_{\rm red}B),\quad
h=h_E,\quad L=\log\beta,\quad
\sigma^2=M_{\mathfrak m}\rho_{\mathfrak m}.
```

All asymptotics refer to bounded-Mahler Salem families with fixed
$`B_0`$, retaining the uniform errors in the saved estimates.
Let $`Z_1=F_\tau(\Phi)\Theta_{{\rm gen},0}`$ be the actual scalar
product from JP8--9, including the binary coefficient $`2/(hL)`$
and the literal finite Schwartz functions. Its scalar period vector
is $`z_\tau=\overline{Z_1}/\sigma`$ in the unitary conjugate realization.
Define

```math
S=\|Z_1\|^2_{\mathop{\mathrm{SL}}_2(F)\backslash
                   \mathop{\mathrm{SL}}_2(\mathbb A_F),\,\mathrm{prob}}.
\tag{PN1}
```

This definition needs no $`\mathrm{GL}_2`$ extension. When the
compatible determinant realization is used, $`Z_1`$ is its actual
restriction with the original normalization.

## 1. The full finite-compact source volume

Give every finite $`\mathrm{SL}_2(O_v)`$ Haar mass one. At each real
place use the Iwasawa coordinates
$`n(x)\mathop{\mathrm{diag}}(\sqrt y,1/\sqrt y)k(\theta)`$, with
$`\theta`$ of period $`2\pi`$, and Haar

```math
dg_{\rm phys}=\frac{dx\,dy}{y^2}\frac{d\theta}{2\pi}.
```

This is the [WR physical real Haar](critical-ternary-rallis-interface.md#3-exact-real-factor-in-the-physical-haar-convention):
its radial Cartan density is $`4\pi\sinh(2t)\,dt`$ when both compact
factors have probability Haar. The total adelic quotient volume is

```math
V_{\rm src}=D^{3/2}\zeta_F(2)/\pi^d.
\tag{PN2}
```

For the normalization proof, on the chart $`a\ne0`$ write a
determinant-one matrix as $`(a,b;c,(1+bc)/a)`$ and use the invariant
differential $`\omega=da\wedge db\wedge dc/a`$. The standard trace
character has self-dual additive measure
$`\mathop{\mathrm{vol}}(O_v)=q_v^{-t_v/2}`$, where
$`t_v=v(\mathfrak D_{F_v/\mathbb Q_p})`$, and ordinary Lebesgue
measure at real places. Its global additive quotient has covolume
one. Thus the product differential measure is Tamagawa measure,
without an additional discriminant multiplier.

At a finite place the identity residue class has smooth coordinates
in $`1+\varpi O,\varpi O,\varpi O`$, of measure $`q^{-3-3t/2}`$.
The $`q(q^2-1)`$ residue classes are its translates. Therefore

```math
\mathop{\mathrm{vol}}_\omega(\mathop{\mathrm{SL}}_2(O_v))
 =q_v^{-3t_v/2}(1-q_v^{-2}).
\tag{PN3}
```

At the real identity, $`da=dy/2`$, $`db=dx+d\theta`$ and
$`dc=-d\theta`$, up to reversing rotation. The absolute Jacobian
gives $`|\omega|=\pi dg_{\rm phys}`$; invariance extends this
everywhere. Multiplying the local conversions gives

```math
d\mu_{\rm Tam}=\pi^dD^{-3/2}\zeta_F(2)^{-1}\,dg.
\tag{PN4}
```

The Tamagawa number of $`\mathrm{SL}_2/F`$ is one, the $`B=M_2(F)`$
case of [Voight, *Quaternion Algebras*, v1.0.7u](https://jvoight.github.io/quat-book.pdf),
Theorem 29.11.3, printed pp. 523--525. Its self-dual and compatible
norm-one measures are those of Sections 29.8 and 29.11. The
$`n^{-1}dt/t`$ in 29.8.26 cancels the reduced-norm degree $`n`$,
introducing no further constant. Equivalently, dividing the matrix
multiplicative measure by the determinant measure gives the displayed
differential on the norm-one fiber. This theorem and PN4 prove PN2.

For $`F=\mathbb Q`$, PN2 is $`\pi/6`$. The effective classical
quotient has area $`\pi/3`$ because the rational central stabilizer
has order two. In general the physical Hilbert quotient volume is
$`2V_{\rm src}`$, as in [WR13](critical-ternary-rallis-interface.md#5-source-physical-measure-and-actual-target-component-mass).
The factor is two, not $`2^d`$: a rational central element has the
same sign in all embeddings. No class-number hypothesis enters
the adelic computation.

## 2. The actual scalar physical norm

[CW1](cyclic-riesz-energy-frame.md#1-the-actual-cyclic-invariant-source)
assigns the scalar realization twice its product-Haar norm. This
preserves evaluation adjoints on the full finite compact and does
not reinterpret the scalar on a new congruence quotient. Hence

```math
\|z_\tau\|_{\rm phys}^2=2V_{\rm src}S/\sigma^2.
\tag{PN5}
```

The proved scalar bound is $`\|\mathcal A_6\|\le\exp(o(d))`$.
The period vector is orthogonal to its kernel, so its inverse
quadratic form is at least
$`\exp(-o(d))\|z_\tau\|_{\rm phys}^2`$. The exact period-two
minimization [JP9](joint-binary-quaternion-packet.md#5-minimum-energy-and-the-exact-remaining-lower-target)
gives

```math
N_{\tau,\min}
 \le\frac{4\kappa_6\exp(o(d))}{L^2\|z_\tau\|_{\rm phys}^2}
 =\frac{2\kappa_6\sigma^2\exp(o(d))}{L^2V_{\rm src}S}.
\tag{PN6}
```

No lower coefficient-Riesz norm bound or full-vector theta estimate
after cyclic projection is used.

## 3. Multiplication of the proved constants

Write $`V_{\rm tgt}`$ for the marked physical target volume. QP4,
QD7, QM2 and QO give

```math
\begin{aligned}
\kappa_6\sigma^2
 &=\frac4\pi\rho_{\mathfrak m}
       \left(\frac\pi{64}\right)^dD^{-3}R_B^{-1}R_E^{-1/2},
\\ V_{\rm tgt}
 &\le2\pi^3D^{15/2}R_B^4
       \left(\frac3{128\pi^9}\right)^d\exp(o(d)),
\\ m_H&=2D^3R_B^2(16\pi^4)^{-d}\zeta_F(2)^2C_B,
& C_B&=\prod_{v\in S_B}\frac{(1-q_v^{-1})^2}{2},
\\ r&\le256^d\exp(o(d)).
\end{aligned}
\tag{PN7}
```

The division by two in every local $`C_B`$ factor is retained.
Since $`|S_B|=o(d)`$, its inverse is $`\exp(o(d))`$. Also
$`R_E^{-1/2}\le1`$ and $`\zeta_F(2)^{-1}\le1`$. Multiplication gives

```math
\frac{r\kappa_6\sigma^2V_{\rm tgt}}{m_H}
 \le4\pi^2\rho_{\mathfrak m}D^{3/2}R_B
       \left(\frac3{2\pi^4}\right)^d\exp(o(d)).
\tag{PN8}
```

Dividing by PN2 cancels $`D^{3/2}`$ and changes the base by $`\pi`$:

```math
\frac{r\kappa_6\sigma^2V_{\rm tgt}}{m_HV_{\rm src}}
 \le4\pi^2\rho_{\mathfrak m}R_B
       \left(\frac3{2\pi^3}\right)^d\exp(o(d)).
\tag{PN9}
```

For the actual period-two minimizer put
$`\mathrm{Cost}=rV_{\rm tgt}N_{\tau,\min}/(hm_H)`$. PN6 and PN9 imply

```math
\begin{aligned}
L\,\mathrm{Cost}
 &\le\frac{8\pi^2\rho_{\mathfrak m}R_B}{hLS}
       \left(\frac3{2\pi^3}\right)^d\exp(o(d))
\\ &\le\frac{8\pi^2}{hLS}
       \left(\frac9{2\pi^3}\right)^d\exp(o(d)).
\end{aligned}
\tag{PN10}
```

The last step uses $`\rho_{\mathfrak m}\le1`$ and $`R_B\le3^d`$
for the fixed $`B_0`$, not $`R_B=\exp(o(d))`$.

## 4. The remaining sufficient lower bound

JP6 is $`L\,\mathrm{Cost}\ge2A_5(R)`$. Along a hypothetical
sequence of Salem numbers tending to one, $`d\to\infty`$ by
fixed-degree Northcott finiteness and $`L\to0`$. Use the same
fixed admissible radius and positive $`A_5(R)`$ as in the
[wide-band contradiction](wide-elliptic-hilbert-band.md#4-the-same-coefficient-source-and-the-remaining-overlap-target).
For any fixed $`c>9/(2\pi^3)`$, the actual lower bound

```math
hLS\ge c^d\exp(-o(d))
\tag{PN11}
```

would make PN10 tend to zero, a contradiction. In particular
$`c=1/4`$ suffices; the threshold is approximately $`0.14513`$.

PN11 remains unproved. It is an alternative sufficient norm target,
not a claimed equivalent of the older sufficient overlap bound.
A standard-value estimate $`D_F^{-\varepsilon}\exp(-o(d))`$ alone
cannot be treated as $`c^d\exp(-o(d))`$ when $`\log D_F/d`$ is
unbounded. The actual global unfolding constants and ramified
local contractions remain part of the needed lower-norm argument.

## Written-proof and source review

The coordinating author derived and read the complete PN1--11 proof.
The tensor and five-flow researchers independently read the whole
draft and its saved QP/QD/QO/JP/CW dependencies; both passed its
mathematical review. The coordinating and five-flow researchers also
read Voight's actual self-dual and idelic measure definitions in
Section 29.8 and the complete Lemma 29.11.1 and Theorem 29.11.3
proof, including its split Poisson calculation. The tensor researcher
read the complete latter source proof. Underlying convergence inputs
are dependencies, not claimed newly proved. The author and both
independent reviewers also read the entire final formatted proof and
the complete navigation diff and passed the saved package. No
numerical proof or formal verification is asserted.
