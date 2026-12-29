# One binary character in the joint quaternion packet

**Reviewed supporting argument, 2026-12-01.** This retains the literal
[rank-six source](quaternion-auxiliary-rallis-interface.md), full special-orthogonal
probability norm, maximal compact $`K_M`$ and evaluated scalar Rallis
operator. It changes the period functional by weighting the binary
packet with one actual character. The resulting sufficient target is
$`h_E\eta_\tau\ge L D_F^{-1}\exp(-o(d))`$ along a hypothetical Salem
sequence tending to one. That lower bound remains unproved; there is
no automatic class-number gain or asserted normalized $`\mathrm{GL}_2`$
identification.

## 1. The binary class set and its coefficient line

Use the [exact binary disintegration](hilbert-odd-torus-coefficients.md#4-positive-components-and-their-exact-factor-two)
and write

```math
\begin{gathered}
T_E=R^1_{E/F}\mathbb G_m,\qquad
K_T=T_E(\mathbb A_f)\cap\widehat O_E^\times,
\\ C_E=T_E(F)\backslash T_E(\mathbb A_f)/K_T,
\qquad |C_E|=h_E.
\end{gathered}
```

The positive-domain version
$`T_E(F)^+\backslash T_E(\mathbb A_f)/K_T`$ is the same set:
multiplication by the rational norm-one element $`-1`$ changes the
primary real sign and can be absorbed by the finite compact
$`-1\in K_T`$. Thus the geometric oriented class set has $`h_E`$
elements, not $`2h_E`$.

The [actual binary vector](odd-twisted-km-period.md) satisfies
$`\phi_E(kx)=\chi_f(k)\phi_E(x)`$ for $`k\in K_T`$, with $`\chi`$
quadratic and $`\chi_f(-1)=-1`$. Consequently $`K_T`$ preserves its
line and acts by $`\chi_f`$; it need not fix the vector. The same
is true of $`\Psi=\Phi\otimes e_{2O_B}`$ and every modular-compact
translate of $`\Psi`$, because the two actions commute.

For $`\nu\in\widehat C_E`$ put $`\tau=\chi\nu`$. The finite character
$`\tau_f`$ is trivial on $`T_E(F)^+`$ and restricts to $`\chi_f`$ on
$`K_T`$. We use it with its existing primary real sign factor; it is
the automorphic character of HF/RN. Let $`a`$ run through representatives
in $`T_E(\mathbb A_f)`$ of $`C_E`$:

```math
\tau=\chi\nu,\qquad
\tau_f|_{T_E(F)^+}=1,\qquad
\tau_f|_{K_T}=\chi_f,\qquad a\in C_E.
\tag{JP1}
```

The positive class set with vector fixer $`K_T^\chi`$ instead has
$`2h_E`$ elements. Its two elements over $`a`$ can be represented
by $`a`$ and $`a(-1_f)`$. Their binary periods differ by a minus
sign, and their $`\tau_f`$ weights also differ by a minus sign.
Hence the HF average over $`2h_E`$ classes equals the line-valued
average over the $`h_E`$ classes of JP1. This is an exact collapse,
with no new factor two.

## 2. Joint axes on the actual compact quotient

Use the [proper auxiliary genus and density](quaternion-auxiliary-rallis-interface.md#10-the-full-definite-genus-and-the-marked-probability-density)

```math
\begin{gathered}
I_H=H(F)\backslash H(\mathbb A_f)/K_H,\qquad
H=\mathop{\mathrm{SO}}(B,\mathop{\mathrm{Nrd}}),
\\ w_i=|H(F)\cap h_iK_Hh_i^{-1}|,\qquad
m_H=\sum_iw_i^{-1}.
\end{gathered}
```

The same positive-domain level quotient is

```math
X_K=G(F)^+\backslash
  \bigl(\mathbb H^5\times G(\mathbb A_f)/K_M\bigr),
\qquad G=\mathop{\mathrm{SO}}(N_E\perp\mathop{\mathrm{Nrd}}_B).
```

For each pair $`(a,i)`$ take the oriented cyclic record

```math
\gamma_{a,i}:s\bmod L\longmapsto(a_sz_0,ah_i).
\tag{JP2}
```

It is closed since $`\beta`$ commutes with both blocks and lies in
$`K_M`$. Its $`E`$-lattice is the fractional $`O_E`$-ideal
$`J_a=E\cap a\widehat O_E`$. A rational $`E`$-multiplier $`b`$
preserves $`J_a`$ exactly when $`b`$ is an $`O_E`$-unit, since
$`J_a`$ is invertible and its multiplier ring is $`O_E`$.
A primary-positive norm-one such unit is $`\beta^j`$. Therefore
every record has the same primitive length $`L`$, without winding.

An oriented rational axis-preserver has block form $`(m_b,h)`$,
with $`b\in T_E(F)^+`$ and $`h\in H(F)`$. Indeed preservation
of the primary $`E`$-plane forces the off-diagonal $`F`$-blocks
to vanish at the faithful primary embedding, and hence over $`F`$.
Its determinant on $`E`$ is one, so its auxiliary determinant is
also one.

Two records lie on the same oriented geometric axis precisely when

```math
a'^{-1}ba\in K_T,\qquad h_j^{-1}hh_i\in K_H.
\tag{JP3}
```

Thus $`(a,i)`$ and $`(a',j)`$ have the same pair of actual class
labels. The reverse implication follows from the same block
elements. This argument takes place in the full finite level quotient;
it assumes neither distinct adelic components nor equal component volumes.

The oriented stabilizer of a record is $`\beta^{\mathbb Z}`$ times
the proper automorphism group of its auxiliary lattice, of order $`w_i`$.
There are no additional $`E`$-rotations: primary positivity excludes
the other norm-one torsion unit $`-1`$.

The rational time-preserving reversal
$`r=(-\iota_E)\perp r_A`$, where $`r_A`$ is quaternion conjugation,
preserves $`M`$ and has determinant one. It sends the labels to

```math
([a]^{-1},[r_Ah_ir_A^{-1}]).
\tag{JP4}
```

This involution preserves $`w_i`$. Every rational axis-reverser is
an oriented axis-preserver times $`r`$, so JP4 accounts for all
unoriented identifications. A self-paired record and a pair of
different records both give weighted covering degree at most two
after weighting each plain cyclic tube by $`1/w_i`$.

The pure translations for all these axes have the same length $`L`$
and zero rotational part. The [arithmetic Margulis argument](quaternion-auxiliary-rallis-interface.md#11-axis-classification-and-disjoint-collars-in-dimension-five)
therefore separates their radius-$`R`$ tubes whenever $`R`$ is
admissible. It applies to pairs of elements in each arithmetic
component, not just translates of the original principal axis.
Every component has the original marked physical/probability
density $`1/\mathcal V_G`$ by QP8.

## 3. The same compact frame and a character-weighted period

Fix $`h`$ in the original cyclic cusp space with coefficient module
$`C`$, and assume $`\omega=\Omega_6(h)\ne0`$ when dividing by
$`r(h)`$. Every period-two application satisfies this condition.
The same compact frame has evaluation cost $`r(h)`$ and probability
norm $`N(h)`$. At each record $`ah_i`$, $`\beta`$ holonomy fixes
its evaluation vector: $`\beta`$ commutes with $`ah_i`$ and fixes
$`\Psi`$ and its modular orbit. Thus the plain cyclic period
$`P_{a,i}(h)`$ is defined in exactly the QP normalization, before
dividing by rotations or reversal.

Changing $`a`$ to $`ak`$, for $`k\in K_T`$, changes $`P_{a,i}`$
by $`\chi_f(k)`$ (or its inverse under the inverse action convention;
these are equal). This is actual line covariance, not scalar
invariance. Multiplication of $`a`$ by a rational element of
$`T_E(F)^+`$ only translates the real axis parameter and preserves
the period. Changing $`h_i`$ by rational $`H`$ or $`K_H`$ has
no effect, as in QP. Therefore

```math
P_\tau(h)=\frac1{h_Em_H}
 \sum_{a,i}\frac{\tau_f(a)^{-1}P_{a,i}(h)}{w_i}
\tag{JP5}
```

is independent of all representatives. The $`\nu`$ weights are
unitary. Antilinearity in $`h`$ is unchanged.

Frame Cauchy, the closed-one-form tube inequality, the degree-two
weighted covering and the common physical density give

```math
\frac{A_5(R)}{r(h)L}\sum_{a,i}\frac{|P_{a,i}(h)|^2}{w_i}
 \le2\mathcal V_GN(h).
```

Weighted Cauchy in JP5 gives
$`\sum_{a,i}|P_{a,i}|^2/w_i\ge h_Em_H|P_\tau|^2`$.
For $`P_\tau(h)=2`$ this proves

```math
L\ge\frac{2h_Em_HA_5(R)}{r(h)\mathcal V_GN(h)}.
\tag{JP6}
```

The realized rank is still bounded by the
[single seed orbit](quaternion-auxiliary-orbit-rank.md):
$`r(h)\le256^d\exp(o(d))`$. There is no $`h_E`$ or genus-class
factor in this rank or in the marked density. The factor $`h_E`$
in JP6 is a geometric sum, not an assertion about the source norm.

## 4. The actual character source and its leading coefficient

Let $`H_a`$ be the normalized positive binary period vector at
finite representative $`a`$, with its line covariance. The exact
HF disintegration, including the collapse of its two positive
classes in Section 1, gives the existing Hilbert theta lift

```math
F_\tau=\frac1{h_E}\sum_a\tau_f(a)^{-1}H_a.
```

This is exactly the [RN character lift](odd-hilbert-rallis-norm.md#1-characters-vectors-and-the-bound).
In particular it is cuspidal and holomorphic of parallel weight one;
it is not silently replaced by a normalized $`\mathrm{GL}_2`$ newform.

An integral vector of relative norm one in the $`a`$-translated
binary lattice forces $`a`$ into the old principal class $`C_E`$.
At that class the two signed primitive unit orbits give the
already proved coefficient $`2/L`$. Hence for every $`\nu`$,

```math
a_{F_\tau}(\Phi,1)=\frac2{h_EL}.
\tag{JP7}
```

The original unweighted principal vector is $`H_1=\sum_\nu F_\tau`$;
JP7 does not change that recovery normalization.

Use the probability proper-genus theta $`\Theta_{\rm gen}`$ of QP13.
Its zero component has constant one and all nonconstant scalar indices
lie in $`4O_F^+`$. The same positive-index argument proves the exact
weighted functional

```math
\begin{gathered}
Y_\tau=P_C(F_\tau\otimes\Theta_{\rm gen}),\qquad
P_\tau(h)=L\langle Y_\tau,h\rangle_{\rm phys},
\\ \langle Y_\tau,q_\Psi\rangle=\frac2{h_EL},
\qquad P_\tau(q_\Psi)=\frac2{h_E}.
\end{gathered}
\tag{JP8}
```

All translated coefficient modules are identified by their commuting
orthogonal action. They have the same abstract modular type. The
class phases change the kernel $`Y_\tau`$, not the cyclic source,
finite seed, scalar operator or its evaluation Gram.

## 5. Minimum energy and the exact remaining lower target

The kernel of the unchanged $`R_C`$ has zero smooth theta form on all
components and therefore zero $`P_\tau`$. Thus $`Y_\tau`$ is nonzero
and orthogonal to $`\ker R_C`$. Use the original unitary conjugation
$`J`$ and scalar evaluation $`E`$, and put

```math
\begin{gathered}
z_\tau=EJY_\tau,\qquad
D_\tau=\langle R_C^\dagger Y_\tau,Y_\tau\rangle
 =\langle\mathcal A_6^\dagger z_\tau,z_\tau\rangle,
\\ \eta_\tau=\frac{L^2\|q\|^2\|z_\tau\|^2}{4c_B}.
\end{gathered}
\tag{JP9}
```

The scalar representative is the unitary conjugate of
$`F_\tau(\Phi)\Theta_{{\rm gen},0}/\sigma`$. The
[exact inverse-energy minimization](one-period-inverse-energy.md#3-scalar-evaluation-and-the-inverse-identity)
under $`P_\tau(h)=2`$ gives

```math
N_{\tau,\min}=\frac{4\kappa_6}{L^2D_\tau}
 \le\frac{N_*\exp(o(d))}{\eta_\tau}.
```

Here $`\|\mathcal A_6\|\le\exp(o(d))`$,
$`N_*=\kappa_6c_B^{-1}\|q\|^2`$, and all physical constants are
the same as in QP14–15. Since $`q_\Psi`$ has period $`2/h_E`$,
the vector $`h_Eq_\Psi`$ is an explicit feasible source; no
normalization to period two is assumed without this factor.

Combine the [actual density](quaternion-marked-density.md#4-mass-and-source-cancellation-without-the-missing-overlap),
QO rank and [wider coefficient band](wide-elliptic-hilbert-band.md#4-the-same-coefficient-source-and-the-remaining-overlap-target).
Then

```math
r(h_{\tau,\min})\frac{\mathcal V_G}{h_Em_H}N_{\tau,\min}
\le4\pi^2\rho_{\mathfrak m}D_F^{-1}
 \left[\frac{3C_w}{8\pi^4}\right]^d
 \frac{\exp(o(d))}{h_E\eta_\tau}.
\tag{JP10}
```

The bracket is less than $`7/8`$. By JP6, $`L`$ times the left
side is at least $`2A_5(R)`$. Consequently it is sufficient that,
for some character $`\nu`$ in each member of any hypothetical
Salem sequence tending to one,

```math
h_E\eta_\tau\ge L D_F^{-1}\exp(-o(d)).
```

This is an unproved lower norm for a particular character-weighted
binary/genus product. If one renormalizes $`F'_\tau=h_EF_\tau`$
to coefficient $`2/L`$, then $`\eta'_\tau=h_E^2\eta_\tau`$ and
the sufficient condition becomes
$`\eta'_\tau\ge h_ELD_F^{-1}\exp(-o(d))`$.
This explicitly retains the $`h_E^2`$ mean-period rescaling
versus $`h_E`$ geometric sum. There is no automatic class-number gain.

The point of the change is that one torus character, rather than the
coherent principal sum, occurs inside the actual product. A Rankin
pairing with the weight-two genus Eisenstein section would be at
unitary $`s=1`$, but a quantitative identity requires the literal
finite section, all determinant components and the actual chosen
binary vector. Neither a normalized $`\mathrm{GL}_2`$ identification
nor an $`L`$-value lower bound is inferred here.

## Written-proof review

The author derived and read the complete argument. The coordinating
and five-flow researchers independently read the entire draft and
reopened the exact CT/HF line covariance and $`2h_E/h_E`$
disintegration, RN source, QP axis/frame/density/tube proof and
OP inverse-energy convention. The joint packet, class weights,
coefficient and energy rescaling passed those written-proof reviews.
No new external-theorem audit, lower overlap or normalized
automorphic identification is claimed.

The author, coordinating and five-flow researchers read the complete
saved proof and the full navigation changes. The saved conversion,
normalizations and local links passed those reviews.
No Lean verification or computational proof is claimed.
