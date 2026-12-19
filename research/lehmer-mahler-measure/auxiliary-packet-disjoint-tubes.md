# One fixed theta form on the auxiliary packet of short axes

**Reviewed research, 2026-12-01.** Keep the
[maximal-order auxiliary source](maximal-order-auxiliary-source.md),
its original scalar form, cyclic source type and probability
operator. Average its periods over the actual auxiliary torus
packet. The forms and Schwartz vectors are unchanged.
Summing disjoint tube inequalities supplies the exact factor
$`h_A`$ in MP10 without increasing the realized orbit rank or
changing the marked density.

The resulting mean-period source has a different scalar
evaluation $`z_{\rm av}`$. Its inverse-energy lower bound
remains open. The cycle construction is Salem-only.

Use
```math
 \begin{gathered}
 A=F(\sqrt{-3}),\qquad P=2O_A,\qquad
 M=O_E\perp O_A,\qquad G=SO(W),
 \\ K=K_M=\mathop{\mathrm{Stab}}_{G(\mathbb A_f)}(\widehat M).
 \end{gathered}
```
Write $`\beta`$ for the primitive positive norm-one unit,
$`L=\log\beta`$, and $`G_\infty^+`$ for the primary
time-preserving group with the other compact real factors.
Let $`T_A=\mathop{\mathrm{Res}}^1_{A/F}\mathbf G_m`$ act
trivially on $`E`$. Put
```math
 \begin{gathered}
 C_A=T_A(F)\backslash T_A(\mathbb A_f)/K_A,\qquad
 K_A=T_A(\mathbb A_f)\cap\widehat O_A^\times,
 \\ h_A=|C_A|,\qquad m_A=|\mu(A)|,\qquad
 \nu_M=2m_A\le16d^2.
 \end{gathered}
 \tag{MP1}
```
The normalizer bound is the
[maximal-order rotation bound](marked-spin-density.md#10-axis-normalizer-and-the-unchanged-energy-frame).
All cyclic periods use the positive direction of $`\beta`$;
their complex values are defined before quotienting by reversal.

## 1. The finite packet and its actual cycles

The set $`C_A`$ is finite. Send a norm-one finite idele $`t`$
to the fractional ideal
$`I=t\widehat O_A\cap A`$. It satisfies $`I\bar I=O_A`$,
and its ideal class takes finitely many values. Within a fixed
ideal class the additional obstruction is a totally positive
$`F`$-unit modulo norms of $`A`$-units. This quotient is
finite because those norms contain squares of $`F`$-units.
Thus finitely many $`T_A(F)`$-classes remain after dividing
by $`K_A`$.

Choose representatives $`t_i`$ for all classes. Use the
positive-domain model of the full adelic level quotient:
```math
 X_K=G(F)^+\backslash
       \bigl(\mathbb H^3\times G(\mathbb A_f)/K\bigr),
 \qquad G(F)^+=G(F)\cap G_\infty^+.
```
Equivalently use both primary real time components and divide
by the full $`G(F)`$. The positive-domain convention avoids
treating rational central $`-1`$ as an ineffective action on
$`\mathbb H^3`$ or on its bundle.

Let $`\gamma_i`$ be the oriented closed axis
```math
                    s\bmod L\longmapsto(a_s z_0,t_i),
 \tag{MP2}
```
where $`a_s`$ is the original $`E`$-axis translation.
It is closed because $`\beta`$ commutes with $`t_i`$ and
$`\beta_f\in K`$. Its primitive translation length is
exactly $`L`$: the intersection of $`t_i\widehat M`$
with $`E`$ is $`O_E`$, so the rational oriented-axis
block argument makes every translation an integral
primary-positive norm-one $`E`$-unit, hence $`\beta^j`$.

At a finite component $`gK`$ the arithmetic group is
```math
 \Gamma_g=\{\gamma\in G(F):
       \gamma_\infty\in G_\infty^+,\qquad
       \gamma_f\in gKg^{-1}\}.
```
A component can contain several $`\gamma_i`$. No
equal-volume or distinct-component assumption is made.

## 2. Which packet cycles have the same geometric axis

Suppose two axis records coincide in $`X_K`$. Then some
primary time-preserving $`\gamma\in G(F)`$ maps the real
$`E`$-axis to itself and satisfies
```math
                          t_j^{-1}\gamma_f t_i\in K.
 \tag{MP3}
```
Preservation of the primary $`E`$-plane forces the
off-diagonal $`F`$-blocks between $`E`$ and $`A`$
to vanish: their primary real entries are zero, and that
embedding of $`F`$ is faithful. An oriented axis-preserver
is therefore $`m_b`$ on $`E`$ and $`m_a`$ on
$`A`$, with both norms one and primary $`b`$ positive.

Since $`t_i,t_j`$ act identically on $`E`$, MP3 forces
$`bO_E=O_E`$, so $`b=\beta^n`$. Its auxiliary condition
is $`a t_i t_j^{-1}\in K_A`$. Thus the two classes in
$`C_A`$ are equal. Conversely, equality of classes supplies
this rational axis-preserver.

A time-preserving reverser is the product of such a block
element with
```math
                       r=(-\iota_E)\perp\mathop{\mathrm{conjugation}}_A.
```
This rational map has determinant one and fixes $`M`$.
Its auxiliary action sends $`t_i`$ to $`t_i^{-1}`$.
Consequently MP3 holds for a reverser precisely when
```math
                             [t_j]=[t_i]^{-1}\quad\text{in }C_A.
 \tag{MP4}
```
The unoriented geometric axes are indexed by inversion orbits
in the actual norm-one class set, rather than an ordinary
ideal-class ratio.

For a fixed oriented class the residual rational auxiliary
rotations are exactly $`\mu(A)`$. The torus is abelian, so
their integrality condition is independent of $`t_i`$.
A reversal inside the same axis record occurs exactly when
its class is self-inverse, after a possible rational auxiliary
multiplier.

The disjoint union of all $`h_A`$ plain cyclic tubes, each
quotiented only by $`\beta^{\mathbb Z}`$, therefore has
generic degree at most $`2m_A`$ over its geometric image.
For a non-self-inverse pair there are two records, each with
rotational degree $`m_A`$. For a self-inverse class the
single record has full normalizer degree $`2m_A`$.
No extra factor $`h_A`$ occurs in this degree. The fiber
actions of rotations and reversal remain in the bundle;
their presence does not force a paired period to vanish.

## 3. Distinct short axes have disjoint radius-one tubes

Assume $`0<L\le1/10`$. Within one arithmetic component,
the pure translations associated with the $`\gamma_i`$
and their arithmetic translates have length $`L`$ and
zero rotational phase. The
[complex Jørgensen calculation QG4–QG6](quaternary-km-norm-and-volume.md#8-disjoint-tubes-for-these-pure-hyperbolics)
applies to any two such elements of the discrete group.
If their radius-one tubes overlap and their axes differ,
the operator-norm bound at an overlap point contradicts
Jørgensen's inequality. The one-common-endpoint case is
excluded by the same saved discreteness argument.

This calculation uses only the two pure translations, their
common length bound and discreteness; it does not require
both to be translates of one preselected element.
Axes in different adelic components are disjoint. Combining
this with MP3–MP4 gives
```math
 \text{geometric overlap multiplicity of all packet cyclic tubes}
                       \ \le 2m_A.
 \tag{MP5}
```

## 4. One probability density for all actual components

Use the [pulled-form Haar of JV](marked-spin-density.md#1-global-measures-and-the-principal-component).
At every finite component $`gK`$ the compact fiber has
measure $`\mathop{\mathrm{vol}}_G(K)`$ because $`G`$ is
unimodular. Its real compact fiber is $`c_G`$.
Rational central $`-1`$ belongs to $`gKg^{-1}`$
and identifies the two primary time components in the
full-domain presentation, so passing to the positive-domain
model introduces no new factor two.
Generic rational stabilizers on $`\mathbb H^3`$ are
trivial as in JV2.

If $`V_g`$ is the physical component volume and $`m_g`$
its full $`SO`$ probability mass, JV2 gives
```math
 \frac{m_g}{V_g}
     =\frac{c_G\,\mathop{\mathrm{vol}}_G(K)}{\tau(G)}
     =\frac1{\mathcal V_M}.
 \tag{MP6}
```
This is equality of densities, not equality of volumes or
masses. Thus the definition of $`\mathcal V_M`$ from the
principal component works for every component met by the
packet. The integral of a nonnegative descended bundle norm
over the physical disjoint union is $`\mathcal V_M`$
times its full probability integral.

## 5. The original compact frame on every packet cycle

Let $`h\in V_+`$ belong to the original AS cyclic source,
and let $`\omega=\Omega_+(h)\ne0`$. On the actual
probability Hilbert space, whose inner product is linear
in the first slot, put
```math
 \begin{gathered}
 \mathcal W=\mathop{\mathrm{span}}R(K)\omega,\qquad
 r=\dim\mathcal W\le r_+,
 \\ Sx=\int_K\langle x,R(k)\omega\rangle R(k)\omega\,dk,
 \qquad \|x\|_{\rm fr}^2=\langle S^{-1}x,x\rangle,\qquad
 e=\omega.
 \end{gathered}
```
Compact Haar has mass one. The
[exact compact frame QL6–QL9](quaternary-cyclic-orbit-collar.md#3-exact-compact-frame-normalization-on-the-realized-form-space)
gives
```math
 \|e\|_{\rm fr}^2=r,\qquad
 \|\boldsymbol\omega\|_{\rm prob}^2
                  =\|\omega\|_{\rm prob}^2=:N(h).
 \tag{MP7}
```
Here $`\boldsymbol\omega`$ evaluates all vectors of
$`\mathcal W`$ at each adelic point. At finite representative
$`g`$, its monodromy is the evaluation dual of
$`R(g^{-1}\gamma_f g)`$ for $`\gamma\in\Gamma_g`$.
This defines the same finite unitary bundle on all components.

On the cyclic tube at $`t_i`$, the $`\beta`$ holonomy
acts on $`e`$ by
```math
                  R(t_i^{-1}\beta_f t_i)=R(\beta_f).
```
It fixes $`e`$: $`\beta`$ fixes the literal
$`\Psi_+`$ and commutes with its modular orbit.
Thus $`e`$ is parallel, with squared frame norm $`r`$,
on every oriented cyclic tube. Its scalar pairing has period
```math
                      P_i(h)=\int_{\gamma_i}\omega.
 \tag{MP8}
```
These are periods on the plain cyclic records with their
parallel evaluation vector. They do not assert that
$`\omega`$ is a scalar invariant form on the full
$`K`$-quotient.

The values are independent of the chosen representative of
the torus class: $`K_A`$ fixes $`\Psi_+`$ and hence
its entire modular orbit, while a rational auxiliary torus
element fixes the real axis and its tangent. Rational
automorphy supplies the corresponding identification.
No new source type, compact orbit, scalar level or Rallis
form is introduced; in particular $`r`$ has no factor
$`h_A`$.

## 6. Summing the physical tube inequalities

On the $`i`$-th plain cyclic tube the closed scalar
one-form $`\eta_i=\boldsymbol\omega(e)`$ has period
$`P_i(h)`$. The physical closed-form inequality is
```math
 \|\eta_i\|_{\rm tube}^2\ge
        \frac{A_3(1)}{L}|P_i(h)|^2,\qquad
 A_3(1)=2\pi\log\cosh1.
```
Pointwise dual Cauchy gives
$`|\eta_i|^2\le r\|\boldsymbol\omega\|^2`$.
Sum over all packet records and use MP5–MP7:
```math
       \frac{A_3(1)}{rL}\sum_i|P_i(h)|^2
                   \le2m_A\mathcal V_M N(h).
 \tag{MP9}
```
Define $`P_{\rm av}(h)=h_A^{-1}\sum_iP_i(h)`$.
Finite Cauchy–Schwarz gives
$`\sum_i|P_i|^2\ge h_A|P_{\rm av}|^2`$.
If $`P_{\rm av}(h)=2`$, then
```math
 L\ge\frac{4h_AA_3(1)}{\nu_M r\mathcal V_M N(h)}
   \ge\frac{4h_AA_3(1)}{\nu_M r_+\mathcal V_M N(h)},
 \qquad \nu_M=2m_A.
 \tag{MP10}
```
Orientations and fiber evaluations need not agree on a
reversed geometric cycle. MP9 uses their actual complex
values and norms; it does not cancel them by replacing
the bundle pairing with a scalar invariant form.

## 7. The mean functional and its exact inverse energy

A finite auxiliary translate replaces $`P`$ by
$`P_t=A\cap t\widehat P`$. Every $`z\in P_t`$
satisfies $`N_{A/F}(z)\in4O_F`$ at all finite places.
For nonzero $`z`$ this norm is totally positive and
its trace is at least $`4d`$. The
[literal zero-branch coefficient AS6–AS8](maximal-order-auxiliary-source.md#3-literal-pullback-and-a-cyclic-period-two-source)
therefore gives, for every $`i`$,
```math
 T_i^*q_+=q,\qquad P_i(q_+)=2,\qquad
                   T_i f=f\otimes\Theta_{P,t_i}.
```
Here $`q_+=q_{\Psi_+}`$ is the original cyclic Riesz
vector and $`q=Q_\Phi`$ is the binary coefficient vector.
The translated coefficient module is canonically identified
with the original abstract modular type by the commuting
orthogonal action. Its theta components remain holomorphic,
and multiplication by a cusp form remains cuspidal.
No Poisson lower constant for their average is assumed.

Let $`\Theta_{\rm av}`$ be the probability auxiliary
torus packet theta. Give the real compact torus and
$`K_A`$ mass one. Each integral stabilizer is
$`\mu(A)`$, so
```math
 \mathop{\mathrm{vol}}[T_A]=h_A/m_A,\qquad
 \Theta_{{\rm av},0}
                   =\frac1{h_A}\sum_i\theta_{P_{t_i},0}.
```
The selected scalar component has constant term one.
For the full coefficient vector include probability
$`K_A`$-averaging. That averaging is redundant on
$`C_+`$, which $`K_A`$ fixes pointwise. If $`H`$
is the original normalized binary period vector, then
on the same physical source $`V_+`$,
```math
 \begin{gathered}
 Y_{\rm av}=P_{C_+}(H\otimes\Theta_{\rm av}),\qquad
 P_{\rm av}(h)=L\langle Y_{\rm av},h\rangle_{\rm phys},
 \\ \langle Y_{\rm av},q_+\rangle_{\rm phys}=2/L.
 \end{gathered}
 \tag{MP11}
```
Both the lift and the period functional are antilinear
in $`h`$.

Keep the original $`R_C`$ and
$`\kappa_+=2\pi^{d-1}a_+`$ of
[the one-period inverse](one-period-inverse-energy.md#1-the-actual-source-and-its-period-vector).
A vector in $`\ker R_C`$ has zero smooth form on every
actual component, hence all its $`P_i`$ vanish.
Thus $`Y_{\rm av}\perp\ker R_C`$, and MP11 shows it
is nonzero. The same kernel-aware optimization gives
```math
 \begin{gathered}
 D_{\rm av}=\langle R_C^\dagger Y_{\rm av},Y_{\rm av}\rangle>0,
 \\ \min_{P_{\rm av}(h)=2}N(h)
                  =\frac{4\kappa_+}{L^2D_{\rm av}},
 \\ D_{\rm av}
        =\langle\mathcal A^\dagger z_{\rm av},z_{\rm av}\rangle,
 \qquad z_{\rm av}=EJY_{\rm av}.
 \end{gathered}
 \tag{MP12}
```
Here $`J`$ is the conjugate-Hilbert-space isometry,
$`E`$ is normalized evaluation on its actual image,
and the unchanged scalar operator is
$`\mathcal A=E(JR_CJ^{-1})E^*`$.
The scalar vector is the unitary realization of the conjugate
of
```math
                         \frac{H(\Phi)\Theta_{{\rm av},0}}{\|\Phi\|}.
```
The physical scalar source measure, self-dual scales and
full target probability are unchanged. Any applicable
upper estimate for $`\mathcal A`$ therefore concerns the
same operator. The required lower inverse-energy bound now
concerns this actual averaged auxiliary theta product.

## 8. The normalized overlap still needed

Use the original positive constant
$`c_+=2^dD_F\sqrt{R_3}`$ and physical norm of $`q`$.
Define
```math
 \begin{gathered}
 \eta_{\rm av}
       =\frac{L^2\|q\|_{\rm phys}^2\|z_{\rm av}\|_{\rm phys}^2}{4c_+},
 \\ E_{{\rm av},\min}
       =\frac{4c_+}{L^2D_{\rm av}\|q\|_{\rm phys}^2}
       \le\frac{\|\mathcal A\|}{\eta_{\rm av}}.
 \end{gathered}
 \tag{MP13}
```
Indeed $`z_{\rm av}`$ belongs to the actual positive
range, and MP12 gives
$`D_{\rm av}\ge\|z_{\rm av}\|^2/\|\mathcal A\|`$.
This is exactly the
[normalized scalar-overlap comparison](one-period-inverse-energy.md#6-a-normalized-scalar-overlap-target)
for the new mean functional.

In the AS arithmetic comparison, MP10 permits the sufficient
energy target
```math
                   E_{{\rm av},\min}\le4^d h_A\exp(o(d))
```
along a hypothetical Salem sequence tending to one.
The energy normalization still uses $`c_+`$ and
$`\|q\|_{\rm phys}^2`$. Neither this estimate, a lower
bound for $`D_{\rm av}`$ or $`\eta_{\rm av}`$, nor a
quantitative class-number estimate is proved here.
The proved result is the exact packet gain with unchanged
rank and density. It does not establish a Salem gap or
construct cycles in all reciprocal signatures.

## Written-proof review

The complete MP1–MP12 argument was independently read by the
coordinating reviewer and the three-flow reviewer at scratch
SHA-256 `d5d17d476a927ddb4b430e259b0b761dfeac046451b34ff5f68ba05591a42b75`.
Their actual dependency reads included JV2, MO7–MO9,
QL6–QL14, the complex QG4–QG6 tube proof and AS6–AS10.
The explicit positive-domain quotient and original abstract
coefficient-type identification were checked.
MP13 is the displayed substitution in the reviewed OP
normalized-overlap identity; the three-flow reviewer also
checked that algebra directly. The author, coordinating reviewer
and three-flow reviewer then read the complete saved MP1–MP13
proof and passed the final review; the eight local dependency
targets and scoped Markdown checks were verified. No external
equidistribution, Eisenstein lower estimate or class-number lower
bound is imported.
There is no Lean verification or computational proof claim.
