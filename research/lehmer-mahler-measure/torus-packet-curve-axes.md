# The finite torus packet as marked curve axes

This continuation identifies the wide Salem torus packet on the
actual source-fixing ternary quotient. Its unoriented-axis fibers
are exactly the inversion pairs. Combining those fibers with the
[short-axis tube estimate](ternary-area-and-period-trace.md#6-the-period-trace-estimate-and-disjoint-sums)
gives a packet second-moment inequality with the actual curve
areas and first Sobolev norm retained. It does not bound that
curve norm by the ambient orthogonal Haar norm.

## 1. The finite data and the union of marked curves

Use the [primitive-period setup](primitive-ternary-period.md#1-the-arithmetic-group-and-the-exact-source):
$`E/F`$ is Salem quadratic, $`[F:\mathbb Q]=d\ge2`$, and
$`q_a=N_{E/F}(x)+au^2`$, with either the original
$`a=2-s`$ or $`a=1`$. Put
$`H=\mathrm{SO}(q_a)`$ over $`F`$ and
$`T=R^1_{E/F}\mathbb G_m`$, embedded by
$`t\mapsto m_t\oplus1`$. Let $`H(F)^+`$ denote the
elements in the primary real identity component. At every
other real place $`H`$ is compact and connected.

Fix the [exact scalar theta source](positive-auxiliary-theta-contraction.md#5-the-adjoint-source-and-exact-cartan-observable)
$`\mathcal J_Af`$, with $`f`$ invariant under
$`O(A_E)`$. Let $`K_H\subset H(\mathbb A_{F,f})`$
be the intersection of the integral trace-lattice stabilizer
with the finite source-fixing subgroup. The invariant
[holomorphic source](positive-auxiliary-holomorphic-source.md)
has the same finite invariance used here. Then

```math
 \begin{aligned}
 K_T&=T(\mathbb A_{F,f})\cap K_H
 \\&=\{t\in(\mathcal O_E\otimes\widehat{\mathbb Z})^\times:
                                      N_{E/F}(t)=1\}.
 \end{aligned}
 \tag{AP1}
```

Multiplication by $`t`$ preserves the direct-sum lattice
if and only if its $`E`$ part is an integral unit at every
finite place. Such an element acts on the $`E`$ discriminant
module and trivially on the auxiliary module. It therefore
fixes $`f`$ and the auxiliary source. The source condition
does not shrink this torus compact.

By [OP6](primitive-ternary-period.md#5-the-explicit-reversal-and-its-sign),
$`j=(-\epsilon\iota)\oplus(-1)`$ belongs to $`H(F)^+`$
and its finite component belongs to $`K_H`$, where
$`\epsilon=\mathop{\mathrm{sign}}(a_{\mathrm{primary}})`$.
It normalizes $`T`$ by inversion. The scalar
$`-1\in T(F)\cap K_T`$ reverses the primary sign.
Thus the [wide packet](torus-packet-period.md#1-scope-and-the-classical-seesaw-dependency)
can equally be written

```math
 C_T=T(F)\backslash T(\mathbb A_{F,f})/K_T
     =T(F)^+\backslash T(\mathbb A_{F,f})/K_T,
 \qquad h_T=|C_T|.
 \tag{AP2}
```

This is equality of the induced equivalence relations:
one may change a negative-primary rational multiplier by
$`-1`$ and absorb the extra factor in $`K_T`$.

Use the marked adelic union

```math
 Y=H(F)^+\backslash
       \bigl(H(F_\infty)^0\times H(\mathbb A_{F,f})\bigr)
                                  /(K_\infty\times K_H).
```

At the primary place $`K_\infty`$ is $`\mathrm{SO}(2)`$;
at every other real place it is the entire compact factor.
The components are compact arithmetic Fuchsian orbifolds
with curvature-minus-one area. Denote the finitely many
components meeting $`C_T`$ by $`Y_j`$. Their areas and
adelic probability masses need not be equal.

If $`c`$ is represented by $`a_c\in T(\mathbb A_{F,f})`$,
its packet curve is the image of $`(a_t,a_c)`$ for
$`t\in\mathbb R`$, where $`a_t`$ is the primary axis
translation and the other infinite coordinates are one.
Changing $`a_c`$ within its class translates the parameter
and applies compact infinite factors.

## 2. The primitive length on every packet component

The oriented axis stabilizer over $`F`$ consists of
$`m_z\oplus1`$ with $`z\in T(F)^+`$, by the
[faithful-primary centralizer calculation](primitive-ternary-period.md#4-the-entire-oriented-axis-stabilizer).
To stabilize the finite point $`a_cK_H`$ it must satisfy

```math
                 a_c^{-1}za_c=z\in K_H\cap T=K_T.
```

Thus $`z`$ is an integral norm-one unit with positive
primary value. Conversely every such unit belongs to
the stabilizer. On every packet component,

```math
       \text{primitive oriented period}=L_*=\log\beta.
 \tag{AP3}
```

This proof does not require a principal ideal representative.
No source-level power or packet-class factor enters the
primitive length.

## 3. The exact unoriented-axis fibers

The rational primary axis normalizer is

```math
            N_H(T)(F)^+=T(F)^+\rtimes\langle j\rangle.
 \tag{AP4}
```

An oriented-axis preserver commutes with
$`m_\beta\oplus1`$ at the primary embedding and hence
over $`F`$. OP's commutant calculation gives $`T`$.
An axis reverser, multiplied by $`j`$, preserves
orientation. This proves AP4 with the actual primary
sign convention.

Two representatives $`a_c,a_e`$ define equivalent
unoriented axes in $`Y`$ precisely when some
$`\gamma\in H(F)^+`$ sends their lifted primary axes
to one another and

```math
                    \gamma a_cK_H=a_eK_H.
```

By AP4, either $`\gamma=t`$ or $`\gamma=tj`$,
with $`t\in T(F)^+`$. In the first case the finite
condition is
$`a_e^{-1}ta_c\in K_H\cap T=K_T`$, so $`e=c`$
in $`C_T`$. In the second, use
$`ja_c=a_c^{-1}j`$ and $`j\in K_H`$.
The condition becomes $`a_e^{-1}ta_c^{-1}\in K_T`$,
so $`e=c^{-1}`$. Both converses follow from AP2
by choosing the rational multiplier positive at the
primary place. Consequently

```math
 C_T/(c\sim c^{-1})
       \ \longleftrightarrow
       \{\text{unoriented marked axes of the packet}\}.
 \tag{AP5}
```

Equivalence here is deck-equivalence of lifted axes
with their finite components, not accidental intersection
of their images. In the short-length range, OT's tubes
also distinguish them as embedded orbifold tubes.

The axis of $`c`$ has a reversal in its component
stabilizer if and only if $`c=c^{-1}`$. Indeed a
reversal has the form $`tj`$, and its finite stabilizer
condition is $`ta_c^{-2}\in K_T`$, equivalent to
$`c^2=1`$. When this holds, AP3 gives the primitive
translation $`\beta`$, and adjoining a reversal makes
the normalizer infinite dihedral. Otherwise the
normalizer is cyclic. The principal axis always has
the OP reversal; this is not asserted for every
individual packet axis.

For a scalar function $`G`$ on the marked union,
the oriented probability periods satisfy

```math
                       \mu_c(G)=\mu_{c^{-1}}(G).
 \tag{AP6}
```

The corresponding axes differ only by a parameter
translation and reversal. Because $`K_H`$ fixes the
finite source, this identification carries no additional
character factor.

## 4. The packet trace inequality with exact multiplicities

Assume $`L_*\le1/10`$ and $`G`$ is smooth on the
relevant $`Y_j`$. By
[OT4--OT8](ternary-area-and-period-trace.md#5-a-short-axis-tube-at-the-actual-marked-level),
the radius-one tubes of distinct axes in AP5 are disjoint
within each component.

For an inversion orbit $`\{c,c^{-1}\}`$, let $`m_i`$
be its size. Let $`e_i`$ be the degree of the cyclic
cylinder over the actual tube: it is two when the axis
has a reversal and one otherwise. Section 3 gives

```math
                             m_i e_i=2.
 \tag{AP7}
```

A two-element inversion orbit has no reversal; a
one-element orbit has one. Apply OT6 on the cyclic
cylinder, then sum over all classes and disjoint tubes:

```math
 \sum_{c\in C_T}L_*|\mu_c(G)|^2
       \le2\sum_j\int_{Y_j}
                          (|G|^2+|\nabla G|^2)\,dA.
 \tag{AP8}
```

Thus separately bounding the class fibers and the
orbifold cylinder cover does not introduce an extra
factor two. Put $`V_{\mathrm{curve}}=\sum_j
\mathop{\mathrm{area}}(Y_j)`$ and define

```math
 \|G\|_{H^1,\mathrm{curve\ probability}}^2
   =V_{\mathrm{curve}}^{-1}
       \sum_j\int_{Y_j}(|G|^2+|\nabla G|^2)\,dA.
```

Equivalently,

```math
 \frac1{h_T}\sum_c|\mu_c(G)|^2
  \le\frac{2V_{\mathrm{curve}}}{h_TL_*}
               \|G\|_{H^1,\mathrm{curve\ probability}}^2.
 \tag{AP9}
```

All source-level indices and component-area proportions
remain in $`V_{\mathrm{curve}}`$ and this explicitly
weighted norm. No equal-component-area assertion is used.

## 5. The exact observable and the remaining curve norm

For $`G=\mathcal B_C(\mathcal J_Af)`$, finite torus
translation by $`a_c`$ acts only on the $`E`$ factor.
The auxiliary theta factor is unchanged. The pointwise
[AC12 identity](positive-auxiliary-theta-contraction.md#5-the-adjoint-source-and-exact-cartan-observable)
therefore holds on every packet axis with its transported
finite data. Its period is the corresponding original
$`E`$-torus probability period. In degree $`2d\ge10`$,
the [canonical GN extension](slow-theta-norm.md#5-the-uniform-slow-projection-bound)
of the slow shell projection uses

```math
                    f=\frac{\sqrt{2\pi}}{2\omega}Q_d;
```

the scalar is real and the theta lift is antilinear.

Thus AP9 gives a curve-packet second moment for this
exact observable. To deduce the quantitatively required
[TC11 estimate](torus-packet-period.md#5-a-remaining-packet-estimate-and-its-exact-consequence),
one still needs control of

```math
 \frac{V_{\mathrm{curve}}\,
       \|\mathcal B_C(\mathcal J_Af)\|
                       _{H^1,\mathrm{curve\ probability}}^2}
      {\|\mathcal B_Ef\|_{\mathrm{Haar\ }E\mathrm{\ probability}}^2}.
 \tag{AP10}
```

Consider this quotient when its denominator is nonzero.
In the degree-at-least-ten GN scope,
[GN4](slow-theta-norm.md#2-the-doubled-kernel-is-the-same-on-every-component)
gives equal probability norms on all relevant $`E`$
genus components. A zero denominator on the chosen
component therefore makes $`\mathcal B_Ef`$ zero on
every such component; AC then makes all packet periods
zero.

The [ambient mean and norm bound](exact-auxiliary-ambient-mean.md)
does not control AP10. Nor can the marked component
areas be replaced by PV's maximal-order area without
their comparison indices. This identifies the remaining
curve norm with all these factors retained.

An [anisotropic doubling continuation](anisotropic-ternary-doubling.md)
now expresses the full special-orthogonal probability
kernel as one half of a genus-two Eisenstein value at
zero. Positivity bounds the packet-component sum by
the full marked sum, with its actual finite-level
volume retained. This leaves a specified central-value
quadratic form and volume estimate to control.

The scope is Salem and the actual $`F`$-rational
ternary quotient with source-fixing finite data.
No higher-rank tube theorem, all-signature geodesic
reduction or Mahler gap follows.

## Written-proof review

The coordinating and three-flow researchers independently
read the complete actual AP1--AP10 scratch. Both mathematical
reviews passed, including the GN4 denominator-zero
clarification. Their dependency checks included the saved
OP and OT proofs, TC's wide packet, AC10--AC12 finite
descent and GN4. No new external theorem is used.

Both researchers then read the complete saved proof and
all three navigation changes, checked the local dependency
anchors, and passed the final saved-file reviews.
No numerical tests or Lean verification are claimed.
