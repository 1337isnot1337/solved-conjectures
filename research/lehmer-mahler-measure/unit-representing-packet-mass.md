# The weighted mass of records representing a common unit

**Reviewed supporting argument, 2026-12-01.** The
[unit case of ER5](explicit-returns-of-the-principal-salem-axis.md#an-arithmetic-upper-radius-for-any-individual-record)
gives the principal return bound on every joint record whose two
lattices represent the same totally positive unit. This note identifies
that sector exactly and bounds its actual packet probability. It also
uses the existing mean/centered estimates to bound the synthesis
restricted to this sector. No lower bound for the full covariance
is asserted.

## 1. The actual packet and the binary unit classes

Let $`F`$ be totally real of degree $`d`$, $`E/F`$ the Salem
quadratic extension, and $`B/F`$ a totally definite quaternion
algebra with a chosen maximal order.
Use the [joint packet JP1–JP4](joint-binary-quaternion-packet.md#1-the-binary-class-set-and-its-coefficient-line).
Write $`h=|C_E|`$, and let $`M_i`$ be the proper genus classes of
the maximal quaternion norm lattice, with

```math
\begin{gathered}
 I_a=E\cap a\widehat O_E,\qquad M_i=B\cap h_i\widehat O_B,
\\ w_i=|\mathop{\mathrm{Aut}}^+(M_i,N_B)|,\qquad
 \nu_{a,i}=\frac1{h m_H w_i},\qquad m_H=\sum_iw_i^{-1}.
\end{gathered}
\tag{US1}
```

These are the unscaled marked lattices. The auxiliary Schwartz
support is $`2M_i`$, but the unit representation in ER5 is in
$`M_i`$. Both marked lattices have norm ideal $`O_F`$. Put

```math
\begin{gathered}
 U_F^+=O_F^{\times,+},\qquad U=U_F^+\cap N_{E/F}(E^\times),
\\ U_E=U_F^+\cap N_{E/F}(O_E^\times),\qquad
 g_U=[U:(O_F^\times)^2]\le2^{d-1}.
\end{gathered}
\tag{US2}
```

The inequality follows from Dirichlet's unit theorem. All unit
groups being indexed below contain $`(O_F^\times)^2`$.

The binary classes representing a totally positive unit are the
image of an injective homomorphism

```math
 U/U_E\longrightarrow C_E,\qquad \varepsilon\longmapsto a_\varepsilon.
 \tag{US3}
```

Choose $`x\in E^\times`$ with $`Nx=\varepsilon`$. At each finite
place choose $`u_v\in O_{E,v}^\times`$ of norm $`\varepsilon`$.
At a nonsplit place $`x`$ itself is a unit; at a split place use
$`(\varepsilon,1)`$. Choose $`u_v=x`$ almost everywhere. Then
$`a_\varepsilon=x\widehat u^{-1}`$ has norm one and its lattice is
$`xO_E`$. Changing choices changes its representative only by
$`T_E(F)`$ and $`K_T`$.

Conversely, if $`x\in I_a`$ and $`Nx\in U_F^+`$, write
$`x=a_vz_v`$ locally. The integral element $`z_v`$ has unit norm,
so it is a unit even in the split algebra. Thus $`I_a=xO_E`$.
Two such lattices have the same norm-one torus class precisely
when their norm units differ by $`U_E`$: the rational norm-one
multiplier accounts for torus equivalence and the remaining
multiplier is an $`O_E`$-unit. Consequently the represented
positive units in class $`a_\varepsilon`$ are exactly
$`\varepsilon U_E`$.

This is the positive-unit part of the kernel of the map to the
ordinary ideal class group. It need not be the single principal
**torus** class. The positive-domain identification by $`-1`$ in
JP introduces no further factor two.

There is also a degree-independent bound on the positive unit
norm image:

```math
 g_E=[U_E:(O_F^\times)^2]\le2.
 \tag{US3a}
```

For an $`O_E`$-unit $`u`$ with totally positive norm,
$`u/\bar u`$ is a primary-positive norm-one unit, hence
$`\beta^n`$ by JP2. The parity of $`n`$ depends only on
$`Nu`$ modulo $`(O_F^\times)^2`$: changing $`u`$ by a
norm-one unit changes $`u/\bar u`$ by that unit's square,
and multiplying by an $`F`$-unit changes no ratio. If $`n`$
is even, $`u/\beta^{n/2}`$ is fixed by conjugation and is
an $`O_F`$-unit. Its square is $`Nu`$. The parity map is
therefore injective, proving US3a. The positivity of the norm
is essential to exclude the negative-primary relative unit.

## 2. Quaternion types and unit-scaled order lattices

Let $`\mathscr T_B`$ be the conjugacy classes of maximal orders in
$`B`$. For a representative $`R`$, set

```math
\begin{gathered}
 a_R=|R^1|,\qquad P_R=|N_{B^\times}(R)/F^\times|,
\\ W_R=|R^\times/O_F^\times|,\qquad U_R=N_B(R^\times)\subset U_F^+.
\end{gathered}
\tag{US4}
```

The finite group orders here are unrelated to the binary packet
size. The proper norm-isometry group of the order satisfies

```math
 |\mathop{\mathrm{Aut}}^+(R,N_B)|=a_RP_R,\qquad a_R\ge2.
 \tag{US5}
```

Its orbit of $`1`$ is $`R^1`$, since left multiplication by a
norm-one unit is a proper isometry. Its stabilizer of $`1`$ is
the group of inner conjugations normalizing $`R`$, modulo
$`F^\times`$. This uses the usual expression
$`z\mapsto\alpha z\beta^{-1}`$, $`N\alpha=N\beta`$, for proper
quaternion norm-isometries; fixing $`1`$ makes it conjugation.

Every proper genus lattice $`M`$ representing a positive unit
$`\varepsilon`$ is properly isometric to $`(R,\varepsilon N_B)`$
for a maximal order $`R`$. For $`b\in M`$ of norm
$`\varepsilon`$, put $`R=b^{-1}M`$. Locally write
$`M=\alpha O_B\beta^{-1}`$ with $`N\alpha=N\beta`$. Then
$`b=\alpha u\beta^{-1}`$ for an order unit $`u`$, and
$`b^{-1}M=\beta O_B\beta^{-1}`$. Hence $`R`$ is a global maximal
order; multiplication by $`b`$ identifies its scaled norm with
$`M`$.

Conversely every $`(R,\varepsilon N_B)`$, $`\varepsilon\in U_F^+`$,
occurs in this proper genus. Hasse–Schilling–Maass supplies
$`b\in B^\times`$ of norm $`\varepsilon`$, and $`bR`$ is the
required rational lattice. Locally, a unit of $`R`$ of norm
$`\varepsilon`$ gives a proper isometry between $`bR`$ and $`R`$.
The norm maps on units of maximal quaternion orders are onto the
local units, including dyadic division places. Conjugating
automorphisms by multiplication by $`b`$ preserves their orders,
so every such class has weight $`1/(a_RP_R)`$.

Scaled lattices from a fixed type coincide precisely when the
ratio of the scalars belongs to $`U_R`$; scaled lattices from
different order types never coincide. Transfer a proper isometry
to a similitude $`f:R\to R'`$. Its multiplier is a unit, so
$`f(1)\in R'^\times`$. Left multiplication by $`f(1)^{-1}`$ turns
it into a norm-isometry fixing $`1`$, hence an inner conjugation.
This proves the type assertion and the necessity of membership
in $`U_R`$ when $`R'=R`$. Unit multiplication proves sufficiency.

These descriptions agree with
[Kirschmer–Nebe, Sections 3–4](https://www.math.rwth-aachen.de/~Markus.Kirschmer/papers/quaternary.pdf).
No quaternion ideal class is substituted for a proper quadratic
lattice class.

## 3. Exact probability and the common auxiliary fraction

Let $`\mathscr S_\times`$ be the joint records whose two lattices
represent the same positive unit. For each fixed order type,
map $`\varepsilon\in U`$ to

```math
 \bigl(a_\varepsilon,[(R,\varepsilon N_B)]^+\bigr).
```

Sections 1–2 show that its kernel is $`U_E\cap U_R`$, that it
exhausts the sector, and that different types give disjoint
sets of records. The exact US1 probability is therefore

```math
 p_\times
 =\frac1{h m_H}\sum_{[R]\in\mathscr T_B}
       \frac{[U:U_E\cap U_R]}{a_RP_R}.
 \tag{US6}
```

This counts records, not individual unit representations. It
retains both the binary principal-ideal ambiguity and the norm
images of quaternion order units. Reversal in JP preserves
this subset and its weights.

Let $`A\subset C_E`$ be the image of US3 and put $`k=|A|=[U:U_E]`$.
For a fixed binary class $`a_\varepsilon`$, the eligible
quaternion classes of type $`R`$ have scalars in
$`\varepsilon U_E/U_R`$. Their number is
$`[U_E:U_E\cap U_R]`$, independently of $`\varepsilon`$. Thus
every class in $`A`$ has the same auxiliary probability

```math
 p_*=\frac1{m_H}\sum_{[R]\in\mathscr T_B}
      \frac{[U_E:U_E\cap U_R]}{a_RP_R},\qquad
 p_\times=\frac{k}{h}p_*,\qquad p_*\le h p_\times.
 \tag{US7}
```

All other binary classes have zero eligible auxiliary probability.

## 4. The type-normalizer mass removes the ordinary class number

Write $`s_B=|S_B|`$ and $`\Delta_B=\prod_{v\in S_B}(q_v-1)`$.
The exact identity needed is

```math
 \sum_{[R]\in\mathscr T_B}\frac1{P_R}
 =\frac{\mathop{\mathrm{Mass}}(\mathop{\mathrm{Cls}}O_B)}{2^{s_B}h_F}
 =2^{1-d-s_B}|\zeta_F(-1)|\Delta_B.
 \tag{US8}
```

For the first equality, let $`\widehat N`$ normalize
$`\widehat O_B`$. The finite abelian group
$`\Omega=\widehat N/(F^\times\widehat O_B^\times)`$ has order
$`2^{s_B}h_F`$. At a split place the normalizer is
$`F_v^\times O_{B,v}^\times`$. At a division place it is
$`B_v^\times`$, and quotienting by central valuations leaves
one factor of order two. The remaining central ideal quotient
is the ordinary class group of $`F`$.

Right multiplication by $`\Omega`$ on the right ideal class
set has the order types as its orbits. At a class with left
order $`R`$, its stabilizer is
$`N_{B^\times}(R)/(F^\times R^\times)`$, of size $`P_R/W_R`$.
The orbit has $`2^{s_B}h_FW_R/P_R`$ classes, each contributing
$`1/W_R`$ to the ideal mass. This proves the first equality.
The second is Eichler's mass formula, with the exact weights
of [Kirschmer–Nebe, Theorem 5.1 and Section 6](https://www.math.rwth-aachen.de/~Markus.Kirschmer/papers/quaternary.pdf).

Combining US5–US8 with the
[proper genus mass QM1–QM2](quaternion-auxiliary-rallis-interface.md#14-exact-mass-of-the-proper-quaternion-genus)
gives

```math
\begin{aligned}
 p_\times
 &\le\frac{g_U\,2^{d-1}}{h|\zeta_F(-1)|\Delta_B}
\\ &=\frac{g_U(4\pi^2)^d}
 {2hD_F^{3/2}R_B\zeta_F(2)\prod_{v\in S_B}(1-q_v^{-1})}
\\ &\le\frac{(8\pi^2)^d}
 {4hD_F^{3/2}R_B\zeta_F(2)\prod_{v\in S_B}(1-q_v^{-1})}.
\end{aligned}
\tag{US9}
```

Here $`R_B=\prod_{v\in S_B}q_v`$. No asymptotic estimate for
$`h_F`$ is used and $`R_B`$ is not replaced by a subexponential
quantity. For $`p_*`$, the first two lines hold without $`h`$
and with $`g_U`$ replaced by $`g_E`$. By US3a, each binary
unit class uses at most two unit-scaled classes of any fixed
quaternion order type. In particular,

```math
 p_*\le\frac{(4\pi^2)^d}
 {D_F^{3/2}R_B\zeta_F(2)\prod_{v\in S_B}(1-q_v^{-1})}.
 \tag{US10}
```

## 5. Exponentially small probability in the existing families

For the finite-split source the last product is empty. For
the fixed rational quaternion source the saved small-prime
argument gives $`s_B=o(d)`$, so its reciprocal is at most
$`2^{s_B}=\exp(o(d))`$. The same conclusion holds for the
other source choices with $`s_B=o(d)`$. Since
$`R_B\ge1`$ and $`\zeta_F(2)\ge1`$,

```math
 \begin{aligned}
 h p_\times&\le\frac14
 \left(\frac{8\pi^2}{D_F^{3/(2d)}}\right)^d\exp(o(d)),
 \\ p_*&\le
 \left(\frac{4\pi^2}{D_F^{3/(2d)}}\right)^d\exp(o(d)).
 \end{aligned}
 \tag{US11}
```

The [existing discriminant bound](all-binary-genus-covariance.md#5-the-quantitative-centered-bound)
$`D_F\ge58.6^d e^{-70}`$ implies, for all sufficiently large
degrees in these bounded Salem families,

```math
 p_\times\le5^{-d}/h,\qquad p_*\le11^{-d}.
 \tag{US12}
```

Indeed, eventually $`D_F^{1/d}\ge58`$, and
$`8\pi^2/58^{3/2}<1/5`$ because
$`40\pi^2<400<58^{3/2}`$. Also
$`44\pi^2<440<58^{3/2}`$, since $`58^3=195112>193600=440^2`$.
The strict margins absorb the subexponential factors. Thus the common-unit part of ER5 cannot
cover a fixed positive fraction of the packet probability.
The nonunit part of ER5 still supplies returns on all records;
their first exponents are not estimated here.

## 6. Truncated mean and full synthesis keep different Grams

Use the [actual tensor domain and its auxiliary mean](all-binary-genus-covariance.md#4-the-full-tensor-domain-and-its-centered-part),
with binary probability $`1/h`$ and auxiliary probability
$`\pi_i=1/(m_Hw_i)`$. Let $`J`$ take the auxiliary mean, let
$`P_\times`$ be coordinate projection to the sector, and let
$`P_A`$ be coordinate projection to $`A`$ in the binary domain.
The joint source phases may be absorbed in the fixed unitary
coordinates of AC; none is changed in this calculation.

By US7, the diagonal operator $`JP_\times J^*`$ is exactly
$`p_*P_A`$. For the truncated **mean part** one therefore has

```math
\begin{aligned}
 (T_{\rm m}JP_\times)(T_{\rm m}JP_\times)^*
 &=p_*T_{\rm m}P_AT_{\rm m}^*
 \preceq p_*T_{\rm m}T_{\rm m}^*,
\\ (T_{\rm m}J(I-P_\times))(T_{\rm m}J(I-P_\times))^*
 &=T_{\rm m}(I-p_*P_A)T_{\rm m}^*
 \succeq(1-p_*)T_{\rm m}T_{\rm m}^*.
\end{aligned}
\tag{US13}
```

When $`P_A=I`$, the complement equals
$`(1-p_*)T_{\rm m}T_{\rm m}^*`$; US13 gives the formula for general
$`P_A`$.

Put $`P_0=I-J^*J`$, so
$`\mathcal T=T_{\rm m}J+T_{\rm c}P_0`$. Restriction by
$`P_\times`$ destroys the orthogonality of these two input
pieces. Retaining their cross terms through the norm triangle
inequality gives

```math
\begin{gathered}
 \Lambda_\times=hL\|\mathcal T P_\times\|^2,\qquad
 m_{\rm gen}=hL\|T_{\rm m}\|^2,\qquad
 \Lambda_{\rm c}=hL\|T_{\rm c}\|^2,
\\ \sqrt{\Lambda_\times}
 \le\sqrt{p_*m_{\rm gen}}+\sqrt{\Lambda_{\rm c}}.
\end{gathered}
\tag{US14}
```

For the even-degree finite-split quaternion source,
[MC1 and MC8](discriminant-decay-of-the-full-multiplication-packet.md)
and US10 give the explicit bound

```math
\begin{aligned}
 \sqrt{\Lambda_\times}\le{}&
 \frac{(4\pi^2C_B)^{d/2}}{D_F^{5/4}}
\\ &+(40\pi)^{d/2}D_F^{-5/4+\epsilon/2}
 \max\{D_F^{-1/2},\,2(9/80)^d\}^{1/2}
 \exp(o_{B,\epsilon}(d)).
\end{aligned}
\tag{US15}
```

Here $`C_B`$ is the MC1 constant for the fixed upper bound on
Salem measure. Thus, for every fixed $`\epsilon>0`$,

```math
 \Lambda_\times\le C_{B,\epsilon}^{\,d}D_F^{-5/2+\epsilon}
 \quad\text{for all sufficiently large }d.
 \tag{US16}
```

The permitted DF retuning is covered by the same upper bound;
its sharper centered estimate can also be inserted in US14.
No lower comparison with the full $`\Lambda`$ follows from
US16 alone. Nor does a small packet probability by itself
bound arbitrary concentrated coefficients: the full-sector
estimate uses the actual centered estimate as well as the
mean calculation.

For completeness, a prescribed flat unit-modulus packet
coefficient $`u`$ satisfies
$`\|P_\times u\|^2=p_\times`$ and
$`hL\|\mathcal T P_\times u\|^2\le
p_\times hL\|\mathcal T\|^2`$ directly. This includes each
binary character with constant auxiliary coefficient and
retains its finite phases.

## Source and written-proof scope

The author reopened JP1–JP4, the proper-genus conventions
and QM1–QM2, ER5, the actual tensor probability norm, and
MC1/MC8. The primary Kirschmer–Nebe PDF was read through
Sections 3–6: the quaternion isometry and normal-lattice
arguments, the unit-scaling classification, the stated
Eichler mass formula, the normalizer indices, and the
displayed proof of Theorem 6.4. The external Eichler and
Hasse–Schilling–Maass theorem proofs are not freshly audited
here. Their established statements are inputs; the sector
identification and finite orbit count are written out.

The author read the entire saved proof. An independent reader
checked the complete US1–US16 proof at SHA-256
664dc38e5ef79b3d79765921232f45d0dcef9f7d65382ab8abe39f2a0b70806a,
reopening the actual JP, QM, ER5, AC and MC interfaces and
Kirschmer–Nebe Sections 3–6, including Proposition 3.7 and the
displayed proof of Theorem 6.4. That review passed the norm-unit
quotient, the bound $`g_E\le2`$, the proper scaled-order and
normalizer weights, and the covariance estimates with their
retained cross terms. The sentence following US13 was then
clarified to state a sufficient condition for its scalar fraction,
without asserting necessity for degenerate images; no formula
changed. No Mahler gap, inverse-weighted covariance lower bound or
new standalone mass formula is claimed.
