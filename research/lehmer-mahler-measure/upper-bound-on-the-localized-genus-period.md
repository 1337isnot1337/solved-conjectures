# An upper bound for the localized genus period

Retain the even-degree, finite-split quaternion construction, its
specified unit/sign determinant fiber, and the adjacent angular
character of the [positive one-branch period](positive-period-on-one-archimedean-branch.md).
The whole branch period has the upper bound

```math
 P_U\le \frac{D_F^\varepsilon}{L}
        \exp\bigl(C\varepsilon d+o_\varepsilon(d)\bigr)
 \qquad(\varepsilon>0).
```

This is uniform in the smaller finite subgroup defining the branch.
It is an upper bound for an Eisenstein period, not for the norm of
the binary-times-genus product. All asymptotics concern the same
bounded-Mahler Salem family; the near-one family is sufficient.

Write

```math
 d=[F:\mathbb Q],\quad D=D_F,\quad
 R=N_{F/\mathbb Q}\mathfrak d_{E/F},\quad h=h_T,\quad
 L=\log\beta,
```

where $`\beta`$ is the primitive positive norm-one unit. It still
generates $`E`$ and has degree $`2d`$: the original Salem generator
is a power of $`\beta`$, so
$`E\subseteq\mathbb Q(\beta)\subseteq E`$. Choose the actual
embedding and real translate using

```math
 \theta=\beta-\beta^{-1},\qquad \tau=\theta^2\in O_F,\qquad
 T_0=|N_{F/\mathbb Q}\tau|,\qquad
 \mathcal R=O_F+4O_F\theta.
```

The norm $`T_0`$ is distinct from the relative discriminant $`R`$.
[RC1–3](relative-lvalue-damping.md), applied to the minimal polynomial
$`P_\beta`$ and $`X^2-1`$, give

```math
 T_0=|P_\beta(1)P_\beta(-1)|=\exp(o(d)),\qquad R\le T_0.
 \tag{PU1}
```

The choice of $`\theta`$ specifies HZ's permitted integral basis and
its corresponding $`M_\infty`$. It changes neither the automorphic
source nor its norm. The period here uses this specified embedding
and translation; periods for arbitrary generator embeddings are not
asserted to be equal.

## 1. Exactly which finite characters can contribute

Locally write $`R_m=O+\varpi^m O_E`$. For every unitary character
$`\Lambda`$ trivial on $`F_v^\times`$,
[TP1](norm-one-toric-lower-bound.md#3-positivity-for-the-literal-local-order-test)
gives

```math
 I_m(\Lambda)=\sum_{j=0}^{m-1}q^{-2j}
       \int_{R_{m-j}^\times}\Lambda(u)\,d^\times u
       +q^{-2m}I_0(\Lambda).
```

Every unit group in the sum contains $`R_m^\times`$. Thus the
integral vanishes if $`\Lambda`$ is nontrivial on that group.
Conversely, if it is trivial there, the term $`j=0`$ is positive
when $`m>0`$. For $`m=0`$ the character is unramified and
$`I_0=\mu_E L_v(1,\Lambda)>0`$. Therefore

```math
 I_m(\Lambda)>0\quad\Longleftrightarrow\quad
                    \Lambda|_{R_m^\times}=1.
 \tag{PU2}
```

The original $`\lambda`$ is unramified at all finite places.
Hence a contributing Fourier twist $`\chi`$ on $`G/jA_U`$ must
be trivial on $`\widehat{\mathcal R}^{\,\times}`$. It is trivial
on connected infinity and on base ideles, and may have either
primary sign parity. All the contributing terms are nonnegative by
the one-branch projection.

Put
$`h_{\rm proj}=|\mathrm{Cl}(E)/\mathrm{im}\,\mathrm{Cl}(F)|`$ and
$`J_{\mathcal R}=[\widehat O_E^\times:\widehat{\mathcal R}^{\,\times}]`$.
The number of possibly contributing twists is at most

```math
                       2h_{\rm proj}J_{\mathcal R}.
 \tag{PU3}
```

Indeed the idele quotient by $`E^\times`$, base ideles, connected
infinity and $`\widehat{\mathcal R}^{\,\times}`$ maps to the
ordinary relative class quotient. Its kernel is an image of the
finite unit quotient times the archimedean component quotient.
The two real places of $`E`$ give four signs; quotienting by the
diagonal base sign leaves at most two. The complex factors are
connected. Global units can only reduce this number. The count is
on the projective quotient itself, without repeating restrictions
of its characters to the norm-one subgroup.

## 2. The order index and all contributing conductors

For $`m\ge1`$, direct counting of units modulo $`\varpi^mO_E`$
and of the image of $`O^\times`$ gives

```math
 [O_E^\times:R_m^\times]=
 \begin{cases}
 q^m(1-q^{-1}),& E_v\text{ split},
 \\q^m(1+q^{-1}),& E_v/F_v\text{ unramified quadratic},
 \\q^m,&E_v/F_v\text{ ramified quadratic}.
 \end{cases}
```

These formulas include residue characteristic two. The index is one
at $`m=0`$. The exact order index in
[HZ15](holomorphic-toric-genus-coefficient.md#8-global-matching-and-cancellation-of-the-order-index)
therefore gives

```math
 A_{\mathcal R}:=\prod_vq_v^{m_v}
   =N[O_E:\mathcal R]=8^d\sqrt{T_0/R},\qquad
 J_{\mathcal R}\le A_{\mathcal R}
                       \prod_{m_v>0}(1+q_v^{-1}).
 \tag{PU4}
```

The set $`S_{\mathcal R}=\{v:m_v>0\}`$ is contained in the
places over two and those dividing $`\tau`$. The first set has
$`o(d)`$ elements by LF6. The second has at most
$`\log(T_0)/\log2=o(d)`$ elements. Consequently

```math
 |S_{\mathcal R}|=o(d),\qquad
 J_{\mathcal R}\le8^d\sqrt{T_0/R}\exp(o(d)).
 \tag{PU5}
```

Every character counted in PU3 is trivial on
$`1+\varpi^{m_v}O_{E_v}`$. Since $`\lambda`$ is unramified,
the conductor of $`\Lambda=\lambda\chi`$ divides the conductor
ideal of the order, viewed as an $`O_E`$-ideal. Hence

```math
 N_E\mathfrak f_\Lambda\le A_{\mathcal R}^2
       =64^dT_0/R=64^d\exp(o(d)).
 \tag{PU6}
```

No conductor bound for arbitrary extensions of the binary packet is
used. These are precisely twists that can occur in this Eisenstein
coefficient.

## 3. Upper local factors, including ramified split characters

The absolute-value bound in the literal order integral is

```math
 0\le I_m(\Lambda)\le\mu_E q^{-m}\zeta_{E_v}(1).
 \tag{PU7}
```

This multiplies the additive order volume $`q^{-m}`$ by the Haar
conversion $`\mu_E\zeta_{E_v}(1)`$ at Tate point one. At $`m=0`$
a contributing character is unramified and
$`I_0=\mu_E L_v(1,\Lambda)`$ exactly.

For $`m>0`$ define
$`C_v(\Lambda)=I_m/(\mu_Eq^{-m}L_v(1,\Lambda))`$.
The local $`L`$-values are positive. In the split case central
triviality forces $`\Lambda=(\chi_v,\chi_v^{-1})`$.
If one unit character ramifies, both do, so both Euler factors
equal one. There is no partial unramified factor. In a field a
ramified character also has Euler factor one. For an unramified
character the split parameters are conjugate inverses, the inert
parameter is one, and a ramified-field parameter is $`\pm1`$.
Thus in every case

```math
 0\le C_v(\Lambda)\le\frac{\zeta_{E_v}(1)}{L_v(1,\Lambda)}
       \le(1-q^{-1})^{-2}(1+q^{-1})^2\le9.
```

It follows uniformly over the contributing family that

```math
                         \prod_v C_v(\Lambda)\le\exp(o(d)).
 \tag{PU8}
```

TP1–4 already prove the positive global value at one and the signs
of both primary parities. Also
$`w_0(|r|)\le w_1(|r|)\le2`$, and $`u_0r>0`$ ensures that both
primary transforms are positive.

## 4. Capitulation times the unit index is at most four

Let $`c=|\ker(\mathrm{Cl}(F)\to\mathrm{Cl}(E))|`$ and
$`I=[O_E^\times:O_F^\times U^1]`$, where
$`U^1=\{\pm\beta^n:n\in\mathbb Z\}`$.
The capitulation kernel injects into

```math
 U^1/\{\varepsilon/\bar\varepsilon:
                         \varepsilon\in O_E^\times\}.
```

If $`\mathfrak aO_E=\alpha O_E`$, assign the norm-one unit
$`\bar\alpha/\alpha`$ modulo these coboundaries. If its class
is trivial, modifying $`\alpha`$ by a unit makes it fixed by
conjugation. It then lies in $`F^\times`$ and
$`\mathfrak a`$ was principal. Extension of fractional ideals
is injective, as prime valuations show.

The map $`\varepsilon\mapsto\varepsilon/\bar\varepsilon`$
has kernel $`O_F^\times`$ and restricts to squaring on $`U^1`$.
Its image modulo $`(U^1)^2`$ therefore has order $`I`$.
Since $`|U^1/(U^1)^2|=4`$, the target of the injection has
order $`4/I`$. Consequently

```math
                              cI\le4.
 \tag{PU9}
```

This uses ordinary ideal classes and retains the torsion $`\{\pm1\}`$.

## 5. Summing every nonnegative Fourier contribution

For each contributing $`\Lambda`$, the same HZ unfolding and
order-index cancellation bound its probability $`G`$-period by

```math
 \frac{\pi^{d-1}w_1(|r|)}
 {2\cdot4^d\sqrt D\,\zeta_F(2)L_F(1,\eta)}
       L_E(1,\Lambda)\exp(o(d)).
```

Multiply by PU3 and use the exact ordinary class formula

```math
 h_{\rm proj}=
 \frac{cI\sqrt{DR}\,L_F(1,\eta)}{2(2\pi)^{d-1}L}.
```

Writing $`L_{\max}`$ for the maximum over the finite contributing
family gives

```math
 \begin{aligned}
 P_U&\le\frac{cI\sqrt R\,J_{\mathcal R}w_1(|r|)}
                 {L8^d\zeta_F(2)}L_{\max}\exp(o(d))
 \\&\le\frac{cI\sqrt{T_0}\,w_1(|r|)}{L\zeta_F(2)}
                 L_{\max}\exp(o(d))
 \\&\le\frac8L L_{\max}\exp(o(d)).
 \end{aligned}
 \tag{PU10}
```

There is no factor depending on $`U`$. Shrinking it can select
more Fourier characters only within the fixed finite order support.

## 6. Uniform upper edge values for this ramified family

Use the [HL strip upper-bound argument](norm-one-toric-lower-bound.md#2-uniform-bounds-near-one-and-the-explicit-lower-estimate),
inserting $`D_E N_E\mathfrak f_\Lambda`$ into its functional-equation
conductor. There are still exactly two primary gamma shifts of size
$`O(|r|)`$ and all others are bounded. The adjacent frequency is
polylogarithmic in $`d`$. For every fixed sufficiently small
$`\delta>0`$, uniformly over the family,

```math
 \log|L_E(1,\Lambda)|\le\log\zeta_E(1+\delta)
   +C\delta\bigl(\log D_E+\log N_E\mathfrak f_\Lambda
                         +d+\log(2+|r|)\bigr).
```

The LF Euler estimate makes the first term $`o_\delta(d)`$.
PU6 bounds the extra conductor term by $`d\log64+o(d)`$.
Take $`\delta`$ proportional to any fixed $`\varepsilon>0`$,
use $`D_E=D^2R`$, and rename $`\varepsilon`$. This proves

```math
 L_{\max}\le D^\varepsilon
                    \exp(C_0\varepsilon d+o_\varepsilon(d)),
 \qquad
 P_U\le\frac{D^\varepsilon}{L}
                    \exp(C_0\varepsilon d+o_\varepsilon(d)).
 \tag{PU11}
```

The constant $`C_0`$ is absolute, so the additional exponential
base tends to one with $`\varepsilon`$. No lower edge-value bound,
exceptional-zero exclusion or newvector substitution is needed here.

## 7. What global binary mass times this period can supply

For a unit character direction $`x`$,
[RN4](odd-hilbert-rallis-norm.md#1-characters-vectors-and-the-bound)
applies to $`b_x`$ with its probability norm unchanged by the prescribed
right translations. Its finite Hecke value has the same fixed-width
upper bound. Combine this with PU11 and absorb the fixed powers of
$`L^{-1}`$ using the primitive-unit estimate in HZ/VF. For every
fixed $`\varepsilon>0`$,

```math
 hL\|b_x\|_{\rm prob}^2D^{-2}P_U^2
 \le2^{-d}D^{-3+\varepsilon}
                 \exp(C_1\varepsilon d+o_\varepsilon(d)).
 \tag{PU12}
```

The saved $`D\ge58.6^d e^{-70}`$ bound, followed by
$`\varepsilon\downarrow0`$, gives

```math
 \limsup\left(hL\|b_x\|_{\rm prob}^2D^{-2}P_U^2\right)^{1/d}
          \le\frac1{2\cdot58.6^3}<\frac1{16}.
 \tag{PU13}
```

This particular product of global binary mass and squared branch
period is exponentially below the sufficient covariance target.
It does not bound $`\|b_x\mathcal E\|_{\rm prob}`$, the leading
Riesz norm, or a local Jensen logarithmic mean. A neighborhood
argument retaining additional spatial correlation or density factors
is not excluded. In particular no upper bound for the true genus
multiplication norm is asserted.

## Written-proof review

The author derived and completely reread PU1–13 in the actual saved
draft and in this saved conversion, reopening TP1–8, HZ12–16, TC6–9,
RN1–4, HL6–7 and RC1–3. The coordinating researcher independently
read the entire written proof and passed its mathematical review,
including the two parities, local factor at residue cardinality two,
relative conductor, capitulation index and discriminant exponent.
The local counting and capitulation arguments are written above.
No new external full-proof audit, numerical test or formal verification
is claimed.
