# Standard adjoint values with the discriminant damping retained

**Reviewed research, 2026-12-01.** Keep the actual
[TS scalar blocks](quaternary-tempered-scalar-bound.md), the
[PC conductor](relative-projective-conductor.md), and the unchanged
[maximal-order auxiliary source](maximal-order-auxiliary-source.md).
This proves a uniform standard-value upper bound on the contributing
blocks. It neither bounds the original coefficient-space operator
by the same expression nor supplies the missing period-product norm.

## 1. The actual completed function and its analytic hypotheses

For a TS lift $`\Pi`$, let

```math
 L(s)=L_{\mathrm{fin}}(s,\mathop{\rm Ad}(\Pi)\otimes\chi_W),
 \qquad Q=D_F^3N\mathfrak f(\mathop{\rm Ad}(\Pi)\otimes\chi_W).
```

Retain only nonzero global theta blocks, as in
[QA Section 3](quaternary-km-norm-and-volume.md#3-the-exact-rallis-range-and-character)
and TS12. The standard function is holomorphic at one by the actual
GQT11.4(ii) application. Its full local factors are those of the
$`GL_3`$ adjoint lift. Matching these factors is part of
Gelbart–Jacquet's lifting theorem, not an identification from
almost-all Satake values alone.

Here are the precise analytic cases. Gelbart–Jacquet, *Ann. Sci.
ENS* 11 (1978), Theorem 9.3, printed 534, gives the cuspidal
$`GL_3`$ lift and entire completed twists when $`\Pi`$ has no
nontrivial character self-twist. In the self-twist case, Section 3.7,
printed 491, and Remark 9.9, printed 541, give the factorization

```math
 L(s,\mathop{\rm Ad}(\Pi)\otimes\chi_W)
 =L_H\bigl(s,(\theta/\theta^\sigma)(\chi_W\circ N_{H/F})\bigr)
                    L_F(s,\eta_H\chi_W),
 \tag{AL1}
```

including completed factors; $`H/F`$ is the quadratic inducing
field. At every real place $`\Pi`$ is discrete series, so $`H`$
is complex there. The inducing character has angular exponent
$`+1`$ or $`-1`$, so $`\theta/\theta^\sigma`$ has exponent
$`+2`$ or $`-2`$. The first Hecke character in AL1 has nontrivial
angular infinity type and is not a pure norm character. Its
completed function is entire. The second character is quadratic;
its only possible completed poles are zero and one. Holomorphy at
one and the self-dual functional equation remove these possible
poles from the product. Thus in both cases the actual completed
degree-three function used here is entire. No uniform nonvanishing
theorem is used.

At a real place the adjoint parameter of holomorphic $`D_2`$ is
$`\mathrm{sgn}\oplus\mathop{\rm Ind}_{\mathbb C/\mathbb R}
((z/|z|)^2)`$. Twisting the latter summand by $`\mathrm{sgn}`$
gives an isomorphic parameter. The real factors are therefore

```math
 \Gamma_{\mathbb R}(s+a_v)\Gamma_{\mathbb C}(s+1)
 =\Gamma_{\mathbb R}(s+a_v)\Gamma_{\mathbb R}(s+1)
                        \Gamma_{\mathbb R}(s+2),
 \qquad a_v\in\{0,1\}.
```

Here $`\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)`$ and
$`\Gamma_{\mathbb C}(s)=2(2\pi)^{-s}\Gamma(s)`$. In the actual
Salem signature $`a_v=0`$ at the primary place and $`a_v=1`$ at
every other place. We only use that there are $`3d`$ factors
with shifts in $`\{0,1,2\}`$. Put their product $`G(s)`$.
The self-dual completed equation is

```math
 Q^{s/2}G(s)L(s)
  =wQ^{(1-s)/2}G(1-s)L(1-s),\qquad |w|=1.
 \tag{AL2}
```

For clarity, the needed growth is also justified. The completed
Rankin–Selberg function for $`(\Pi\otimes\chi_W)\times\Pi^\vee`$
is bounded away from its finitely many poles in each fixed vertical
strip by Gelbart–Jacquet Theorem 2.2, printed 482. Its possible
poles are zero and one: the equivalence in that theorem and the
finite-order central character force the relevant norm twist to
have exponent zero (or one in the dual equation). Multiplication
by $`s(s-1)`$ cancels them. On the right of a fixed strip, the
tempered Euler product and fixed gamma shifts give growth
$`\exp(O(|s|\log(2+|s|)))`$; on the left the functional equation
gives the same bound. Together these show that the pole-removed
completion has order at most one. The completed Hecke function of
$`\chi_W`$ has the same finite-order property, with possible
poles removed.

The direct-sum parameter identity

```math
 (\rho\otimes\rho^\vee)\otimes\chi_W
       =(\mathop{\rm Ad}\rho\otimes\chi_W)\oplus\chi_W
```

gives the exact quotient identity for these completions, including
conductors. The quotient, already proved entire, also has order
at most one. One elementary justification is Jensen's characteristic:
$`T(r,F/G)\le T(r,F)+T(r,G)+O(\log r)`$, and for an entire
function $`H`$ the Poisson inequality
$`\log M(r,H)\le3T(2r,H)+O(1)`$ bounds its order. Zeros at the
chosen origin are removed by finite powers before applying these
inequalities. Multiplication by the reciprocal gamma product
preserves finite order at most one. Thus $`L(s)`$, and its quotient
by any nonvanishing polynomial on our strip, have the growth
required by the three-lines argument below. This does not require
a new uniform bound for the source-dependent growth constant.

## 2. An explicit gamma bound with all degree-dependent factors

Fix $`0<\epsilon\le1/4`$. For $`a=0`$ or $`1`$, the
[saved LF9 proof](relative-lvalue-damping.md#4-a-near-one-convexity-bound-retaining-the-field-euler-product)
gives

```math
 \left|\frac{\Gamma_{\mathbb R}(1+\epsilon-it+a)}
                  {\Gamma_{\mathbb R}(-\epsilon+it+a)}\right|
                         \le16(1+|t|).
```

The same constant works for $`a=2`$. Conjugate the numerator
inside absolute values, then shift the denominator once. The
remaining ordinary-gamma ratio has real arguments

```math
 A=(3+\epsilon)/2,\qquad A+c=2-\epsilon/2,
 \qquad c=1/2-\epsilon>0.
```

Both lie in $`[1,2]`$. The beta integral bounds its modulus by
$`\Gamma(A)/\Gamma(A+c)\le e^2`$: log-convexity gives
$`\Gamma(A)\le1`$, and integration over $`[1,2]`$ gives
$`\Gamma(A+c)\ge e^{-2}`$. The shifted factor is at most
$`1+|t|/2`$; the extra power $`\pi^{-1/2-\epsilon}`$ is less
than one. Since $`e^2<8`$, the asserted bound $`16`$ suffices.
Consequently,

```math
 \left|\frac{G(1+\epsilon-it)}{G(-\epsilon+it)}\right|
                         \le[16(1+|t|)]^{3d}.
 \tag{AL3}
```

The three shifts, including the shift two from the complex factor,
are essential; treating the degree-three function as one real gamma
factor would lose the degree dependence.

## 3. Exact strip interpolation

Finite temperedness gives inverse Euler roots of absolute value
at most one, including at ramified Weil–Deligne places. With
$`Z=\zeta_F(1+\epsilon)`$, we therefore have

```math
 |L(1+\epsilon+it)|\le Z^3,\qquad
 |L(-\epsilon+it)|\le Z^3Q^{1/2+\epsilon}[16(1+|t|)]^{3d}.
 \tag{AL4}
```

Use $`L(s)/(s+2)^{3d}`$ on the strip $`[-\epsilon,1+\epsilon]`$.
It is holomorphic there. Since
$`(1+|t|)/|2-\epsilon+it|\le\sqrt2`$, its left boundary is
bounded by $`Z^3Q^{1/2+\epsilon}(16\sqrt2)^{3d}`$. Its right
boundary is bounded by $`Z^3/(3+\epsilon)^{3d}`$. The growth
proof in Section 1 justifies the unbounded-strip three-lines
principle, for example by multiplication by $`\exp(\delta s^2)`$
followed by $`\delta\downarrow0`$.

At $`s=1`$ the left weight is
$`\vartheta=\epsilon/(1+2\epsilon)`$, so

```math
 \begin{aligned}
 |L(1)|&\le Z^3Q^{\epsilon/2}(16\sqrt2)^{3d\vartheta}
            \frac{3^{3d}}{(3+\epsilon)^{3d(1-\vartheta)}}
 \\&\le Z^3Q^{\epsilon/2}(48\sqrt2)^{3d\vartheta}.
 \end{aligned}
 \tag{AL5}
```

The exponent $`\epsilon/2`$ is exact because
$`(1/2+\epsilon)\epsilon/(1+2\epsilon)=\epsilon/2`$.
In particular, the archimedean exponential base tends to one as
$`\epsilon\to0`$. No implicit constant depending exponentially
on degree is hidden in AL5.

## 4. Source-uniform conductor and Euler-product substitution

Substitute the reviewed PC10 bound, keeping $`D_F`$ explicit:

```math
 \begin{gathered}
 |L(1)|\le Z^3D_F^{3\epsilon/2}R_E^{23\epsilon}K(\epsilon)^d,
 \\ K(\epsilon)=2^{161\epsilon/2}3^{27\epsilon/2}
                         (48\sqrt2)^{3\epsilon/(1+2\epsilon)}.
 \end{gathered}
 \tag{AL6}
```

The [saved LF7](relative-lvalue-damping.md#3-an-euler-product-with-subexponential-growth)
holds for every fixed $`\epsilon>0`$ in bounded-Mahler families:
$`\log\zeta_F(1+\epsilon)=o_{B,\epsilon}(d)`$. This uses the
actual sparsity of small residue-degree prime places; it does not
replace $`\zeta_F`$ by $`\zeta(1+\epsilon)^d`$. Also
$`\log R_E=o_B(d)`$. Therefore, uniformly over all nonzero
contributing source blocks,

```math
 |L(1)|\le D_F^{3\epsilon/2}K(\epsilon)^d
                             \exp(o_{B,\epsilon}(d)).
 \tag{AL7}
```

Combining the [unitary-dilation refinement DS7](dyadic-dilation-scalar-bound.md)
and TS12's bad-Euler-factor removal with AL7 yields the actual
scalar evaluated operator estimate

```math
 \|A\|\le D_F^{3\epsilon/2}K(\epsilon)^d
                             \exp(o_{B,\epsilon}(d)).
 \tag{AL8}
```

All source multiplicities remain. In particular, for
$`\epsilon<1/3`$,

```math
 D_F^{-1/2}\|A\|
 \le K(\epsilon)^dD_F^{-(1-3\epsilon)/2}
                                  \exp(o_{B,\epsilon}(d)).
 \tag{AL9}
```

This is the retained discriminant damping. The already-saved
unconditional Odlyzko bound $`D_F\ge58.6^d e^{-70}`$ gives

```math
 \limsup_{d\to\infty}(D_F^{-1/2}\|A\|)^{1/d}
       \le K(\epsilon)58.6^{-(1-3\epsilon)/2}.
```

Taking $`\epsilon\downarrow0`$ after this upper limit gives at
most $`1/\sqrt{58.6}`$. The order of limits matters; no uniform
LF7 statement as $`\epsilon`$ tends to zero with degree is used.

## 5. An explicit small-epsilon arithmetic margin, and the remaining gate

Even the large conservative conductor constant fits the strict
[EB arithmetic margin](elliptic-hilbert-band.md#5-the-same-coefficient-source-and-the-stronger-sufficient-budget).
The new cost relative to using $`D_F^{-1/2}`$ at
$`\epsilon=0`$ is $`K(\epsilon)58.6^{3\epsilon/2}`$.
For $`\epsilon=10^{-6}`$, elementary logarithmic bounds

```math
 \log2<0.7,\qquad\log3<1.1,\qquad\log58.6<4.1,
 \qquad\log(48\sqrt2)<4.3
```

give
$`\log(K(\epsilon)58.6^{3\epsilon/2})<100\epsilon=1/10000`$.
The exponential series, bounded by its geometric majorant, gives
$`\exp(1/10000)<1/(1-1/10000)<5001/5000`$.
EB's exact rational bound is

```math
                  \gamma_H<\frac{25430650283}{407208900240}.
```

Direct multiplication of positive integers gives

```math
 16\cdot\frac{25430650283}{407208900240}\cdot\frac{5001}{5000}
 =\frac{42392894021761}{42417593775000}<1.
 \tag{AL10}
```

The refined scalar bound has no fixed exponential local loss.
AL10 leaves room for a $`4^d\exp(o(d))`$ loss in converting
the specific period-product vector, as made precise by
[OP15–OP18](one-period-inverse-energy.md#6-a-normalized-scalar-overlap-target).
That conversion bound is unproved. AL10 is an arithmetic
compatibility statement; AL8 bounds $`A`$, not $`R_C`$.
The [exact OP identity](one-period-inverse-energy.md#3-scalar-evaluation-and-the-inverse-identity)
$`D=\langle A^\dagger z,z\rangle`$ still requires a
quantitative lower bound for its particular scalar $`z`$, or
another period-specific inverse-energy estimate. No such assertion
is made here, and no Salem gap follows from these bounds alone.

The final energy goal remains restricted to a hypothetical Salem
sequence tending to one or to one sufficiently small fixed
neighborhood. The analytic bounds here do not assume a uniform
decaying target energy for arbitrary bounded-Mahler families.

## Written-proof and source review

The author opened [Gelbart–Jacquet's original 1978 paper](https://www.numdam.org/article/ASENS_1978_4_11_4_471_0.pdf),
actual Theorem 2.2 (printed 482 and proof), Sections 3.7–3.8
(printed 491–492), Theorem 9.3 (printed 534, statement and
local/global conclusion), and Remark 9.9 (printed 541). The entire
73-page proof is not claimed reread. The saved LF7–LF12
gamma/interpolation/Euler proof and QA's actual GQT holomorphy
scope were reopened, as were the TS and PC estimates. The gamma
shift-two argument and full degree-dependent comparison are proved
above.

The coordinating reviewer and an independent research reviewer
both read the complete AL1–AL10 draft and the actual cited primary
passages, and passed at SHA-256
`ef2e91bd4374b4221a1ce9f1ef2534ff634d411b245676f6643376f477e9e0c9`.
The coordinating reviewer also rationally certified the four
logarithmic inequalities and the exact AL10 margin; the independent
reviewer checked the exact rational product. The author, coordinating
reviewer and three-flow reviewer then read the complete saved proof
and passed its final mathematical review. Local links were checked;
the final OP notation matches its defining identity.
The subsequent DS refinement removes the old dyadic $`4^d`$
factor in AL8–AL9 without changing AL1–AL7 or the conductor.
Its full proof received independent coordinating and three-flow
review before this substitution. No numerical experiment or Lean
formalization is claimed.
