# A local unitary dilation removes the dyadic scalar exponential loss

**Reviewed research, 2026-12-01.** Keep the original
[AS source](maximal-order-auxiliary-source.md#2-physical-holomorphic-source-and-its-adjoint)
$`\Psi_+=\phi_E\otimes1_{2\widehat O_A}`$,
$`A=F(\sqrt{-3})`$, its cyclic projection, period vector and
physical norms. This sharpens
[TS11–TS12](quaternary-tempered-scalar-bound.md#5-what-can-be-multiplied-and-what-remains)
as a norm estimate for the evaluated scalar operator. The
conjugation below is on the full local source Hilbert space, before
taking the actual evaluation image. It does not replace the
original Schwartz function in the global theta construction or
supply a lower bound for its actual period overlap.

## 1. Exact unitary conjugation of a scalar convolution

Let $`k`$ be a finite completion of $`F`$. First apply
[TS's exact relative additive-character transport](quaternary-tempered-scalar-bound.md#4-the-actual-relative-lattice-after-trace-character-transport),
including its unitary measure identification. The remaining Weil
representation $`\omega`$ uses a character of conductor $`O`$
and the same relative norm form $`Q=N_E+N_A`$ of rank four.
Let $`e`$ be the unit vector obtained from the literal local
$`\Psi_+`$ with this self-dual additive measure. For a unitary
tempered source representation $`\pi`$ define

```math
 A_e(\pi)=\int_{SL_2(k)}
       \langle\omega(g)e,e\rangle\,\overline\pi(g)\,dg.
 \tag{DS1}
```

The rank-four tempered convergence is the one proved in
[TS6–TS7](quaternary-tempered-scalar-bound.md#3-the-rank-four-matrix-envelope).
For $`a\in SL_2(k)`$, put $`e'=\omega(a)e`$. Then

```math
 \langle\omega(g)e',e'\rangle
            =\langle\omega(a^{-1}ga)e,e\rangle.
```

The group is unimodular, so inner conjugation preserves the actual
Haar measure. Changing variables $`g=axa^{-1}`$ gives the
literal identity

```math
 \begin{gathered}
 A_{e'}(\pi)=\overline\pi(a)A_e(\pi)\overline\pi(a)^{-1},
 \\ \|A_{e'}(\pi)\|=\|A_e(\pi)\|.
 \end{gathered}
 \tag{DS2}
```

All operators act on the full local source Hilbert space. The
compact evaluation images may change under this conjugation, but
the ambient norm is unchanged. No comparison of their coefficient
Grams, scalar Whittaker functionals or source levels is needed.
The identity holds on every original representation and multiplicity.

## 2. The actual dilated dyadic vector and its containing lattice

Suppose $`v\mid2`$, and write $`b=v(2)\ge1`$. This notation
distinguishes the valuation from the unit vector $`e`$. Set
$`a=\mathop{\rm diag}(2,2^{-1})\in SL_2(k)`$.
The rank-four Schrödinger formula is

```math
 \omega(a)f(x)=\chi_Q(2)|2|^2f(2x),\qquad |\chi_Q(2)|=1.
```

This is the exact generator convention used in
[SG's even-rank scaling proof](consecutive-depth-rallis-gap.md#2-exact-even-rank-scaling).
Consequently $`e'`$ is the unit normalization of

```math
                    \phi_E(2x_E)\otimes1_{O_A}(x_A).
 \tag{DS3}
```

This includes the dilation modulus $`|2|^2`$; DS2 uses unit
vectors and hence has no leftover scalar mass factor. It is not an
identity between unnormalized indicators.

By the literal
[CT7 definition](odd-twisted-km-period.md#2-an-intrinsic-finite-modulus-and-the-actual-schwartz-vector),
$`\phi_E`$ is supported on $`O_E`$ and constant on the
additive ideal $`\mathfrak m_E`$, where at a dyadic place

```math
 \mathfrak m_E=
 \begin{cases}
 4O_E,&E/k\text{ unramified or split},
 \\ 4\mathfrak P_E,&E/k\text{ a ramified field}.
 \end{cases}
```

Thus $`\phi_E(2x_E)`$ is supported in $`\tfrac12O_E`$ and
constant on $`\mathfrak m_E/2`$. Put

```math
                      L'=(\mathfrak m_E/2)\perp O_A.
 \tag{DS4}
```

This is an integral quadratic lattice: its binary summand is
$`2O_E`$ or $`2\mathfrak P_E`$, and both norm forms are
integral on the maximal orders. Its full relative coset space
$`E_{L'}`$ consists of functions supported on $`(L')^\#`$,
constant on $`L'`$. The binary support is in its polar dual, since

```math
 \begin{aligned}
 B_E(\tfrac12O_E,2O_E)&=B_E(O_E,O_E)\subseteq O,
 \\ B_E(\tfrac12O_E,2\mathfrak P_E)
                    &=B_E(O_E,\mathfrak P_E)\subseteq O.
 \end{aligned}
```

These inclusions hold in the split algebra too. The auxiliary norm
plane $`O_A`$ is polar-unimodular at every dyadic place: $`A/F`$
is unramified or split. Therefore its indicator is supported on its
own polar dual. DS3 consequently lies in the full stable coset
space $`E_{L'}`$, with its isometric Hilbert embedding. We require
only containment, not equality with the original compact cyclic
module.

## 3. Exact elementary exponents and the local norm

In the unramified or split binary case, the polar exponents for
$`2O_E`$ are $`2b,2b`$. In the ramified case, let
$`b_1,b_2`$ be the nonnegative polar exponents of $`O_E`$,
with $`b_1+b_2=\delta_E`$. Multiplication by a uniformizer of
$`E`$ scales its norm form by a scalar of $`F`$-valuation one.
Thus $`2\mathfrak P_E`$ has polar exponents

```math
                        2b+1+b_1,\quad 2b+1+b_2.
```

The auxiliary exponents are $`0,0`$. The two smallest exponents
of the whole rank-four lattice $`L'`$ are therefore exactly
$`0,0`$. Its largest exponent $`A'`$ satisfies

```math
                              A'\le4b+2,
 \tag{DS5}
```

because $`\delta_E\le2b+1`$. This includes all relative
ramification and arbitrary absolute ramification of $`k/\mathbb Q_2`$.

Apply the complete TS6–TS7 matrix and tree bound to the unit
$`e'\in E_{L'}`$: its factor $`q^{(a_1+a_2)/2}`$ is exactly
one. By DS2,

```math
               \|A_e(\pi)\|\le16(4b+3)^2\qquad(v\mid2).
 \tag{DS6}
```

There is no $`q^{2b}`$ factor. It was removed by conjugating the
scalar kernel to a vector contained in a different integral coset
space. It was not removed from the original full coefficient-space
operator by a change of normalization.

## 4. Product estimate on the unchanged global scalar operator

Use DS6 only at the dyadic places. The odd local bounds in TS10,
including the simultaneous-ramification $`q^{1/2}`$ factor,
remain as proved. Cancel the QA bad normalizing factors first,
exactly as in TS12. The local source representations remain the
original finite-tempered ones; no new global automorphic
representation is chosen.

Let $`b_2`$ be the number of places above two. The
[saved prime-place sparsity](relative-lvalue-damping.md#2-small-residue-degrees-including-ramification)
gives $`b_2=o_B(d)`$, $`\sum_{v\mid2}v(2)\le d`$ and
$`\log R_E=o_B(d)`$. Therefore

```math
                   \prod_{v\mid2}16(4v(2)+3)^2=\exp(o_B(d)),
```

by Jensen, since
$`\sum_{v\mid2}\log(v(2)+1)\le b_2\log(1+d/b_2)`$.
The odd relatively ramified factors have product $`\exp(o_B(d))`$
by the unchanged TS11 argument. Hence the total raw bad scalar
product, which TS11 bounded by $`4^d\exp(o_B(d))`$, is now
bounded by $`\exp(o_B(d))`$.

On all nonzero contributing global theta blocks, including every
multiplicity, the original evaluated operator
$`A=E R_C E^*`$ satisfies

```math
 \|A\|\le\exp(o_B(d))
       \sup_\pi|L_{\rm fin}^{S}(1,\pi,\mathrm{std}\otimes\chi_W)|.
 \tag{DS7}
```

The exact good spherical projections and zeta and $`L`$ factors
at two remain unchanged. Removing the finitely many omitted Euler
factors costs only $`\exp(o_B(d))`$, by TS12. The already proved
[PC conductor bound](relative-projective-conductor.md#3-literal-exponents-and-the-global-arithmetic-conductor)
still applies without change; no sharpening of PC is needed.
Combining DS7 with the $`L`$-value comparison
[AL7](adjoint-value-discriminant-damping.md#4-source-uniform-conductor-and-euler-product-substitution),
for every fixed $`0<\epsilon\le1/4`$ we obtain

```math
 \begin{gathered}
 \|A\|\le D_F^{3\epsilon/2}K(\epsilon)^d
                         \exp(o_{B,\epsilon}(d)),
 \\ K(\epsilon)=2^{161\epsilon/2}3^{27\epsilon/2}
                   (48\sqrt2)^{3\epsilon/(1+2\epsilon)}.
 \end{gathered}
 \tag{DS8}
```

Only AL7's $`L`$-value bound is used; this does not depend on
AL's subsequent scalar-operator corollary. In particular the exact
discriminant damping obeys

```math
 \limsup_{d\to\infty}(D_F^{-1/2}\|A\|)^{1/d}
       \le K(\epsilon)58.6^{-(1-3\epsilon)/2}.
```

Taking $`\epsilon\downarrow0`$ after this upper limit gives at
most $`1/\sqrt{58.6}`$, rather than the earlier
$`4/\sqrt{58.6}`$.

This is an operator upper bound on the scalar evaluated realization.
The original global source $`\Psi_+`$, actual period-product
$`z`$, compact orbit rank and marked density were not altered.
The original cyclic $`R_C`$ is not bounded by the same
expression. The exact
[OP inverse identity](one-period-inverse-energy.md#3-scalar-evaluation-and-the-inverse-identity)
$`D=\langle A^\dagger z,z\rangle`$ still requires its actual
period overlap or scalar-$`z`$ lower norm. No such lower bound
or Salem gap is supplied by DS1–DS8. The near-one quantifier of AS
is retained.

## Written-proof and dependency review

The author reopened the actual CT7 support and modulus statement,
CW9–CW10 unitary scalar evaluation and relative-character convention,
SG's exact Schrödinger dilation formula, TS5–TS12 full matrix and
tree proof, and the saved AS source normalization. No new external
theorem is used: DS2 is an inner-conjugation identity in the same
rank-four Weil representation, and DS4 is checked by the displayed
literal support and duality inclusions. PC and AL enter only through
their already fully reviewed upper bounds.

The coordinating and three-flow reviewers independently read the
complete DS1–DS8 draft and its exact saved dependencies and passed
at SHA-256
`3d8fd9778ae38e73e854c43773c188b86ebcb072f0b94ae75e716b8b6f82c811`.
The saved version only typesets that proof and adds durable links.
The author, coordinating reviewer and three-flow reviewer each read
the complete saved proof; its ten local proof targets and scoped
Markdown, control-byte, EOF and whitespace checks passed. No
numerical test, global overlap bound or Lean formalization is claimed.
