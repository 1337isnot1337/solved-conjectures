# A norm-controlled theta comparison in every reciprocal signature

**Partial research (2026-11-30).** An exact auxiliary-zero slice
compares the reciprocal trace-lattice packet theta remainder with a
specified ternary packet theta remainder. The constants are explicit
and independent of the signature; the factor is
$`(2/\sqrt3)^{d/4}`$ up to an exponentially small correction.
This is a comparison on the standard modular fundamental domain.
It does not transfer the geometric Haar norm of a theta lift, give
a holomorphic contraction, or bound the new packet remainder.
The [complete-vector continuation](positive-auxiliary-theta-contraction.md)
gives a real-analytic modular contraction with a
quarter-discriminant norm factor for a different explicit
background subtraction. Its adjoint source preserves the
original Cartan observable; its geometric norm remains separate.

For Salem inputs the ternary lattice is exactly the existing
[compact arithmetic curve](matrix-cusp-completion.md#a-compact-shimura-curve-retaining-the-salem-length)
used in the [Hecke-axis construction](hecke-axis-collar.md).
In other signatures its relative group has a varying number of
noncompact factors. No reduction of full Lehmer to a single surface
is asserted.

## 1. The auxiliary lattice and exact tensor factorization

Let $`P`$ be a monic irreducible reciprocal unit polynomial of
degree $`2d`$, with $`d\ge2`$ and $`M(P)>1`$. Put
$`E=\mathbb Q(\alpha)`$, $`\iota(\alpha)=\alpha^{-1}`$,
$`F=E^\iota`$, $`s=\alpha+\alpha^{-1}`$ and $`a=2-s`$.
The involution is nontrivial, $`[F:\mathbb Q]=d`$ and
$`a\in\mathcal O_F\setminus\{0\}`$.

Use the orthogonal sum of even trace lattices

```math
 \begin{aligned}
 L_E&=\mathcal O_E,
 &Q_E(x)&=\mathop{\mathrm{Tr}}_{F/\mathbb Q}N_{E/F}(x),
 \\ L_A&=\mathcal O_F,
 &Q_A(u)&=\mathop{\mathrm{Tr}}_{F/\mathbb Q}(au^2),
 \\ L_C&=L_E\mathbin\perp L_A.
 \end{aligned}
```

The auxiliary bilinear form is
$`B_A(u,v)=2\mathop{\mathrm{Tr}}_{F/\mathbb Q}(auv)`$.
At a real place its majorant is $`|\sigma(a)|\sigma(u)^2`$.
At a complex place, counted once, the quadratic contribution is
$`2\mathop{\mathrm{Re}}(\sigma(a)\sigma(u)^2)`$ of signature
$`(1,1)`$. Choose its fixed negative line so that the majorant is
$`2|\sigma(a)||\sigma(u)|^2`$. Consequently

```math
 \begin{aligned}
 B_A^+(u)&=\sum_{\sigma\ \mathrm{real}}|\sigma(a)|\sigma(u)^2
       +2\sum_{\sigma\ \mathrm{complex}}|\sigma(a)||\sigma(u)|^2,
 \\ q_A&=\#\{\sigma\ \mathrm{real}:\sigma(a)<0\}+r_2(F).
 \end{aligned}
 \tag{AG1}
```

Here the complex sum uses one representative per conjugate pair.
Weighted AM--GM counts each such term twice and gives, for
$`0\ne u\in\mathcal O_F`$,

```math
 B_A^+(u)\ge d
  \left|N_{F/\mathbb Q}(a)N_{F/\mathbb Q}(u)^2\right|^{1/d}
 \ge d.
 \tag{AG2}
```

This is a Euclidean lattice of real rank $`d`$ and minimum length
at least $`\sqrt d`$.

Let $`Z_E`$ be any varying negative $`q_E`$-plane in the
trace-lattice domain, and use $`Z_C=Z_E\perp Z_A`$ with the
fixed auxiliary negative $`q_A`$-plane just chosen. Majorants
and discriminant modules split. With the saved normalization
$`\Theta_L=v^{q/2}\sum_x e^{2\pi i\mathop{\mathrm{Re}}(\tau)Q(x)
 -2\pi vQ_Z(x)}e_{[x]}`$,

```math
 \Theta_C(\tau,Z_C)
       =\Theta_E(\tau,Z_E)\otimes\Theta_A(\tau).
 \tag{AT1}
```

For the auxiliary zero component this gives

```math
 \begin{aligned}
 v^{-q_A/2}\Theta_{A,0}(\tau)&=1+\eta(\tau),
 \\ \eta(\tau)&=\sum_{0\ne u\in\mathcal O_F}
 e^{2\pi i\mathop{\mathrm{Re}}(\tau)Q_A(u)-2\pi vB_A^+(u)}.
 \end{aligned}
 \tag{AT2}
```

No lower bound is asserted for nonzero auxiliary discriminant
cosets. Projection to the auxiliary-zero slice has operator norm
one on the full tensor discriminant space.

## 2. A nonvanishing auxiliary slice on the standard domain

Packing disjoint balls of radius $`\sqrt d/2`$ gives at most
$`(2r/\sqrt d+1)^d`$ lattice points in a ball of radius $`r`$.
Split the nonzero vectors into annuli
$`j\sqrt d\le|x|<(j+1)\sqrt d`$, $`j\ge1`$.
For $`v\ge v_0=\sqrt3/2`$,

```math
 |\eta(\tau)|
 \le\sum_{j\ge1}(2j+3)^d e^{-2\pi vd j^2}
 \le\epsilon_d e^{-2\pi d(v-v_0)},
 \tag{AT4}
```

where

```math
 b=5e^{-\pi\sqrt3},\qquad
 r=\frac{7}{5}e^{-3\pi\sqrt3},\qquad
 \epsilon_d=\frac{b^d}{1-r^d}<1.
 \tag{AT5}
```

Indeed, the ratio of successive bases at $`v_0`$ is at most
$`r`$. The coarser annular count includes zero but remains an
upper bound. Therefore

```math
 |\Theta_{A,0}(\tau)|\ge v^{q_A/2}(1-\epsilon_d).
 \tag{AT6}
```

This proves nonvanishing on the chosen standard modular domain
and component. It is not scalar modular invariance or a
nowhere-vanishing modular form on the quotient.

## 3. Canonical packet measures and the marked finite data

Take a finite packet of compact Cartan orbits with probability
measures and the same auxiliary lattice on each component.
The [TC wide packet](torus-packet-period.md#1-scope-and-the-classical-seesaw-dependency)
is the Salem example; no rank-one primitive-period formula is
needed for the analytic argument. A single compact orbit with
$`h=1`$ is also allowed.

Use the finite identifications of the $`E`$ discriminant module.
**Average under $`O(A_E)`$ on $`E`$, and under
$`O(A_E)\otimes1`$ on $`C`$.** This makes the vector kernels
invariant under the packet stabilizer and fixes $`e_{0,E}`$.
It preserves AT1. Averaging under the full $`O(A_C)`$ need not
preserve the factorization; no such additional averaging is made.

For a finite packet character $`\chi`$, put
$`T_{E,\chi}=h^{-1}\sum_c\overline{\chi(c)}\,\mu_c\Theta_{E,c}`$,
and define $`T_{C,\chi}`$ with the same probabilities on the
corresponding ternary family. The auxiliary factor is independent
of the component and Cartan parameter. Hence

```math
 T_{C,\chi}=T_{E,\chi}\otimes\Theta_A.
 \tag{AT7}
```

Let $`\delta_\chi`$ be one for the trivial character and zero
otherwise. Subtract only the explicit zero-vector terms:

```math
 \begin{aligned}
 R_{E,\chi}&=T_{E,\chi}-\delta_\chi v^{q_E/2}e_{0,E},
 \\ R_{C,\chi}&=T_{C,\chi}
   -\delta_\chi v^{(q_E+q_A)/2}e_{0,E}\otimes e_{0,A}.
 \end{aligned}
```

These remainders need not be modular. They are analytic kernels
on the standard fundamental domain $`\mathcal F`$. Their weighted
norms are finite: on a finite family of compact packet orbits,
the nonzero vectors in all finitely many dual cosets have a
positive majorant minimum. Subtracting the zero vector therefore
leaves exponential decay at the modular cusp. This fixed-packet
argument uses no uniform lower bound on dual-coset lengths.

If $`\pi_0`$ denotes auxiliary-zero projection, AT2 and AT7 give
the exact identity

```math
 R_{E,\chi}
 =\frac{\pi_0R_{C,\chi}}{ v^{q_A/2}(1+\eta)}
   -\delta_\chi\frac{v^{q_E/2}\eta}{1+\eta}e_{0,E}.
 \tag{AT8}
```

## 4. The signature-independent weighted norm comparison

Define the standard-domain norm of a vector kernel by

```math
 \|R\|_w^2=\sum_\chi\int_{\mathcal F}
                    \|R_\chi(\tau)\|^2v^w\,\frac{du\,dv}{ v^2}.
```

The modular weights are
$`k_E=d-q_E`$ and $`k_C=3d/2-q_E-q_A`$.
Thus

```math
 k_E-q_A-k_C=-d/2,\qquad k_E+q_E-2=d-2.
 \tag{AG4}
```

Minkowski's inequality, AT4, AT6 and the norm-one projection in
AT8 prove

```math
 \boxed{\displaystyle
 \|R_E\|_{k_E}\le \frac{1}{1-\epsilon_d}
        \left[v_0^{-d/4}\|R_C\|_{k_C}+E_d\right],}
 \tag{AT9}
```

where

```math
 E_d=\frac{\epsilon_d v_0^{(d-2)/2}
             }{\sqrt{4\pi d-(d-2)/v_0}}.
 \tag{AT10}
```

For the first term, AG4 makes the squared weight ratio
$`v^{-d/2}\le v_0^{-d/2}`$. For the second, the horizontal
width of $`\mathcal F`$ is at most one, and $`d\ge2`$ gives

```math
 \int_{v_0}^\infty v^{d-2}e^{-4\pi d(v-v_0)}\,dv
 \le \frac{v_0^{d-2}}{4\pi d-(d-2)/v_0},
```

using $`\log(v/v_0)\le(v-v_0)/v_0`$.
Only the trivial packet character contributes this correction.
There is no packet-cardinality or discriminant-module-dimension
factor in AT9. Half-integral weights use the same metaplectic
Weil conventions and the same norm calculation.

## 5. The geometric scope and the next estimate

For a Salem input, $`q_E=q_A=1`$. The primary ternary form
$`N_{E/F}(x)+(2-s)u^2`$ has signature $`(1,2)`$, and its other
real factors are definite. The existing compact curve therefore
retains the Salem length. AT9 compares its specified packet kernel
with the original one, at cost
$`v_0^{-d/4}=(2/\sqrt3)^{d/4}`$ and the stated small correction.

For a general reciprocal input, a real place where $`E/F`$ is
complex has $`s\in(-2,2)`$ and a definite ternary form. A real
split place gives a hyperbolic-plane factor, and a complex place
of $`F`$ gives a complex ternary factor. Thus the number of
noncompact factors varies. The argument requires only compact
Cartan probability supports; it does not claim that the whole
arithmetic quotient is a compact curve in every signature.

AT9 is not an estimate for $`\|R_C\|_{k_C}`$. It compares raw
packet kernels, not geometric Haar norms or spectral projections
of theta lifts. In particular it does not identify this norm with
the [GN norm](slow-theta-norm.md). A canonical full-integral
quotient average on $`C`$ may mix the auxiliary labels. Any
automorphic application must retain the marked finite data above
or account for the corresponding level cost. Holomorphic or
cuspidal projection also requires a separate argument.

The remaining analytic target is a field- and degree-controlled
bound for this precise ternary packet remainder, or for its
pairing with the specified cusp source. The comparison alone
does not bound a singular Cartan period or prove a Mahler gap.

## Written-proof review

On 2026-11-30 the Mahler and three-flow researchers independently
read the coordinating researcher's actual AT1--AT10 proof and
AG1--AG5 extension. Both reviews passed after the canonical
$`O(A_E)`$ averaging and $`d\ge2`$ hypotheses were made explicit.
They checked complex-place multiplicities, the annular estimate,
packet subtraction, both weight cancellations and the retained
finite-data and geometric scopes. The proof reuses the saved
ternary realization and scalar theta conventions. The coordinating
and three-flow researchers then read the complete saved integration,
TC/README navigation and local anchors; both final reviews passed.
The three TeX place labels were checked again after a source-byte
formatting correction. No numerical tests or Lean verification are
claimed.
