# The primitive oriented period at the marked ternary source level

**Partial research (2026-11-30).** For Salem inputs, the
[exact auxiliary observable](positive-auxiliary-theta-contraction.md#5-the-adjoint-source-and-exact-cartan-observable)
has primitive oriented geodesic period equal to the primitive
relative-unit logarithmic period. This holds at its actual
source-fixing level in the rational ternary subgroup. The full
axis stabilizer is infinite dihedral, with an explicit integral
reversal for either auxiliary sign.

The statement concerns the $`F`$-rational ternary group, not the
entire rational stabilizer of its trace form. It supplies neither
a marked-level area estimate nor a collar or period-norm inequality.

## 1. The arithmetic group and the exact source

Let $`\alpha>1`$ be Salem of degree $`2d\ge4`$, and set
$`E=\mathbb Q(\alpha)`$ and
$`F=\mathbb Q(\alpha+\alpha^{-1})`$. Write $`\iota`$
for the nontrivial $`E/F`$ involution. Use

```math
 q_a(x,u)=N_{E/F}(x)+au^2,\qquad
 L=\mathcal O_E\oplus\mathcal O_F.
 \tag{OP1}
```

There are two permitted choices:
the [original auxiliary](matrix-cusp-completion.md#a-compact-shimura-curve-retaining-the-salem-length)
$`a=2-\alpha-\alpha^{-1}`$, negative at the primary real
place and positive at the other places; or the
[positive auxiliary](positive-auxiliary-holomorphic-source.md#1-the-positive-auxiliary-form-and-the-ternary-group)
$`a=1`$. Both forms are definite at every nonprimary real
place. Put $`\varepsilon=\mathop{\mathrm{sign}}(a_{\rm primary})`$.

Let $`H=SO(q_a)`$ over $`F`$. For an
$`O(A_E)`$-invariant source $`f`$, define $`\Gamma`$
to consist of the elements of $`H(F)`$ that preserve
$`L`$, lie in the primary real identity component, and fix
the finite discriminant-representation source
$`\mathcal J_Af`$ from AC10. This is the intersection of
$`H(F)`$ with the marked source-fixing trace-lattice group.
The primary action is faithful because the chosen field embedding
of $`F`$ is injective.

Every relative norm-one unit $`\gamma\in\mathcal O_E^\times`$
acts integrally as $`m_\gamma\oplus1`$. Its finite action
lies in $`O(A_E)\otimes1`$, so it fixes
$`\mathcal J_Af`$. A positive primary embedding is exactly
the condition for this element to lie in the primary identity
component. The same unit invariance holds for PH's holomorphic
source $`h_f`$; AC alone gives the pointwise equality with
$`\mathcal B_Ef`$ used below.

## 2. The primitive relative unit generates the same field

The [relative-unit logarithms](relative-unit-logarithms.md#signatures-logarithms-and-phases)
and [packet period conventions](torus-packet-period.md#4-exact-class-number-times-primitive-period-identity)
use

```math
 U^1=\{\gamma\in\mathcal O_E^\times:N_{E/F}(\gamma)=1\}.
```

This kernel has rank one. The unit ranks of $`E`$ and
$`F`$ are $`d`$ and $`d-1`$, and the norm image
has full rank $`d-1`$ because it contains the squares of
the $`F`$ units. The real embedding of $`E`$ forces
its roots of unity to be exactly $`\{1,-1\}`$. Thus the
subgroup $`U^1_+`$ with positive primary embedding is
infinite cyclic. Choose its generator $`\beta`$ with
$`\beta_{\rm primary}>1`$:

```math
 U^1_+=\langle\beta\rangle,\qquad
 L_*=\log\beta_{\rm primary}.
 \tag{OP2}
```

The original Salem number lies in this subgroup, so
$`\alpha=\beta^r`$ for an integer $`r\ge1`$. Consequently

```math
 \mathbb Q(\beta)=E,\qquad
 \mathbb Q(\beta+\beta^{-1})=F.
 \tag{OP3}
```

The first equality follows from
$`\mathbb Q(\alpha)\subseteq\mathbb Q(\beta)\subseteq E`$.
For the second, the trace-generated field is contained in
$`F`$, and $`\beta`$ has degree at most two over it.
Since $`\iota(\beta)=\beta^{-1}\ne\beta`$, it has degree
exactly two and the fixed field is precisely $`F`$.
Thus $`\beta`$ is itself Salem of the same degree.

## 3. Metric normalization on the primary axis

At the primary place write the two $`E`$ coordinates as
$`X,Z`$, and put
$`\xi=(X+Z)/2`$, $`\zeta=(X-Z)/2`$ and
$`y=\sqrt{|a_{\rm primary}|}\,u`$. Then

```math
 q_a=\xi^2-\zeta^2+\varepsilon y^2.
 \tag{OP4}
```

The marked axis has $`y=0`$. For $`\varepsilon=-1`$,
use the positive unit hyperboloid with time coordinate
$`\xi`$; for $`\varepsilon=1`$, use the negative unit
hyperboloid with time coordinate $`\zeta`$. Both metrics
have curvature $`-1`$.

Multiplication by a norm-one element of positive primary value
$`e^t`$ sends $`X\mapsto e^tX`$ and
$`Z\mapsto e^{-t}Z`$. Its matrix on $`(\xi,\zeta)`$ is

```math
 \begin{pmatrix}\cosh t&\sinh t\\\sinh t&\cosh t\end{pmatrix}.
```

Its translation length on the axis is exactly $`|t|`$.
This calculation is in the orthogonal hyperboloid model;
no Spin or $`PSL_2`$ diagonal-parameter factor is suppressed.
In particular $`m_\beta\oplus1`$ translates by $`L_*`$.

## 4. The entire oriented axis stabilizer

An element of the primary identity component preserving an
oriented geodesic axis is a translation along it. Hence if
$`\gamma\in\Gamma`$ preserves the oriented axis, its
primary matrix commutes with $`m_\beta\oplus1`$.
The commutator entries lie in $`F`$; their vanishing at
the injective primary embedding forces global commutation.

The irreducible degree-two minimal polynomial of $`\beta`$
over $`F`$ does not have $`1`$ as a root. Thus the
$`E`$ summand and auxiliary $`F`$ line are distinct
primary components of $`m_\beta\oplus1`$. Its
$`F`$-linear commutant consists of
$`m_z\oplus\lambda`$, with $`z\in E^\times`$ and
$`\lambda\in F^\times`$: the centralizer of
$`m_\beta`$ in $`\mathop{\mathrm{End}}_F(E)`$ is
$`E`$ itself.

The isometry condition gives $`N_{E/F}(z)=1`$ and
$`\lambda^2=1`$. Its $`F`$-determinant is
$`N(z)\lambda=\lambda`$, so membership in $`SO`$
forces $`\lambda=1`$. Preserving
$`\mathcal O_E\oplus\mathcal O_F`$ forces
$`z\mathcal O_E=\mathcal O_E`$, hence
$`z\in\mathcal O_E^\times`$. The primary component
condition forces $`z_{\rm primary}>0`$.
Conversely every such unit fixes the source by Section 1.
Therefore

```math
 \Gamma_{\rm axis}^+
   =\{m_{\beta^n}\oplus1:n\in\mathbb Z\}.
 \tag{OP5}
```

The primitive oriented closed orbit, equivalently its orbit
in the oriented unit tangent bundle, has period exactly
$`L_*`$. The original $`\alpha`$ orbit has period
$`rL_*`$ and the same normalized probability average.
No source-level or spin-lifting multiplier occurs.

## 5. The explicit reversal and its sign

Define

```math
 j=(-\varepsilon\iota\text{ on }E)\oplus(-1).
 \tag{OP6}
```

This is an $`F`$-rational integral isometry with
determinant $`1`$ and $`j^2=1`$. In OP4 coordinates,

```math
 \begin{aligned}
 \varepsilon=-1:\quad&(\xi,\zeta,y)\longmapsto(\xi,-\zeta,-y),
 \\ \varepsilon=1:\quad&(\xi,\zeta,y)\longmapsto(-\xi,\zeta,-y).
 \end{aligned}
```

In either case it fixes the time coordinate and reverses
both spatial coordinates. It is the primary halfturn in
the identity component. The original negative auxiliary
uses $`+\iota`$; the positive auxiliary uses $`-\iota`$.

Its $`E`$ action is in $`O(A_E)`$ and fixes $`f`$.
The auxiliary action $`-1`$ fixes the entire theta vector:
$`\Theta_{A,h}=\Theta_{A,-h}`$ by changing $`x`$ to
$`-x`$ in the series. It also fixes the norm denominator.
Thus $`j`$ fixes $`\mathcal J_Af`$ and belongs to
$`\Gamma`$. The same invariance holds for PH's source.
It conjugates $`m_\beta\oplus1`$ to its inverse.

Every axis-reversing element becomes orientation preserving
after multiplication by $`j`$. Hence the exact axis
stabilizer is

```math
 \Gamma_{\rm axis}=\langle\beta\rangle\rtimes\langle j\rangle,
 \qquad j\beta j^{-1}=\beta^{-1},\qquad j^2=1.
 \tag{OP7}
```

The quotient of the axis by this normalizer is an interval
of length $`L_*/2`$, with order-two endpoint stabilizers
within the normalizer. It is not asserted to be embedded
in the full arithmetic orbifold: translated axes can
intersect, and full point stabilizers may be larger.
The oriented period remains $`L_*`$.
For a $`\Gamma`$-invariant scalar function along the axis,
with origin fixed by $`j`$,

```math
 \frac1{L_*}\int_0^{L_*}F(t)\,dt
       =\frac2{L_*}\int_0^{L_*/2}F(t)\,dt.
 \tag{OP8}
```

This records the orientation-double-cover factor without
applying a torsion-free closed-geodesic collar lemma.

## 6. The original Cartan probability

For the unthickened exact AC theta-lift observable, the compact
torus factors at nonprimary embeddings lie in the positive
compact stabilizer of the trace-space majorant. The geometric
lift is right-compact-invariant, so these phases do not
change its value. The original Cartan probability therefore
projects to the uniform oriented axis average. AC12 and OP5 give

```math
 \mu(\mathcal B_Ef)
   =\frac1{L_*}\int_0^{L_*}
      \mathcal B_C(\mathcal J_Af)(\mathrm{axis}(t))\,dt.
 \tag{OP9}
```

This does not insert root thickening or an arbitrary derivative
observable. It also does not identify the marked source level
with a maximal quaternion order. A
[geometric continuation](ternary-area-and-period-trace.md)
now bounds a separate maximal-order area and proves an
embedded orbifold tube when $`L_*\le1/10`$, retaining
the reversal. Its period trace estimate uses the actual
marked area and curve Sobolev norm; their required control
remains separate.
The [ambient mean and norm bound](exact-auxiliary-ambient-mean.md)
does not supply that restriction estimate.

## Written-proof review

The coordinating and three-flow researchers independently read
the complete actual OP1--OP9 scratch proof and passed its
mathematics and stated scope. The three-flow reviewer also
reread the saved AC arithmetic descent and AC12, and the
relative-unit and packet period conventions. The metric,
centralizer and reversal arguments are explicit; no new
external theorem is imported.

The coordinating and three-flow researchers then read the entire
saved proof, both navigation changes and the local dependency
anchors; both final reviews passed. The three-flow reviewer
also confirmed the corrected coordinate-display row break.
No numerical tests or Lean verification are claimed.
