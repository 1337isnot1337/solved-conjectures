# Salem subgroup escape and broad unipotent averaging

This supporting note treats Salem inputs of degree at least four.
It classifies the connected rational subgroups containing the Salem
isometry and constructs a unipotent direction with a uniform angle
from every proper connected rational subgroup normalized by it.
For that same direction, exact compact-phase averaging retains a
relative-unit contribution of logarithmic size under a broad Gaussian.
The resulting large-scale additive discrepancy target is stated
explicitly and remains unproved. These results do not establish a
Salem gap or reduce full Lehmer to the Salem case.

## 1. The classical Salem torus

Let $`\alpha>1`$ be Salem of degree $`2d\ge4`$, and put

```math
 E=\mathbb Q(\alpha),\quad F=\mathbb Q(\alpha+\alpha^{-1}),
 \quad \iota(\alpha)=\alpha^{-1},\quad
 Q(x)=\mathop{\mathrm{Tr}}_{F/\mathbb Q}(x\iota x).
 \tag{SG1}
```

Thus $`[E:F]=2`$, $`F`$ is totally real, and $`Q`$ has signature
$`(2d-1,1)`$. Let $`G=SO(E,Q)`$ over $`\mathbb Q`$, let
$`C`$ be multiplication by $`\alpha`$, and let

```math
 T=\mathop{\mathrm{Res}}_{F/\mathbb Q}
       R^1_{E/F}\mathbb G_m\subset G.
 \tag{SG2}
```

This is a maximal torus of dimension $`d`$. Choose one conjugate
$`\alpha_i`$ from each reciprocal pair, with $`\alpha_0=\alpha`$.
The standard Salem independence argument gives

```math
 \prod_{i=0}^{d-1}\alpha_i^{n_i}\text{ a root of unity}
       \quad\Longrightarrow\quad n_i=0\text{ for every }i.
 \tag{SG3}
```

Indeed, for any fixed $`i`$, apply a Galois automorphism carrying
$`\alpha_i`$ to $`\alpha`$. Every other selected reciprocal pair
then maps to a compact pair, so taking absolute values gives
$`\alpha^{n_i}=1`$. This proves (SG3). We use this as a classical
Salem fact; the independent-angle description of the power
distribution is recalled, with attribution to Salem, in
[Smyth, Section 3.4](https://arxiv.org/pdf/1408.0195v3).

Characters of $`T_{\overline{\mathbb Q}}`$ are the monomials in
these $`d`$ coordinates. Hence (SG3) proves that $`C`$ is Zariski
dense in $`T`$. It also proves that the compact factor of $`C`$
has dense powers in

```math
 T(\mathbb R)^0=A\times M,\qquad
 A\simeq\mathbb R_{>0},\qquad M\simeq(S^1)^{d-1}.
 \tag{SG4}
```

Choose an integral arithmetic subgroup
$`\Gamma\subset SO(O_E,Q)\cap G(\mathbb R)^0`$ containing $`C`$;
the full integral group in the identity component is one choice.
Consequently the compact-holonomy probability of the
[saved dynamics interface](cartan-dynamics-interface.md#an-invariant-measure-retaining-compact-holonomy) is full Haar measure on $`M`$. Together with the original
logarithmic period $`L=\log\alpha`$, it is Haar probability on the closed
torus orbit. The parameter space $`(A\times M)/\langle C\rangle`$
is compact; any further arithmetic identifications simply push this
probability to the same closed orbit. No power of $`C`$ is taken to
remove compact rotations.

## 2. All connected rational subgroups containing C

**Claim.** Every connected $`\mathbb Q`$-algebraic subgroup
$`H\subset G`$ containing $`C`$ is of the form

```math
 H=\mathop{\mathrm{Cent}}_G(K)^0
   =\mathop{\mathrm{Res}}_{K/\mathbb Q}SO(E,Q_K),
 \qquad Q_K(x)=\mathop{\mathrm{Tr}}_{F/K}(x\iota x),
 \tag{SG5}
```

for a unique intermediate field $`\mathbb Q\subset K\subset F`$.
Write $`e=[F:K]`$. Its unique noncompact real factor is
$`SO(2e-1,1)`$; all other real factors are compact $`SO(2e)`$.
For $`e=1`$, (SG5) is $`T`$; for $`K=\mathbb Q`$, it is $`G`$.
If $`F`$ has no proper intermediate fields, these are the only two
possibilities.

Here is a proof in the given representation. Multiplication by
$`\alpha`$ acts irreducibly on the rational space $`E`$, so $`H`$
does too. The fixed space of its unipotent radical is nonzero and
$`H`$-stable, and therefore is all of $`E`$. Faithfulness makes that
radical trivial; $`H`$ is reductive in characteristic zero. Also
$`T\subset H`$ by Zariski density. These standard representation
facts can be found in
[Milne, Algebraic Groups, Lemma 19.16, Proposition 19.17 and
Theorem 22.42](https://www.jmilne.org/math/Books/iAG2022.pdf).

Over a splitting field, label the reciprocal coordinates by
$`\{i+,i-\}`$. The ambient roots relative to $`T`$ are
$`\pm e_i\pm e_j`$ for $`i\ne j`$, with one-dimensional root
spaces. Since $`H`$ is reductive and contains $`T`$, its Lie algebra
consists of the torus algebra and a symmetric subset of these root
spaces, closed under addition whenever the sum is an ambient root.
The relevant brackets are nonzero in characteristic zero. This is
the usual orthogonal root-matrix calculation; see Milne, Section 21a,
the $`D_n`$ example and Summary 21.99, and Theorem 23.71. The same
matrices cover $`d=2,3`$ without using simplicity of $`D_d`$.

Make a graph on the reciprocal pairs: join $`i,j`$ when one selected
root has support $`\{i,j\}`$. Galois invariance makes its connected
components a block system for the transitive action on the embeddings
of $`F`$. In particular all components have the same size, say
$`e`$. Actual complex conjugation fixes $`e_0`$ and negates every
$`e_j`$ with $`j>0`$. If the graph has an edge, transitivity puts
an edge at $`0`$. Conjugation then changes a root
$`e_0-e_j`$ into $`e_0+e_j`$, after changing its sign if needed.
Both signs of both roots are present. Thus this edge carries its
full $`D_2`$ root set.

Full pairs propagate along a connected component. If all four roots
on $`\{i,j\}`$ are present and a root on $`\{j,k\}`$ is present,
adding suitable roots and then their negatives gives all four roots
on $`\{i,k\}`$, and then all four on $`\{j,k\}`$. Induction along
a spanning tree gives the full $`D_e`$ root set on the component of
$`0`$; Galois transport gives it on every component. When there are
no edges, the Lie algebra is just that of $`T`$.

The subalgebra of $`F\otimes\overline{\mathbb Q}`$ consisting of
functions constant on these blocks descends to a rational subalgebra
$`K\subset F`$. It is a field because $`F`$ is a field. Its degree
is the number of blocks, so $`[F:K]=e`$. Over the splitting field,
$`\mathop{\mathrm{Cent}}_G(K)^0`$ has exactly the torus and root
spaces just obtained, proving the first equality in (SG5). The
block partition also proves uniqueness. In the edge-free case the
block-constant algebra is $`F`$; it should not be replaced by the
full commutant of $`T`$ in $`\mathop{\mathrm{End}}_{\mathbb Q}(E)`$,
which is $`E`$.

For the second equality, a $`K`$-linear transformation preserving
the rational trace of the $`K`$-bilinear form associated with
$`Q_K`$ preserves that form itself: insert each scalar
$`a\in K`$ in one argument and use nondegeneracy of the trace
pairing. The identity component selects determinant one on every
$`K`$-embedding block. At the distinguished embedding of $`K`$,
exactly one of the $`e`$ trace embeddings is the expanding Salem
one, giving signature $`(2e-1,1)`$; all other blocks are positive.

## 3. One direction with a uniform Lie algebra angle

Use real coordinates orthonormal for the Cartan majorant, with

```math
 Q=\xi^2+|Y|^2-\zeta^2=XZ+|Y|^2,
 \qquad X=\xi+\zeta,\quad Z=\xi-\zeta,
 \quad Y=\bigoplus_{j=1}^{d-1}Y_j,\quad Y_j\in\mathbb R^2.
 \tag{SG6}
```

Choose $`v=\bigoplus v_j`$ with
$`|v_j|^2=1/(d-1)`$. Thus $`|v|=1`$. Define

```math
 u_v(s):(X,Y,Z)\longmapsto
       (X,Y+sXv,Z-2s\langle v,Y\rangle-s^2X).
 \tag{SG7}
```

This is an orthogonal unipotent one-parameter group. In the ordered
coordinates $`(\xi,\zeta,Y)`$ its generator is

```math
 N_v(\xi,\zeta,Y)
     =(-\langle v,Y\rangle,\langle v,Y\rangle,(\xi+\zeta)v),
 \qquad \|N_v\|_{\rm F}^2=4.
 \tag{SG8}
```

Here $`\|\cdot\|_{\rm F}`$ is the ordinary Frobenius matrix norm
in these orthonormal real coordinates, not the indefinite Killing
form. For a subgroup (SG5), let $`B`$ be the block containing the
distinguished Salem pair. It contains exactly $`e-1`$ compact
embedding planes. The Frobenius projection of $`N_v`$ to
$`\mathop{\mathrm{Lie}}H(\mathbb R)`$ is $`N_{v_B}`$: all matrix
entries coupling the boost plane to a different block are
orthogonal to this block-diagonal Lie algebra. Consequently

```math
 \frac{\mathop{\mathrm{dist}}_{\mathrm F}
          (N_v,\mathop{\mathrm{Lie}}H(\mathbb R))}
      {\|N_v\|_{\rm F}}
   =\sqrt{\frac{d-e}{d-1}}\ge\frac1{\sqrt2}
       \qquad(H\ne G).
 \tag{SG9}
```

Indeed $`K\ne\mathbb Q`$ gives $`e\le d/2`$; the torus case
$`e=1`$ has ratio one. Formula (SG9) remains true after every
$`M`$-rotation of $`v`$, since those rotations preserve each
$`|v_j|`$. Thus no proper connected rational subgroup containing
$`C`$ contains $`u_v(\mathbb R)`$. More generally the rational
algebraic hull of $`C`$ and $`u_v(s_0)`$, for any real
$`s_0\ne0`$, is $`G`$: its identity component contains $`T`$
and the real unipotent one-parameter group, by the Zariski closures
of their powers, so (SG9) applies.

The same distance bound applies to every proper connected rational
subgroup $`H`$ normalized by $`C`$, even when $`C\notin H`$.
Indeed its algebraic normalizer contains the Zariski closure $`T`$
of $`C`$. The product $`TH`$ is therefore a connected rational
algebraic group, and $`H`$ is normal in $`TH`$. If a nontrivial
$`H`$ gave $`TH=G`$, it would be a proper positive-dimensional
normal subgroup of $`G`$. This is impossible: the real Lie algebra
$`\mathfrak{so}(2d-1,1)`$ is simple for every $`d\ge2`$,
including $`\mathfrak{so}(3,1)`$. Thus $`TH`$ is proper, and
distance to $`\mathop{\mathrm{Lie}}H`$ is at least distance to
$`\mathop{\mathrm{Lie}}(TH)`$, to which (SG9) applies. The trivial
subgroup has distance ratio one. This corollary concerns exact
normalization; it is not a quantitative assertion about approximate
normalizers.

## 4. Exact unit retention under a broad Gaussian

Continue with the same balanced direction $`v`$. In fact the
calculation in this section applies to any Euclidean unit vector in
the compact positive space. On the arithmetic frame quotient put

```math
 \mathcal C_d(g)=\frac12\sum_{\substack{x\in O_E\\Q(x)=d}}
                 e^{-2d|\pi_-g^{-1}x|^2},
 \qquad F_d=\frac{\sqrt d}{\omega}\mathcal C_d,
 \qquad P_RF(g)=\mathbb E_{s\sim N(0,R^2)}F(gu_v(s)).
```

Here $`\omega`$ is the torsion order of the relative norm-one unit
group and $`R>0`$. That group has rank one. Its primitive logarithmic
period $`L_*`$ satisfies $`L/L_*\in\mathbb Z_{>0}`$. These conventions,
including the oriented factor $`1/2`$, are those of the
[saved relative-unit unfolding](relative-unit-logarithms.md#exact-kernel-and-unfolding).
Let $`U_R`$ denote the retained relative-unit subseries of
$`\mu(P_RF_d)`$. All other terms are nonnegative.

After changing the overall sign of a relative unit if necessary, at
displacement $`t`$ its primary coordinates are $`X=e^t,Z=e^{-t}`$
and every compact block has $`|Y_j|=1`$. With
$`\eta=\langle v,Y\rangle`$, full compact holonomy gives

```math
 \mathbb E_M\eta=0,\qquad
 \mathbb E_M\eta^2=\frac12\sum_j|v_j|^2=\frac12.
```

Haar invariance removes every fixed unit phase before unfolding.
The opposite primary sign gives the same integral, by changing the
overall sign and using the even Gaussian. The inverse action in
(SG7) gives the increasing, onto change of variable

```math
 \zeta_s(t)=\frac{(1+s^2)e^t-e^{-t}}2-s\eta,
 \qquad
 dt=\frac{d\zeta}{\sqrt{1+s^2+(\zeta+s\eta)^2}}.
```

Nonnegative Tonelli and the primitive-unit unfolding therefore give
the exact identity

```math
 U_R=\frac{\sqrt d}{2L_*}\,
       \mathbb E_s\mathbb E_M
       \int_{\mathbb R}
       \frac{e^{-2d\zeta^2}}
            {\sqrt{1+s^2+(\zeta+s\eta)^2}}\,d\zeta.
 \tag{BR1}
```

Torsion cancels against the normalization of $`F_d`$. The original
period and the number $`L/L_*`$ of primitive translates cancel
exactly as in the saved unfolding; no disjointness of unit windows
is assumed. The upper bound below also proves finiteness of this
subseries.

Let $`Z_0`$ be an independent centered Gaussian of variance
$`1/(4d)`$. Normalize the integral in (BR1) by
$`\sqrt{\pi/(2d)}`$. Convexity of $`x\mapsto x^{-1/2}`$ and the
phase moments imply, for every real $`s`$,

```math
 \mathbb E_M\mathbb E_{Z_0}
     [1+s^2+(Z_0+s\eta)^2]^{-1/2}
 \ge [1+1/(4d)+(3/2)s^2]^{-1/2}
 \ge \sqrt{\frac23}\,(1+s^2)^{-1/2}.
 \tag{BR2}
```

The same integrand is at most $`(1+s^2)^{-1/2}`$. Consequently,
with $`A(R)=\mathbb E_{s\sim N(0,R^2)}(1+s^2)^{-1/2}`$,

```math
 \frac{\sqrt{\pi/3}}{2L_*}A(R)
       \le U_R\le
 \frac{\sqrt{\pi/2}}{2L_*}A(R).
 \tag{BR3}
```

On $`0\le s\le R`$ the Gaussian density's exponential factor is
at least $`e^{-1/2}`$, giving
$`A(R)\ge\sqrt{2/\pi}\,e^{-1/2}\mathop{\mathrm{arsinh}}(R)/R`$.
In particular the full positive shell satisfies

```math
 \mu(P_RF_d)\ge
 \frac{\kappa\,\mathop{\mathrm{arsinh}}R}{R L_*}
 \ge\frac{\kappa\,\mathop{\mathrm{arsinh}}R}{R L},
 \qquad \kappa=\frac{e^{-1/2}}{\sqrt6}.
 \tag{BR4}
```

For $`R\ge1`$ there is also the elementary upper estimate

```math
 A(R)\le
 \sqrt{\frac2\pi}\,\frac{\mathop{\mathrm{arsinh}}R+e^{-1/2}}R.
 \tag{BR5}
```

To see this, use the density bound one on $`[0,R]`$. On
$`[R,\infty)`$, use $`(1+s^2)^{-1/2}\le1/s`$ and set
$`y=s/R`$; the remaining integral is at most
$`\int_1^\infty y e^{-y^2/2}\,dy=e^{-1/2}`$.
Thus $`U_R`$ is comparable, with absolute constants, to
$`\log(2R)/(R L_*)`$ for $`R\ge1`$. The calculation is for one
root parameter; it does not replace that law by a Gaussian on the
whole horospherical group.

## 5. A precise large-scale discrepancy target

In degree $`2d\ge6`$, the
[exact component Haar identity](orthogonal-haar-mean.md#1-the-shell-and-the-exact-mean)
applies to every probability law on the real orthogonal group.
Writing $`m_X`$ for Haar probability on the chosen component,

```math
 m_X(P_RF_d)=m_X(F_d)=:I_d.
```

At a fixed measure ceiling $`\alpha\le B_0`$, the saved bound has
the form $`I_d\le K_{B_0}`$ times a fixed polynomial in $`d`$
times $`\rho^d`$, where $`\rho=2\pi e/21.8<1`$.
Put $`c_0=-(\log\rho)/2>0`$ and $`R_d=e^{c_0d}`$.

A sufficient new estimate, **not proved here**, is

```math
 \mu(P_{R_d}F_d)\le I_d+\frac{A d}{R_d},
 \tag{BR6}
```

with $`A`$ absolute, or depending only on the fixed ceiling
$`B_0`$. It is enough to establish this at $`R_d`$, not at all
scales. Indeed, combining (BR4) and (BR6) gives

```math
 L\ge
 \frac{\kappa\,\mathop{\mathrm{arsinh}}R_d}{R_d I_d+A d}
 \ge \frac{\kappa c_0}{A+R_d I_d/d}.
 \tag{BR7}
```

The denominator is uniformly bounded, and $`R_dI_d/d\to0`$ as
$`d\to\infty`$. Thus (BR6) would give a uniform Salem gap; the
finitely many small degrees are handled by bounded-degree finiteness,
and inputs above $`B_0>1`$ already have a gap. This target permits
a linear degree cost in the error coefficient. It does not ask for
an absolute discrepancy bound at fixed root width.

The unbounded Gaussian-shell test, the singular initial measure,
the rate $`1/R_d`$, and the uniform dependence on the varying field
and dimension remain to be controlled. The classification and
(SG9) identify proper subgroups already containing, or normalized
by, the Salem isometry. They do not give that exact relation for
groups appearing in a near-focusing alternative.


### A discriminant-sensitive scale

This extends the sufficient-condition calculation BR6–7, not the unproved dynamics estimate. Keep the Salem assumptions, degree $`2d\ge6`$, and fixed ceiling $`\alpha\le B_0`$. Put $`D=|D_E|`$, $`\theta=\log2/\log3`$, $`a_0=3+4\theta`$ and

```math
 h_D=1+\log D,\qquad
 \delta_D=\frac12-\frac{\log(2\pi e)}{2\log21.8}>0.
```

The [pre-Odlyzko continuum estimate (C3)](null-free-shell.md#6-a-uniform-continuum-level-volume-in-every-signature)
and [density bound (LD9)](null-free-shell.md#charging-low-rank-primes-to-the-discriminant),
together with the exact component mean, give

```math
 I_d\le K_{B_0}\,d^{a_0}
          \frac{(2\pi e)^d}{\sqrt D\sqrt{2d-1}}.
```

Here the saved local-density bound uses the discriminant upper bound to replace its small positive discriminant exponent by a polynomial in degree; no new local-density assertion is required. Odlyzko's unconditional inequality $`D\ge21.8^{2d}e^{-70}`$ gives

```math
 d\le\frac{\log D+70}{2\log21.8},\qquad
 \frac{(2\pi e)^d}{\sqrt D}
 \le \exp\!\left(\frac{35\log(2\pi e)}{\log21.8}\right)
               D^{-\delta_D}.
```

Absorbing constants and dropping the favorable square-root denominator yields

```math
 I_d\le K'_{B_0}\,h_D^{a_0}e^{-\delta_D h_D}.
 \tag{DS1}
```

Set $`R_D=e^{\delta_D h_D/2}`$. A sufficient estimate, **not proved**, is

```math
 \mu(P_{R_D}F_d)\le I_d+\frac{A h_D}{R_D},
 \tag{DS2}
```

with $`A`$ depending at most on $`B_0`$. The proved unit lower bound BR4 implies

```math
 L\ge\frac{\kappa\log R_D}{R_D I_d+A h_D}
   =\frac{\kappa\delta_D}{2(A+R_D I_d/h_D)}.
 \tag{DS3}
```

By DS1, the last denominator term is bounded by
$`K'_{B_0}h_D^{a_0-1}e^{-\delta_D h_D/2}`$, uniformly bounded for $`h_D\ge1`$ and tending to zero as $`D\to\infty`$. Hence DS2 would prove a uniform Salem gap in the stable range; the remaining degree-four inputs are covered by bounded-degree finiteness. This allows an error coefficient of order $`\log D`$ and a scale that is a fixed small power of the discriminant. It does not establish DS2, control a return-map height, or extend the Salem calculation to other reciprocal signatures.

## 6. Scope and source comparison

Containment of a closed homogeneous submanifold through the basepoint
of the entire torus orbit gives tangent containment of
$`T(\mathbb R)^0`$ and hence algebraic containment of $`T`$.
If its defining group is a connected rational subgroup, (SG5) and
(SG9) apply; exact $`C`$-normalization also suffices for the angle bound.
A unipotent arc merely lying near a homogeneous orbit
does not give this containment. A quantitative argument connecting
that near-focusing alternative to the original torus is still needed.
The classification and balanced phase argument use the Salem
signature and do not cover a general reciprocal input.

The bounded literature comparison used
[Emery--Ratcliffe--Tschantz, Theorem 1.1 and Theorem 6.3](https://arxiv.org/pdf/1506.03727)
and [Chu--Murillo, v2, Theorem A and its introductory field conditions](https://arxiv.org/pdf/2506.20552v2).
They give field-of-definition constraints and realizations in
hyperbolic dimensions at least $`2[F:K]-1`$, including multiple
commensurability classes in the latter paper. Those statements are
reused context, not new claims here. They do not state the above
classification of all connected rational subgroups in this fixed
minimal trace representation, or its Frobenius-angle calculation.
The campaign's existing trace-field/degree-reduction notes and
Salem conjugate-independence argument were also checked for overlap.
This was a bounded source check, not an exhaustive novelty claim.

The closest effective-dynamics results do not supply (BR6) with its
required hypotheses and uniformity. [Lindenstrauss--Margulis--Mohammadi--Shah,
arXiv:1904.00290v2, Theorem 1.4](https://arxiv.org/pdf/1904.00290v2)
gives effective avoidance alternatives for unipotent arcs on arithmetic
quotients. Its exponents depend on the matrix dimension, and another
constant depends on the group and lattice. The alternatives include a
proper rational group of controlled height and near-invariance in an
exterior representation. Formula (SG9) controls groups exactly normalized
by $`C`$; it does not identify every group in that alternative as such.

[Lindenstrauss--Margulis--Mohammadi--Shah--Wieser,
arXiv:2410.19305v1, Theorem 1.1](https://arxiv.org/pdf/2410.19305v1)
requires a perfect rational group, a thick base point, and a sufficiently
large set of returns with controlled displacements almost preserving a
given Lie subalgebra. Its conclusion gives proper-group or normal-group
alternatives. The constants retain dimension and quotient dependence.
Neither those return hypotheses nor a uniform passage from approximate
normalization to the exact normalization used above is established here.

[Sarkar, arXiv:2506.06948v3, Theorem 1.4 and Theorem 7.3](https://arxiv.org/pdf/2506.06948v3)
treats translates of $`AM^\circ`$-orbits with periodic $`A`$-orbit,
including $`SO(n,1)^\circ`$. In that source $`M^\circ`$ is the full
compact centralizer, which here is $`SO(2d-2)`$; the phase torus in
(SG4) is $`(S^1)^{d-1}`$. The initial closed torus orbit does not
provide the required periodic $`A`$-orbit. The theorem also uses
compactly supported smooth tests and quotient-dependent rates and
constants. It therefore does not directly apply to the varying-field,
varying-degree Gaussian-shell problem (BR6).

There is a legitimate alternative compact enlargement. Put
$`M_{\rm full}=SO(2d-2)`$ and
$`\widetilde\mu=\mu*\mathop{\mathrm{Haar}}(M_{\rm full})`$.
Since $`A`$ commutes with $`M_{\rm full}`$ and
$`C=a_Lm_C\in\Gamma`$, the twisted parameter domain
$`[0,L]\times M_{\rm full}`$ gives a compact closed
$`AM_{\rm full}`$-orbit. The measure $`\widetilde\mu`$ is its
Haar probability. The base test $`F_d`$ is invariant under the full
maximal compact group, so $`\widetilde\mu(F_d)=\mu(F_d)`$.
For a relative unit, full rotations make $`Y`$ uniform on the sphere
of radius $`\sqrt{d-1}`$ in $`\mathbb R^{2d-2}`$. Thus
$`\mathbb E\eta=0`$ and $`\mathbb E\eta^2=1/2`$ still hold,
and the same unfolding proves (BR1)–(BR7) for this alternative
measure. It retains $`A`$-invariance but does not establish
$`A`$-periodicity. Arbitrary $`M_{\rm full}`$-rotations also
need not preserve the balanced block norms in (SG9); the pointwise
escape assertion is not transferred to those enlarged phases.

## Written-proof review

On 2026-11-30 the coordinating reviewer and an independent reviewing
agent passed the final integrated file, its dependency links and the
README summary. Their actual-file reviews covered (SG1)–(SG9), the
exact-normalization corollary, (BR1)–(BR7), and the optional full-compact
enlargement. They also checked the cited algebraic-group, Salem and
dynamics source statements and the distinction between the proved
lower bounds and the unproved discrepancy target. The broad-Gaussian
calculation additionally received a separate actual-draft review.
These are written mathematical reviews; no Lean verification or
numerical test is claimed.

On the same date the coordinating and independent reviewers passed
the final integrated (DS1)–(DS3) continuation, its saved continuum
and local-density dependencies, and the revised README summary.
This review retains the unproved status of the discriminant-scale
discrepancy estimate.
