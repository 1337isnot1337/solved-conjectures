# A positive auxiliary norm identity and modular theta contraction

**Partial research (2026-11-30).** The complete auxiliary theta
vector has an exact positive norm formula in every reciprocal
signature. It gives a real-analytic modular contraction with norm
$`(D_F|N_{F/\mathbb Q}(2-s)|)^{-1/4}`$ and an adjoint source
whose theta lift agrees with the original observable on the
Cartan family. These are modular-variable norm and pointwise
identities. The centered and scalar-mean continuations below
bound the ambient lift for the specified holomorphic cusp
sources; restriction to the marked subgroup remains open.

The comparison strengthens the
[auxiliary-zero slice](all-signature-axis-theta-transfer.md),
using a different explicit background subtraction. The proof is
Euclidean Poisson summation with the saved scalar theta
normalization. The source need not remain automorphically
cuspidal, and the finite-level index is not bounded here.

## 1. The auxiliary trace lattice in arbitrary signature

Keep the [all-signature setup](all-signature-axis-theta-transfer.md#1-the-auxiliary-lattice-and-exact-tensor-factorization):
$`[F:\mathbb Q]=d\ge2`$, $`s=\alpha+\alpha^{-1}`$ and
$`a=2-s\in\mathcal O_F\setminus\{0\}`$. Use

```math
 Q_A(x)=\mathop{\mathrm{Tr}}_{F/\mathbb Q}(ax^2),\qquad
 B_A(x,y)=2\mathop{\mathrm{Tr}}_{F/\mathbb Q}(axy)
 \quad(x,y\in\mathcal O_F).
```

The quadratic form has negative index $`q_A`$. Fix its physical
majorant.
Let $`\Lambda`$ be its Euclidean lattice and $`J`$ the
symmetric orthogonal involution satisfying
$`Q_A(x)=\langle Jx,x\rangle`$. If $`c_A`$ is the
Euclidean covolume and $`\Lambda^*`$ the Euclidean dual, then

```math
 \begin{aligned}
 c_A&=\sqrt{D_F|N_{F/\mathbb Q}(a)|},
 \\ \Lambda_B^\vee&=\tfrac12J\Lambda^*,
 &(\Lambda_B^\vee)^*&=2J\Lambda.
 \end{aligned}
 \tag{AC1}
```

At a complex place the physical scaling contributes a factor
two per pair. This cancels the factor $`2^{-r_2(F)}`$ in the
usual real/imaginary-coordinate Minkowski covolume, verifying
the formula for $`c_A`$ in all signatures.

The extra integrality needed below is

```math
 \langle J\ell,w\rangle
 =\mathop{\mathrm{Tr}}_{F/\mathbb Q}(a\ell w)\in\mathbb Z
 \quad(\ell,w\in\mathcal O_F),
 \qquad \tfrac12\Lambda\subset\Lambda_B^\vee.
 \tag{AC2}
```

This uses the factor two in the entire trace bilinear form;
an arbitrary even lattice need only have an even diagonal.

Write $`\tau=u+iv`$, $`v>0`$. With the
[saved finite-Weil convention](slow-theta-kernel.md#1-quadratic-form-weil-type-and-theta-normalization),

```math
 \Theta_{A,h}(\tau)=v^{q_A/2}
   \sum_{x\in h+\Lambda}
       e^{2\pi iuQ_A(x)-2\pi v|x|^2},
 \qquad h\in\Lambda_B^\vee/\Lambda.
```

Its modular weight is $`k_A=d/2-q_A`$, for the unitary
finite Weil module $`V_A=\mathbb C[\Lambda_B^\vee/\Lambda]`$.

## 2. A positive identity throughout the upper half-plane

Expand the squared vector norm and put
$`\ell=x-y\in\Lambda`$ and $`z=(x+y)/2`$. For fixed
$`\ell`$, AC2 ensures that $`z`$ ranges over
$`\Lambda_B^\vee`$ as $`x`$ does. Also

```math
 Q_A(x)-Q_A(y)=2\langle Jz,\ell\rangle,\qquad
 |x|^2+|y|^2=2|z|^2+|\ell|^2/2.
```

Consequently

```math
 \|\Theta_A(\tau)\|^2
 =v^{q_A}\sum_{\ell\in\Lambda}e^{-\pi v|\ell|^2}
       \sum_{z\in\Lambda_B^\vee}
           e^{-4\pi v|z|^2}e^{4\pi iu\langle Jz,\ell\rangle}.
```

The reciprocal covolume of the inner lattice is $`2^dc_A`$.
Its Gaussian Fourier transform, centered at frequency
$`2uJ\ell`$, contributes $`(4v)^{-d/2}`$, and its dual
vectors are $`2Jw`$, $`w\in\Lambda`$. Poisson summation gives
the exact formula

```math
 \boxed{\displaystyle
 \|\Theta_A(u+iv)\|^2
 =c_Av^{q_A-d/2}\sum_{\ell,w\in\Lambda}
       \exp\!\left[-\pi\left(v|\ell|^2+
                        \frac{|w-u\ell|^2}{ v}\right)\right].}
 \tag{AC3}
```

All rearrangements converge absolutely for every $`v>0`$.
AC2 removed the half-lattice shift before Poisson summation,
so no residual phase occurs. Retaining $`(\ell,w)=(0,0)`$
proves

```math
 v^{k_A}\|\Theta_A(\tau)\|^2\ge c_A
 \qquad(\tau\in\mathbb H).
 \tag{AC4}
```

The full vector never vanishes. In particular,

```math
 \|\Theta_A(i)\|^2=c_A\theta_\Lambda(1)^2,\qquad
 \theta_\Lambda(t)=\sum_{\ell\in\Lambda}e^{-\pi t|\ell|^2}.
 \tag{AC5}
```

This exact identity also records the covolume scale of the
complete discriminant-vector norm.

## 3. The modular right inverse and its weighted norm

For a tensor-valued kernel $`U(\tau)\in V_E\otimes V_A`$,
define

```math
 \mathcal C_A(U)(\tau)=
 \frac{(\mathrm{id}\otimes[z\mapsto
                 \langle z,\Theta_A(\tau)\rangle])U(\tau)
                         }{\|\Theta_A(\tau)\|^2},
 \tag{AC6}
```

with the Hermitian product linear in its first slot.
This is a complex-linear operator in $`U`$ whose coefficients
are real analytic in $`\tau`$. It satisfies
$`\mathcal C_A(f\otimes\Theta_A)=f`$ and has pointwise
operator norm $`\|\Theta_A\|^{-1}`$.

If $`U`$ transforms with weight $`k_C`$ and type
$`\rho_E\otimes\rho_A`$, then $`\mathcal C_A(U)`$ has
weight $`k_C-k_A`$ and type $`\rho_E`$. The numerator's
scalar factor is $`j^{k_C}\overline j^{\,k_A}`$ and the
denominator's is $`|j|^{2k_A}`$; unitarity cancels the
auxiliary Weil action. Half-integral weights use the same
metaplectic square root throughout. This establishes covariance,
not holomorphy.

Set $`k_E=d-q_E`$ and $`k_C=3d/2-q_E-q_A`$.
Then $`k_C-k_A=k_E`$. On any common measurable domain
$`\mathcal D\subset\mathbb H`$, AC4 yields

```math
 \int_{\mathcal D}\|\mathcal C_A(U)\|^2v^{k_E}
                           \frac{du\,dv}{ v^2}
 \le c_A^{-1}
       \int_{\mathcal D}\|U\|^2v^{k_C}\frac{du\,dv}{ v^2}.
 \tag{AC7}
```

This also holds for finite-character Hilbert sums. The norm
constant, with no packet-size or finite-module dimension factor,
is

```math
 c_A^{-1/2}=(D_F|N_{F/\mathbb Q}(a)|)^{-1/4}.
 \tag{AC8}
```

It uses the complete auxiliary vector and has no degree
exponential factor.

## 4. The exact packet remainder being compared

Use the [mandatory finite-data averaging](all-signature-axis-theta-transfer.md#3-canonical-packet-measures-and-the-marked-finite-data):
$`O(A_E)`$ on $`E`$ and $`O(A_E)\otimes1`$ on $`C`$.
The auxiliary lattice is common to all compact packet components
and the negative planes split, so
$`T_{C,\chi}=T_{E,\chi}\otimes\Theta_A`$.
Let $`\delta_\chi`$ indicate the trivial finite character and put

```math
 \begin{aligned}
 R_{E,\chi}&=T_{E,\chi}
               -\delta_\chi v^{q_E/2}e_{0,E},
 \\ \widehat R_{C,\chi}&=T_{C,\chi}
       -\delta_\chi v^{q_E/2}e_{0,E}\otimes\Theta_A.
 \end{aligned}
```

The second line subtracts the entire explicit $`E`$-zero-vector
background. It differs from AT's $`R_C`$, which subtracts
only the total zero vector. With the
[standard-domain norms](all-signature-axis-theta-transfer.md#4-the-signature-independent-weighted-norm-comparison),

```math
 \widehat R_{C,\chi}=R_{E,\chi}\otimes\Theta_A,\qquad
 \boxed{\displaystyle
 \|R_E\|_{k_E}\le(D_F|N_{F/\mathbb Q}(a)|)^{-1/4}
                       \|\widehat R_C\|_{k_C}.}
 \tag{AC9}
```

These remainders need not transform modularly. Their fixed-packet
weighted norms are finite: compact orbit majorants give
exponential cusp decay for $`R_E`$, while $`\Theta_A`$ has
at most polynomial cusp growth.

For a nontrivial character, $`\widehat R_C=R_C=T_C`$.
For the trivial character the difference is an explicit auxiliary
background whose norm is not uniformly bounded here. Substituting
$`R_C`$ for $`\widehat R_C`$ in AC9 requires that additional
estimate.

Full $`O(A_C)`$ averaging can fail to preserve the tensor split.
An automorphic application must retain the marked finite data
or justify the averaging or level change. AC9 neither bounds
$`\widehat R_C`$ nor transfers a geometric theta-lift norm.

## 5. The adjoint source and exact Cartan observable

For a real-analytic modular source $`f`$ of weight $`k_E`$
and type $`\rho_E`$, define

```math
 \mathcal J_Af
   =\frac{v^{-k_A}f\otimes\Theta_A}{\|\Theta_A\|^2}.
 \tag{AC10}
```

This includes the holomorphic cusp source used in
[GN1](slow-theta-norm.md#1-the-classical-adjoint-and-its-domain).
The scalar $`v^{-k_A}/\|\Theta_A\|^2`$ is modular invariant;
thus $`\mathcal J_Af`$ has weight $`k_C`$ and tensor Weil
type. AC4 implies

```math
 \|\mathcal J_Af\|_{k_C}
          \le c_A^{-1/2}\|f\|_{k_E}.
 \tag{AC11}
```

If $`f`$ has exponential cusp decay, its extended source
has the same property up to polynomial factors. Holomorphy is
not asserted. Exponential cusp decay also does not imply that
the full unipotent constant term vanishes identically.
Automorphic cuspidality is unproved, so GN's cuspidal-source
norm bound cannot simply be applied.

Use the same classical antilinear theta pairing as GN, with no
additional lift normalization:

```math
 \mathcal B_Lf(Z)=\int_{\mathcal F}
       \langle\Theta_L(\tau,Z),f(\tau)\rangle
                        v^{k_L}\frac{du\,dv}{ v^2}.
```

Both relevant integrals converge absolutely at every fixed
negative plane when $`f`$ has the stated cusp decay.
At split planes, tensor factorization cancels the complete
auxiliary norm:

```math
 \boxed{\displaystyle
 \mathcal B_C(\mathcal J_Af)(Z_E\perp Z_A)
                       =\mathcal B_Ef(Z_E).}
 \tag{AC12}
```

The identity holds pointwise along the Cartan family and hence
for its probability periods. It specifies a ternary observable
with exactly the original period and a controlled modular source
norm. The [centered geometric continuation](centered-noncuspidal-theta-lift.md#5-the-exact-auxiliary-source-in-every-reciprocal-signature)
now bounds its ambient Haar norm after subtracting the actual
geometric mean. For holomorphic cusp sources of positive
compact weight and $`d\ge5`$, the
[mean continuation](exact-auxiliary-ambient-mean.md) also bounds
that scalar and hence the complete ambient norm. The curve
restriction and its period remain uncontrolled.

For arithmetic descent, retain the finite tensor data. Take the
finite-index subgroup of the full lattice stabilizer fixing the
source function $`\mathcal J_Af`$ in the finite discriminant
representation. If $`f`$ is $`O(A_E)`$-invariant, this
subgroup contains the integral norm-one torus stabilizer:
that stabilizer acts on $`A_E`$ and trivially on $`A_A`$.
The level choice therefore retains the original torus period.
Its index is not uniformly bounded. Full $`O(A_C)`$ source
averaging would generally change AC12.
For Salem inputs, the [marked ternary period](primitive-ternary-period.md)
is exactly $`L_*`$ on the primitive oriented orbit at this
source level. Its axis normalizer contains an explicit
integral reversal; the normalizer quotient has length
$`L_*/2`$. The result does not give a marked-level area
or collar estimate.

The centered continuation includes this source's continuous
part and retains explicit degree and discriminant factors,
with no additional ambient source-level index. The mean
continuation retains the original possibly indefinite auxiliary
and the exact pointwise observable. Restriction to the smaller
marked arithmetic quotient remains to be controlled. No
Cartan-period upper bound or Mahler gap follows here.
The [Sobolev continuation](auxiliary-sobolev-contraction.md)
controls every fixed modular derivative order of this source
with polynomial degree cost and the same covolume gain.
It does not supply the remaining geometric restriction estimate.

For Salem inputs, a separate
[positive holomorphic source](positive-auxiliary-holomorphic-source.md)
has controlled Petersson norm and zero ambient mean. Its
restricted harmonic projection is the original theta lift.
That construction uses a holomorphic-space adjoint and retains
the remaining restriction components as a separate obligation.

## Written-proof review

On 2026-11-30 the Mahler and three-flow researchers independently
read the coordinating researcher's actual AC1--AC9 proof and
AC10--AC12 extension. Both mathematical reviews passed. They
checked the trace half-integrality, every Poisson factor,
modular covariance, weighted norms, antilinear lift identity,
and finite-level preservation of the torus probability period.
The source regularity and cusp-decay versus cuspidality distinction
were made explicit as both reviewers requested.
The proof uses the saved theta and packet conventions and
Euclidean Poisson summation; no new external theorem is imported.
The coordinating and three-flow researchers then read the complete
saved proof, both navigation diffs and local anchors; both final
reviews passed. The quadratic form's negative index was distinguished
explicitly from its positive majorant in the final wording.
No numerical tests or Lean verification are claimed.
