# Minimal modular sources preserving the exact theta periods

Orthogonally removing the kernel of the original theta lift gives a
canonical modular source with the same packet periods and no larger
Petersson norm. This avoids assuming that its auxiliary curve extension
annihilates every original kernel direction. The remaining relative
restriction norm is an explicit positive-operator quotient; it has no
uniform bound here. The modular construction covers the saved positive
reciprocal weights, while the marked compact curve application is
Salem-only.

## 1. The actual operator domains

Let the reciprocal trace lattice have rank $`2d`$, $`d\ge5`$,
positive compact weight $`k>0`$, and the saved convergent theta
setup. Work in the finite-dimensional Petersson Hilbert space
```math
 \mathscr S=S_k(\rho_E)^{O(A_E)}.
```
For weights one and two use the [cusp-source theorem and coefficient
representer](low-weight-theta-norm.md#2-a-coefficient-estimate-valid-in-every-positive-weight). For larger
weights use the [classical adjoint](slow-theta-norm.md#1-the-classical-adjoint-and-its-domain). Inner products are linear in their first argument.

Let $`\mathcal H_E`$ be the Haar-probability $`L^2`$ space of one
connected real arithmetic component of the $`E`$-orthogonal
quotient. The saved adjoint lift is the bounded antilinear map
```math
 B:\mathscr S\longrightarrow\mathcal H_E,\qquad
 Bf=\mathcal B_E f.
 \tag{KS1}
```
The [all-signature component continuation](all-signature-theta-norm.md#1-extending-the-adjoint-norm) identifies the norm of $`Bf`$
on every relevant genus component with the same norm. Thus a
zero $`Bf`$ on the chosen component means a zero lift on all
these components. The smoothness already proved for the lift
upgrades almost-everywhere zero to pointwise zero.

Use the [exact auxiliary identity](positive-auxiliary-theta-contraction.md#5-the-adjoint-source-and-exact-cartan-observable). For the original auxiliary $`a=2-s`$, the linear modular extension
$`\mathcal J_A`$ and the antilinear ambient lift satisfy
```math
 \mathcal B_C(\mathcal J_A f)(Z_E\perp Z_A)=Bf(Z_E).
 \tag{KS2}
```
This is equality on the split-plane locus. In the Salem realization
that locus contains every marked packet axis. It is not the whole
ternary curve. KS2 alone does not imply
```math
 \ker B\subseteq
 \ker\bigl(\mathop{\mathrm{Res}}_{Y}\mathcal B_C\mathcal J_A\bigr).
 \tag{KS3}
```
No proof or counterexample to KS3 is claimed here.

## 2. A common finite level must be retained

Retain the [actual source-fixer convention](torus-packet-curve-axes.md#1-the-finite-data-and-the-union-of-marked-curves). To compare all sources in $`\mathscr S`$ on one marked Salem curve
union, take the subgroup of the integral ternary lattice stabilizer
which fixes $`\mathcal J_A f`$ for every $`f\in\mathscr S`$.
It is open of finite index because the discriminant representation
has finite image. Denote it $`K_H^{\rm com}`$.

The full integral norm-one torus compact belongs to this group:
its action on the $`E`$ factor lies in $`O(A_E)`$, while it acts
trivially on the auxiliary factor. The signed reversal is also
included by the [signed-reversal argument](primitive-ternary-period.md#5-the-explicit-reversal-and-its-sign). Therefore the exact packet,
primitive period, inversion fibers and AP multiplicities are
unchanged at this common level.

An individual source might have a larger accidental stabilizer.
Passing to the common level can then increase the physical area;
no index bound is asserted. Alternatively, if the chosen $`K_H`$
already fixes the entire source space, retain that exact $`K_H`$.
No probability-to-area factor is discarded.

On the compact marked Salem curve union $`Y`$ at this level, put
```math
 U f=\mathop{\mathrm{Res}}_{Y}\mathcal B_C(\mathcal J_A f).
```
Absolute convergence and fixed geometric differentiation make
$`Uf`$ smooth. For every fixed real $`s\ge0`$, this is an antilinear
map from the finite-dimensional space $`\mathscr S`$ to
$`H^s(Y,\mathrm{prob})`$. These curve statements use the Salem
compact ternary realization; the modular projection below does not.

## 3. Orthogonal removal of the invisible source directions

Define
```math
 N=\ker B,\qquad W=N^\perp,\qquad P_W:\mathscr S\to W.
```
Since $`B`$ is antilinear, $`N`$ is a complex linear subspace.
For every $`f\in\mathscr S`$, let $`f^\theta=P_Wf`$. Then
```math
 Bf^\theta=Bf,\qquad
 \|f^\theta\|_{\rm Pet}\le\|f\|_{\rm Pet}.
 \tag{KS4}
```
Moreover $`f^\theta`$ is the unique Petersson-minimal representative
of the affine fiber $`\{g:Bg=Bf\}`$: every such $`g`$ has the
orthogonal decomposition $`g=f^\theta+n`$, $`n\in N`$.

KS2 and the component equality give
```math
 \mu_c\,U f^\theta=\mu_c\,U f
       =\mu_c\,Bf
 \quad\text{for every packet component }c.
 \tag{KS5}
```
Here the last term uses the original $`E`$-axis identification.
Thus replacing $`f`$ by $`f^\theta`$ preserves the entire packet
period vector, not merely its mean or one character.

If $`Bf=0`$, then $`f^\theta=0`$ and its new curve extension is zero.
No kernel inclusion for the original $`U`$ is needed. The replacement
may change the function away from the packet axes, including its
curve mean and other curve spectral coefficients.

## 4. The selected coefficient source retains its norm bound

Let $`Q_d\in\mathscr S`$ be the Riesz vector for the zero-discriminant
component's coefficient of index $`d`$:
```math
 \langle g,Q_d\rangle_{\rm Pet}=a_g(0,d).
```
The coefficient functional is $`O(A_E)`$-invariant, so the Riesz
vector belongs to the stated invariant source space. Put
```math
 Q_d^\theta=P_WQ_d.
```
Then
```math
 \begin{aligned}
 BQ_d^\theta&=BQ_d,
 \\ \langle g,Q_d^\theta\rangle_{\rm Pet}&=a_g(0,d)
                       &&(g\in W),
 \\ \|Q_d^\theta\|_{\rm Pet}^2
             &=a_{Q_d^\theta}(0,d)
               \le\|Q_d\|_{\rm Pet}^2.
 \end{aligned}
 \tag{KS6}
```
The [saved exact scalar](all-signature-theta-norm.md#2-the-coefficient-representative), with its [low-weight counterpart](low-weight-theta-norm.md#4-the-full-low-weight-eigenprojection), multiplying $`BQ_d`$ to give the chosen
shell projection is therefore unchanged.

Every saved upper bound expressed solely through the Petersson
norm of the modular source remains available: AC11, the [fixed-order modular bound](auxiliary-sobolev-contraction.md#5-the-exact-source-extension-on-modular-sobolev-spaces) for a holomorphic source, the [centered ambient estimate](centered-noncuspidal-theta-lift.md#5-the-exact-auxiliary-source-in-every-reciprocal-signature),
and the [scalar mean estimate](exact-auxiliary-ambient-mean.md#4-the-mean-and-the-complete-ambient-norm) can be applied to $`Q_d^\theta`$
with the old bound for $`\|Q_d\|`$.
This does not assert that orthogonal projection contracts arbitrary
weighted modular norms, or that the actual curve norm decreases.

The construction works for all positive compact weights in the
saved reciprocal-signature range. For weight zero the selected
theta channel already vanishes. It creates no new higher-rank
packet or ternary-curve realization outside the Salem case.

## 5. The exact quotient estimate is a generalized eigenvalue

Let $`B^\dagger`$ be the antilinear adjoint characterized by
```math
 \langle Bf,x\rangle_{\mathcal H_E}
      =\langle B^\dagger x,f\rangle_{\rm Pet}.
```
Then $`S=B^\dagger B`$ is linear positive self-adjoint,
```math
 \langle Sf,f\rangle_{\rm Pet}=\|Bf\|_{\mathcal H_E}^2,
 \qquad\ker S=N.
```
Restrict $`S`$ to $`W`$, where it is positive definite unless
$`W=\{0\}`$. Define $`K_s`$ on $`W`$ by its quadratic form
```math
 \langle K_s f,f\rangle_{\rm Pet}
       =\|Uf\|_{H^s(Y,\mathrm{prob})}^2.
```
The optimal constant for the minimal representatives is exactly
```math
 B_s^\theta
   =\sup_{0\ne f\in W}
         \frac{\|Uf\|_{H^s}^2}{\|Bf\|_{\mathcal H_E}^2}
   =\bigl\|S^{-1/2}K_sS^{-1/2}\bigr\|_{\rm op}.
 \tag{KS7}
```
Set $`B_s^\theta=0`$ when $`W=\{0\}`$. In every case it is finite
for each fixed field, lattice and common marked level, by finite
dimensionality. No uniform upper bound follows from
GN's upper bound for $`S`$: KS7 requires a relative estimate
$`K_s\le C S`$, not only separate upper bounds.

The [fixed-vector Rallis continuation](rallis-good-rank-coercivity.md)
bounds the entire normalized good-rank product below by $`1/4`$ and
locates every kernel or small-eigenvalue loss in the joint operator
at the remaining finite primes.

For the zero-component coefficient vector, the [cyclic coefficient
reduction](cyclic-theta-coefficient-source.md) first restricts the
modular source and then removes its theta kernel. It preserves the
selected theta image and all packet values, with no larger Petersson
norm. Its subexponential bound concerns the bad coefficient modules,
not automorphic multiplicities. The [scalar Hecke form](scalar-hecke-rallis-form.md)
identifies the exact remaining operator on the actual evaluation
image. For maximal trace lattices of even rank at least 66, the
[completed finite-place estimate](complete-dyadic-rallis-gap.md#6-an-explicit-global-lower-norm-on-the-cyclic-source)
bounds the positive gap on the restricted space $`W_C`$, retaining
all source multiplicities and the original factor $`D_E^{-1/2}`$.
It does not identify $`W_C`$ with $`W`$. The curve-source norm
and the determinant cost in the inverse estimate remain.

Equivalently $`R=U(B|_W)^{-1}`$ is a well-defined linear extension
on $`\mathop{\mathrm{im}}B`$; the two antilinear maps compose to a
linear map. It preserves every packet period, and its squared
operator norm into $`H^s`$ is KS7. This selects a canonical modular
representative, not a curve-energy-minimizing extension.

With $`s>1/2`$, the [fractional packet trace estimate](fractional-packet-trace.md#4-dyadic-summation-and-fractional-source-regularity) now applies without any invisible kernel
direction:
```math
 \|\mathcal P U f^\theta\|_{\rm pkt}^2
 \le \frac{6}{1-2^{1-2s}}\,
       \frac{V_{\rm all}}{ h_TL_*}\,
       B_s^\theta\,\|Bf\|_{\mathcal H_E}^2.
 \tag{KS8}
```
The volume is that of the retained common marked level. KS8 is
unconditional at each fixed field with KS7 as its definition. Its
use for a uniform Mahler bound still requires an arithmetic estimate
for KS7; fixed-field finiteness does not supply that estimate.

## 6. Rank and Hecke symmetry do not yet estimate KS7

The canonical extension has rank at most $`\dim W`$, but no uniform
bound for that dimension or for KS7 is proved. Rank one alone
does not improve the norm of a packet trace operator: a rank-one
subspace spanned by a top singular vector retains its full operator
norm. The finite-dimensional packet range ensures such a top
singular vector exists for the bounded SPT trace operator when
its norm is nonzero.

Packet-character orthogonality diagonalizes the torus characters,
as already used in TW. It does not separate distinct curve
automorphic representations contributing to the same character.
The NC matrix consequently retains those coherent cross terms.

No identification has been proved here between individual
$`F`$-ternary Hecke operators and operators on this scalar
$`\mathrm{SL}_2/\mathbb Q`$ modular source. Ambient theta
Hecke equivariance alone would not identify the operators after
restriction to the smaller $`F`$-group. Such an intertwining or a
specific bound on the compressed Gram in KS7 would be new input.

## Written-proof review

The author reread saved GN1--GN4, the AN and LW component/source
continuations, AC10--AC12 and AP's actual source-fixer definition. The finite-dimensional argument is
self-contained and introduces no external theorem. The all-weight,
component and source norm inputs are the existing saved results,
not new norm estimates. The coordinating and five-flow researchers read the complete actual
KS1--KS8 proof and the saved dependencies; both mathematical reviews
passed. The fixed-field/uniform-use distinction and the zero-space
convention were made explicit as requested.

The coordinating and five-flow researchers then read the complete saved
proof and both navigation changes. Both final saved-file mathematical
and navigation reviews passed; no further mathematical correction was
requested. No numerical tests or formal verification are claimed.
