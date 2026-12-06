# The actual orthogonal orbit as a unitary local system

**Reviewed research, 2026-12-01.** This is a finite geometric-level
reduction for the saved Salem ternary period. It changes the
pointwise-fixing cover to the original lattice-stabilizer curve,
retaining a unitary coefficient bundle. An exact compact frame
replaces the finite index by the dimension of the actual theta
form's compact orbit. That dimension is not bounded sharply here.
The original source, local zeta matrices and their normalization
are unchanged.

## 1. The fixed compact and the actual closed form

Use the [critical Rallis interface](critical-ternary-rallis-interface.md),
[period-preserving source reduction](harmonic-tempered-source-reduction.md)
and [actual curve and primitive tube](hilbert-km-curve-adjunction.md#10-the-actual-short-ternary-tube-is-embedded). Put
```math
 L_0=O_E\perp O_F,\qquad
 K_0=\mathop{\rm Stab}_{SO(W)(\mathbb A_f)}(\widehat L_0),
 \qquad K_W\subset K_0,\qquad I=[K_0:K_W].
 \tag{LS1}
```
Here $`K_W`$ is the saved pointwise fixer of the actual finite
Schwartz family, intersected with $`K_0`$. No claim that $`K_0`$
is a maximal compact subgroup is needed. It is a specified
compact open subgroup independent of the extra pointwise
Schwartz condition.

Let $`h=h_\Phi^{\rm temp}`$ be HT's actual period-preserving
source. Let $`\omega=\Omega(h)`$ be its adelic closed one-form
with the physical classical source normalization of WR.
It is right $`K_W`$-invariant, and on the principal oriented
axis
```math
                    \int_\gamma\omega=2,\qquad
                    \ell(\gamma)=L_*=\log\beta.
 \tag{LS2}
```
Use the full special-orthogonal probability measure, after
WR's whole $`O`$-to-$`SO`$ transfer. Write
$`N_\omega=\|\omega\|_{\rm prob}^2`$.
The right finite action is unitary for this norm and commutes
with exterior differentiation and the real cotangent metric.

Let
```math
 \mathscr V=\mathop{\rm span}\{R(k)\omega:k\in K_0\},
 \qquad r_\omega=\dim\mathscr V.
 \tag{LS3}
```
The orbit has at most $`I`$ distinct vectors, because
$`R(k k_W)\omega=R(k)\omega`$. Thus
$`1\le r_\omega\le I`$; nonvanishing follows from LS2.
All elements of $`\mathscr V`$ are smooth closed forms. Its
inner product is inherited from the full probability norm.
This is an actual automorphic cyclic space, not the entire
lattice coset space or a count of automorphic copies.

One may instead use the harmonic projection of $`\omega`$.
The global real harmonic projection commutes with the finite
right action, preserves LS2, and contracts the probability
norm. The construction below then uses that projected form
and its own orbit dimension. It does not require this optional
projection.

## 2. The compact frame and its exact evaluation norm

Put $`e=\omega\in\mathscr V`$ and let $`\tau`$ denote the
right $`K_0`$ representation on $`\mathscr V`$. Haar measure
on $`K_0`$ has mass one. With first-slot-linear products define
the positive operator
```math
 Sx=\int_{K_0}\langle x,\tau(k)e\rangle\,\tau(k)e\,dk.
 \tag{LS4}
```
It commutes with $`\tau(K_0)`$. Its kernel consists exactly
of vectors orthogonal to the cyclic span, so it is invertible
on $`\mathscr V`$. Define a new invariant Hermitian norm by
```math
                 \|x\|_{\rm fr}^2=\langle S^{-1}x,x\rangle.
 \tag{LS5}
```
This is a finite-dimensional unitary change of metric; no
quantitative lower eigenvalue for $`S`$ is needed.
Since $`S^{-1}`$ commutes with the compact action,
```math
 \begin{aligned}
 \|e\|_{\rm fr}^2
 &=\int_{K_0}
       \langle S^{-1}\tau(k)e,\tau(k)e\rangle\,dk
 \\ &=\mathop{\rm tr}(S^{-1}S)=r_\omega.
 \end{aligned}
 \tag{LS6}
```
This identity includes every multiplicity of every compact
irreducible representation.

For a linear functional $`\lambda`$ on $`\mathscr V`$, the
dual of LS5 satisfies
```math
 \|\lambda\|_{{\rm fr},*}^2
          =\int_{K_0}|\lambda(\tau(k)e)|^2\,dk.
 \tag{LS7}
```
Indeed the matrix of the dual metric is $`S`$, and LS4
is its rank-one decomposition. The same assertion holds
for cotangent-valued functionals by summing in an orthonormal
real coframe. This summation introduces no tangent-dimension
factor.

## 3. Descent and the norm identity

At a point of the real symmetric space define the
$`\mathscr V^*`$-valued one-form $`\boldsymbol\omega`$ by
evaluation:
```math
              \boldsymbol\omega(z)(v)=v(z),\qquad
              \boldsymbol\omega(z)(e)=\omega(z).
 \tag{LS8}
```
For an $`F`$-rational element $`g`$ with finite component
in $`K_0`$, automorphy gives the evaluation-dual law
```math
 (g_\infty^*\boldsymbol\omega)(z)(v)
        =\boldsymbol\omega(z)\bigl(\tau(g_f^{-1})v\bigr).
 \tag{LS9}
```
Thus it descends to the flat unitary bundle on the
$`K_0`$-level curve defined by this finite compact
representation. Its image is finite: the normal core in
$`K_0`$ of $`K_W`$ acts trivially on every orbit vector.
The connection is flat, and the one-form is covariantly
closed, since all its components are closed.
No conjugation of the odd finite Schwartz vector is made.

At every adelic geometric point LS7 gives the exact identity
```math
 \|\boldsymbol\omega\|_{\rm fr}^2
                =\int_{K_0}|R(k)\omega|^2\,dk.
 \tag{LS10}
```
In particular its norm is right $`K_0`$-invariant.
Integrating over the full special-orthogonal probability
quotient and using right invariance gives
```math
        \|\boldsymbol\omega\|_{\rm prob}^2=N_\omega.
 \tag{LS11}
```
This is the original scalar probability norm. It is not the
sum of $`r_\omega`$ separately bounded Rallis norms.
Consequently the original WR quadratic form and LT's original
finite matrix bounds apply directly; no larger Schwartz
lattice, new source representation, or new local matrix is
introduced.

Let $`X_0`$ be the principal oriented curve at level $`K_0`$,
with physical area $`V_0`$ and probability mass $`m_0`$ in
the full special-orthogonal disintegration. Put
```math
 \mathcal V_0=V_0/m_0,\qquad
 \|\boldsymbol\omega\|_{X_0,\mathrm{phys}}^2
                            \le\mathcal V_0N_\omega.
 \tag{LS12}
```
This is positivity of the other components, not equality
between genus components. All real-component conventions
are exactly those of [WR15](critical-ternary-rallis-interface.md#5-source-physical-measure-and-actual-target-component-mass).

For comparison, the old density is
$`\mathcal V_X=I\mathcal V_0`$. To see this without identifying
components, let the old principal oriented component have
generic covering degree $`J`$ over $`X_0`$. Its physical
area is $`JV_0`$. The finite quotient map has uniform
$`I`$-point fibers away from measure-zero orbifold stabilizers,
so its probability mass is $`(J/I)m_0`$. Dividing area by
mass proves the equality. This is a finite-measure
disintegration, not a strong-approximation claim for $`SO_3`$.

## 4. Primitive axis and a possible reversal

Let $`\Gamma_0`$ be the $`F`$-rational group at $`K_0`$
preserving the chosen primary negative-line component.
The HG1--HG2 argument uses only this lattice stability:
an oriented-axis stabilizer preserves the $`E`$-plane,
is multiplication by $`b\in E^\times`$ there, has
$`b\iota b=1`$, and acts by $`+1`$ on the auxiliary line.
Lattice stability and primary positivity force
$`b=\beta^j`$. Conversely every power of $`\beta`$ lies in
$`\Gamma_0`$. Thus
```math
       (\Gamma_0)_{\mathcal A,\mathrm{oriented}}=\beta^{\mathbb Z}.
 \tag{LS13}
```
There is no effective pointwise axis stabilizer.

At the larger level an axis reverser is allowed. It is a
half-turn of order two in the primary hyperbolic plane.
Its square is therefore the identity rational matrix, since
the primary embedding of $`F`$-matrices is injective.
The full axis normalizer is cyclic or infinite dihedral.
Write
```math
 \nu=[(\Gamma_0)_{\mathcal A}:\beta^{\mathbb Z}]\in\{1,2\}.
 \tag{LS14}
```
For the full stabilizer in LS1, the explicit involution
$`(-\iota)\perp(-1)`$ belongs to this normalizer: it preserves
$`O_E\perp O_F`$, fixes the primary negative time coordinate,
and negates the two positive coordinates. Thus $`\nu=2`$
for this particular $`K_0`$. Keeping $`\nu`$ displayed also
covers an intermediate compact containing $`K_W`$.
A reversal need not kill the paired period: it can act
nontrivially on the coefficient vector. The scalar
period-two reversal exclusion at level $`K_W`$ must not
be imported at this larger level.

Since $`\beta_f\in K_W`$, the evaluation vector $`e`$
is fixed by its holonomy. It is therefore a parallel vector
along the oriented cyclic tube, with squared norm
$`r_\omega`$ by LS6. The pairing in LS8 has core period two.

If $`L_*\le1/10`$, the [saved OT Jørgensen argument](ternary-area-and-period-trace.md#5-a-short-axis-tube-at-the-actual-marked-level) separates
the radius-one tubes of distinct translated axes in
$`\Gamma_0`$, exactly as in HG4. Thus the tube modulo its
full normalizer embeds in $`X_0`$. The oriented cyclic
tube covers it with degree $`\nu`$, including the possible
order-two orbifold points.

## 5. The bundle tube estimate and the exact remaining cost

On the oriented cyclic tube use Fermi coordinates
$`(s,r)`$ with $`s\in[0,L_*]`$ and metric
$`dr^2+\cosh^2r\,ds^2`$. Parallel transport $`e`$ in this
trivialization. The scalar pairing
$`\eta=\boldsymbol\omega(e)`$ is closed and periodic.
Its integral around each parallel core is two. Cauchy--Schwarz
in $`s`$, followed by LS6, gives
```math
 \|\boldsymbol\omega\|_{\rm cyclic\ tube}^2
       \ge\frac{4A_2(1)}{L_*r_\omega},
 \qquad
 A_2(1)=\int_{-1}^{1}\frac{dr}{\cosh r}.
 \tag{LS15}
```
The unitary normalizer action makes the squared norm descend.
Its integral over the cyclic tube is $`\nu`$ times the
integral over the embedded normalizer quotient. Hence LS12
and LS15 imply
```math
 \boxed{\quad
 L_*\ge\frac{4A_2(1)}
       {\nu\,r_\omega\,\mathcal V_0\,N_\omega},
 \qquad 0\lt L_*\le1/10 .
 \quad}
 \tag{LS16}
```
No derivative or connection-curvature term is used.
The compact frame and the tube pairing are on the same
actual local system.

For the actual source of WR20/HT9, retain the original
critical matrix bound $`R_{\max}^{U,\mathrm{temp}}`$. WR gives
```math
 N_\omega\le J_\infty a_f R_{\max}^{U,\mathrm{temp}}
                    D_F^{-1}(255/j_1)^d.
 \tag{LS17}
```
Optional harmonic projection only reduces the left side.
Consequently
```math
 L_*\ge
 \frac{4A_2(1)D_F}
 {\nu r_\omega\mathcal V_0J_\infty a_f
                         R_{\max}^{U,\mathrm{temp}}}
                    (j_1/255)^d.
 \tag{LS18}
```
Compared with WR, this replaces the exact index $`I`$ in
$`\mathcal V_X=I\mathcal V_0`$ by $`\nu r_\omega`$.
One may retain the actual source Rayleigh quotient rather
than its supremum. The [tempered local estimate](tempered-ternary-local-matrix-bound.md) bounds the same bad local matrices.

There is no automatic improvement: for the full induced
permutation module, the cyclic delta vector has
$`r_\omega=I`$. Normalizing its fiber by probability lowers
the bundle norm but raises the evaluation norm by the same
factor. LS4--LS11 avoid hiding that cost. An arithmetic upper
bound on this particular theta form's orbit dimension, or a
finer source-specific compression replacing it, is still
needed. The base density $`\mathcal V_0`$ and the global
critical central-value factor also remain. The argument is
for the Salem ternary curve and does not supply the missing
cycle construction in the other reciprocal signatures.

## 6. A finite source Gram for the residual rank

The rank in LS18 admits an explicit source-side upper bound.
This preserves the actual Schwartz vectors and all multiplicities;
it does not prove a rank saving over the finite index.

### 6.1. The actual tensor and its finite compact orbit

Keep $`K_0,K_W`$ and the period-preserving source $`h`$ above.
Write the actual linearized tensor as
```math
 w_h=\sum_{i=1}^m\overline{h_i}\otimes\phi_i
       \in\overline{\mathcal H}\otimes
                          \mathcal S(W(\mathbb A_f)),
 \qquad G_{ij}=\langle h_i,h_j\rangle.
 \tag{SR1}
```
The $`\phi_i`$ are the literal finite Schwartz functions,
with their self-dual $`L^2`$ norm. The $`h_i`$ belong to
the [actual adelic source realization WR5](critical-ternary-rallis-interface.md#2-the-genuine-source-vector-contraction-and-spectral-blocks);
use its product-Haar inner product. The common scalar in
WR's conversion to physical source norm does not change
any rank below. The $`h_i`$ need not be orthogonal or
linearly independent.

Let $`\sigma`$ be the orthogonal action on Schwartz space.
The space
```math
 \mathcal F=\mathop{\rm span}
       \{\sigma(k)\phi_i:k\in K_0,\ 1\le i\le m\}
 \tag{SR2}
```
is finite-dimensional: a common open subgroup fixes the
finitely many $`\phi_i`$, and its normal core in $`K_0`$
fixes their whole compact orbit. The orthogonal and modular
Weil actions commute. Thus every tensor in
```math
 \mathcal T_h=\mathop{\rm span}
       \{(1\otimes\sigma(k))w_h:k\in K_0\}
 \tag{SR3}
```
has the same modular compact covariance and real type as
the original contraction. Its automorphic source coordinates
remain in the same source representation copies. If $`h`$
is HT-projected, those copies remain finite-tempered.

The theta map is linear in this conjugate-source tensor and
equivariant for $`K_0`$. Its image on $`\mathcal T_h`$ is
the LS orbit space. Consequently
```math
  1\le r_\omega\le r_{\rm src}:=\dim\mathcal T_h
                         \le[K_0:K_W].
 \tag{SR4}
```
The last inequality uses the actual pointwise fixer of all
$`\phi_i`$. Harmonic projection of the output is another
equivariant quotient, so SR4 also bounds that smaller LS rank.
This does not assert fixed-vector theta injectivity.

### 6.2. An explicit finite positive Gram

The compact coefficient of the source tensor is exactly
```math
 \begin{aligned}
 C_h(k)
 &=\langle(1\otimes\sigma(k))w_h,w_h\rangle
 \\ &=\sum_{i,j}\overline{G_{ij}}\,
                   \langle\sigma(k)\phi_i,\phi_j\rangle_{\rm sd}.
 \end{aligned}
 \tag{SR5}
```
The conjugate on $`G_{ij}`$ is required by the conjugate
source in SR1 and the first-slot-linear convention.
Every finite coefficient in this formula is an explicit
Schwartz inner product; no target theta norm occurs.

Choose an open normal subgroup $`N\triangleleft K_0`$
acting trivially on $`\mathcal F`$, and put $`Q=K_0/N`$.
On functions on $`Q`$ with probability counting measure,
define
```math
 (A_hf)(l)=\frac1{|Q|}\sum_{k\in Q}
                   C_h(l^{-1}k)f(k).
 \tag{SR6}
```
This operator is positive and has rank exactly $`r_{\rm src}`$.
Indeed the synthesis map
$`Tf=|Q|^{-1}\sum_kf(k)(1\otimes\sigma(k))w_h`$
has $`T^*T=A_h`$, by direct expansion with this probability
inner product. Its range is precisely $`\mathcal T_h`$.
Changing to a smaller normal subgroup only repeats orbit
vectors and does not change the rank.

Thus the LS bound can replace $`r_\omega`$ by the rank of
SR6, a finite positive matrix built from the actual source
Gram and the actual finite orthogonal action. The source
Gram itself is not evaluated or bounded in this note.

### 6.3. Compact irreducibles and all multiplicities

Decompose the finite unitary $`K_0`$ representation as
```math
 \mathcal F=\bigoplus_\tau V_\tau\otimes M_\tau,
 \qquad d_\tau=\dim V_\tau.
```
After permuting the tensor factors, write
```math
 (w_h)_\tau=\sum_{a=1}^{d_\tau}v_{\tau,a}\otimes u_{\tau,a},
 \qquad
 u_{\tau,a}\in\overline{\mathcal H}\otimes M_\tau,
 \qquad
 (B_\tau)_{ab}=\langle u_{\tau,a},u_{\tau,b}\rangle.
```
Here $`(v_{\tau,a})`$ is orthonormal. Each $`B_\tau`$
is a positive Gram matrix and retains the automorphic
coordinates and compact multiplicity space $`M_\tau`$.

The matrix algebra generated by a finite-group irreducible
representation on $`V_\tau`$ is $`\mathop{\rm End}(V_\tau)`$.
This follows directly from matrix-coefficient orthogonality:
averaging $`\tau(k)`$ against one matrix coefficient gives
the corresponding matrix unit, divided by $`d_\tau`$.
The cyclic span of $`(w_h)_\tau`$ is therefore
$`V_\tau\otimes\mathop{\rm span}\{u_{\tau,a}\}_a`$.
The central isotypic projectors obtained from irreducible
characters separate the inequivalent $`\tau`$. Hence the exact
source rank is
```math
              r_{\rm src}
                  =\sum_\tau d_\tau\,\mathop{\rm rank}B_\tau.
 \tag{SR7}
```
In particular each compact multiplicity in this one cyclic
source is at most $`d_\tau`$. This is not a bound for the
number of global automorphic copies or the whole cusp space.
The matrices can have kernels, all of which are retained.

The argument supplies no estimate forcing SR7 below the
index in SR4. Such an estimate needs the special finite
Schwartz representation and the actual adjoint source
coefficients. Generic induction can attain the full index.
No new Rallis factor, geometric mass equality, central-value
bound or result for other reciprocal signatures is inferred.

## Review status

The tensor researcher derived and read the complete compact-frame
and bundle argument from the saved WR, HT, HA/HG and tube
conventions. The coordinating and three-flow researchers each
read the complete actual draft, reopened those saved interfaces,
and passed the mathematical and normalization reviews, including
the density ratio and explicit reversal. No new external theorem
is invoked. No numerical test, Lean verification or uniform
period bound is claimed.
The tensor and three-flow researchers also read the complete saved
proof and all three navigation diffs and passed the final review.
The coordinating researcher checked whole-proof equivalence to the
fully reviewed draft and read every integration difference and all
three navigation diffs, passing the final saved-file review.

For SR1--SR7, the tensor researcher wrote and read the complete
finite source-rank proof. The coordinating and three-flow researchers
each read the entire actual draft and reopened the WR5/LS tensor
conventions, passing its mathematical review. No numerical rank
computation or quantitative rank saving is claimed. The tensor,
coordinating and three-flow researchers each read the complete saved
source-rank addition and its navigation diff and passed the final
review; the three-flow researcher also checked equivalence with the
fully reviewed draft.
