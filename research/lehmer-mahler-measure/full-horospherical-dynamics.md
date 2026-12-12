# Short radicals and full horospherical averaging

**Partial research (2026-11-30).** The short-radical lemma is valid in any
faithful integral class-H representation in characteristic zero.
The simultaneous-root and averaging conclusions below concern Salem
inputs. They give an explicit incompatibility with the output of a
multidimensional closing lemma and an exact positive unit contribution.
They do not produce the closing lemma's returns or a full-shell upper
bound, and do not reduce full Lehmer to the Salem case.

## 1. Radical covolume gives a short nilpotent

Let $`\Lambda`$ be a full lattice in a real Euclidean space and put
$`\mathcal A=\mathop{\mathrm{End}}_{\mathbb Z}\Lambda`$, with Frobenius
norm. Let $`H`$ be a connected algebraic group rational with respect
to $`\Lambda`$, represented faithfully, whose algebraic radical is
unipotent. Write $`\mathfrak h=\mathop{\mathrm{Lie}}H`$,
$`\mathfrak u=\mathop{\mathrm{Lie}}R_u(H)`$, and
```math
 \mathcal H=\mathop{\mathrm{covol}}_{\mathrm F}
       (\mathfrak h\cap\mathcal A),\qquad
 H_u=\mathop{\mathrm{covol}}_{\mathrm F}
       (\mathfrak u\cap\mathcal A),\qquad k=\dim\mathfrak u.
```
Assume $`k>0`$. We claim
```math
 H_u\le\mathcal H,\qquad
 0\ne N\in\mathfrak u\cap\mathcal A,\qquad
 \|N\|_{\mathrm F}\le
     2(\mathcal H/v_k)^{1/k}
     \le\sqrt{k}\,\mathcal H^{1/k},
 \quad v_k=\frac{\pi^{k/2}}{\Gamma(k/2+1)}.
 \tag{FH1}
```
Every such $`N`$ is nilpotent.

Here is the signature-independent part of the saved
[trace-quotient argument (LH5)--(LH7)](bounded-height-subgroup-escape.md#72-the-trace-form-controls-the-quotient-volume).
The trace radical of $`\mathfrak h`$ is exactly $`\mathfrak u`$:
use a unipotent-radical filtration and the faithful semisimple
representation of a Levi factor on its associated graded.
The rational lattice $`\mathfrak u\cap\mathcal A`$ is saturated
in $`\mathfrak h\cap\mathcal A`$. Extend an integral basis of it
to one of the latter, and project the added basis vectors
orthogonally off $`\mathfrak u`$. Their trace Gram matrix is
unchanged, integral, and nondegenerate. Since transpose is an
orthogonal operator on the matrix space, its nonzero integer
determinant is bounded by the square of their Euclidean wedge
volume. That quotient volume is therefore at least one.
Orthogonal volume decomposition gives $`H_u\le\mathcal H`$.

Minkowski's second theorem gives
$`\lambda_1^k v_k\le(\prod_{i=1}^k\lambda_i)v_k\le2^kH_u`$.
The dependency is [Ben Green's lecture notes, Theorem 3.3,
printed page 27](https://people.maths.ox.ac.uk/greenbj/papers/addcomb2009-3.pdf),
already used in the saved proof. The cube of side $`2/\sqrt{k}`$
inside the unit ball gives $`v_k\ge(2/\sqrt{k})^k`$.
This proves (FH1) without extracting a trace-kernel vector by
cofactors. No orthogonal signature or lower lattice minimum
was used in this section.

## 2. All root directions cannot focus on a low-height subgroup

Now let a Salem input have degree $`n=2d\ge4`$, measure $`M>1`$,
and $`m=n-2`$. Work at an original Cartan and compact-holonomy
frame, with the covolume-one field lattice $`\Lambda`$.
The saved primal and dual minima are at least $`1/M`$.
Use physical orthonormal coordinates
```math
 Q(\xi,\zeta,Y)=\xi^2-\zeta^2+|Y|^2,\qquad Y\in\mathbb R^m.
```
For $`v\in\mathbb R^m`$, define
```math
 N_v(\xi,\zeta,Y)=(-v\cdot Y,\ v\cdot Y,\ (\xi+\zeta)v),
 \qquad \|N_v\|_{\mathrm F}=2|v|,\qquad e_i=N_{\mathbf e_i}/2.
```
Thus the $`e_i`$ form an orthonormal basis of the full abelian
horospherical Lie algebra. Let $`H`$ be any proper connected
rational class-H subgroup transported to this physical frame,
with $`\mathcal H_H\le B`$, $`B\ge1`$.

If $`H`$ is nonreductive, its radical has $`1\le k\le m`$, by
the saved common-null-line argument. Applying (FH1) gives
$`\|N\|_{\mathrm F}\le\sqrt{k}B^{1/k}\le\sqrt m B`$.
The saved [rank-one cusp extraction (NR4)--(NR5)](bounded-height-subgroup-escape.md#43-height-of-the-cusp-and-the-saved-angle-estimate)
writes $`N^2=x\otimes y`$ with primitive $`x\in\Lambda`$ and
$`y\in\Lambda^\#\setminus\{0\}`$. Hence
$`|x|\le M\|N\|_{\mathrm F}^2`$. Undoing covolume normalization
produces a primitive integral isotropic vector on the common cusp
whose majorant is at most $`dM^4\|N\|_{\mathrm F}^4`$.
The [saved direct parabolic estimate](rational-line-return-escape.md#5-direct-parabolic-escape-in-the-salem-case)
therefore gives, for every Euclidean unit $`v`$,
```math
 \frac{\mathop{\mathrm{dist}}_{\mathrm F}(N_v,\mathfrak h)}
      {\|N_v\|_{\mathrm F}}
 \ge\frac{v_k^{4/k}}{64\sqrt2\,M^4B^{4/k}}
 \ge\frac1{4\sqrt2\,M^4m^2B^4}.
 \tag{FH2}
```
The common rational cusp and $`k\le m`$, unlike (FH1), use
Witt index one.

If $`H`$ is reductive, the saved [trace-pairing/root-block
estimate (CP7)](bounded-height-subgroup-escape.md#2-arithmetic-height-and-salem-compact-holonomy)
gives
```math
 \|\Pi_{\mathfrak h^\perp}\iota_+\|_{\mathrm{op}}
   \ge\frac{D_H^3}{160m^2\mathcal H_H^6}
   \ge\frac1{160m^2B^6},
 \qquad
 \iota_+(v)=N_v/2,\quad D_H\in\mathbb Z_{\ge1}.
```
The operator norm is at most
$`\sqrt m\max_i\mathop{\mathrm{dist}}_{\mathrm F}(e_i,\mathfrak h)`$.
Combining this with (FH2), and treating the trivial subgroup directly,
proves
```math
 \boxed{\displaystyle
 \max_{1\le i\le m}\mathop{\mathrm{dist}}_{\mathrm F}(e_i,\mathfrak h)
 \ge \frac1{160\,M^4m^{5/2}B^6}.}
 \tag{FH3}
```
This holds for every such subgroup at each retained frame; there
is no union count and no exceptional compact phase. It assumes
neither containment of the arithmetic return nor normalization by
that return. The reductive root-block estimate itself is available
in all indefinite orthogonal signatures; the full conclusion (FH3)
uses the Salem nonreductive argument.

## 3. The full Gaussian retains exactly order 1/(R L_*) unit mass

Put $`X=\xi+\zeta`$, $`Z=\xi-\zeta`$, so $`Q=XZ+|Y|^2`$.
The commuting root group is
```math
 u_S(X,Z,Y)=(X,\ Z-2S\cdot Y-|S|^2X,\ Y+SX),
 \qquad S\in\mathbb R^m.
 \tag{FH4}
```
Use the original logarithmic period $`L=\log\alpha`$, the primitive
relative-unit spacing $`L_*`$, and relative-unit torsion order
$`\omega`$, with $`L/L_*\in\mathbb Z_{>0}`$.
As in the saved [unit unfolding](relative-unit-logarithms.md#exact-kernel-and-unfolding),
let $`\mu`$ be the original Cartan/compact-holonomy probability and
```math
 \mathcal C_d(g)=\frac12\sum_{\substack{x\in O_E\\Q(x)=d}}
                 e^{-2d|\pi_-g^{-1}x|^2},\qquad
 F_d=\frac{\sqrt d}{\omega}\mathcal C_d,\qquad
 P_R^N F(g)=\mathbb E_S F(gu_S),
 \quad S\sim N(0,(R^2/m)I_m),\quad R>0.
 \tag{FH5}
```
The factor $`1/2`$ counts oriented normals. Denote the retained
relative-unit subseries of $`\mu(P_R^NF_d)`$ by $`U_R^N`$.

For a relative unit, after changing the overall sign if needed,
the displaced coordinates are $`X=e^t,Z=e^{-t}`$ and
$`|Y|^2=d-1=m/2`$. The inverse action in (FH4) gives
```math
 \zeta_S(t)=\frac{(1+|S|^2)e^t-e^{-t}}2-S\cdot Y,\qquad
 dt=\frac{d\zeta}{\sqrt{1+|S|^2+(\zeta+S\cdot Y)^2}}.
```
This change of variable is increasing and onto. Gaussian isotropy
makes the root-averaged integrand depend on $`Y`$ only through
$`|Y|`$, so every compact phase gives the same result.
Nonnegative Tonelli and the original-period unfolding give exactly
```math
 U_R^N=\frac{\sqrt{\pi/2}}{2L_*}
  \mathbb E_{S,Z_0}
  [1+|S|^2+(Z_0+S\cdot Y)^2]^{-1/2},
 \quad Z_0\sim N(0,1/(4d)),
 \tag{FH6}
```
with $`S,Z_0`$ independent. The $`\omega`$ unit phases cancel
the normalization of $`F_d`$; the $`L/L_*`$ translates cancel
the original period. Opposite primary signs give the same integral
by the even kernel. No disjoint-window assumption is used.

The moments are
$`\mathbb E|S|^2=R^2`$, $`\mathbb E(S\cdot Y)^2=R^2/2`$, and
$`\mathbb EZ_0^2=1/(4d)`$. Jensen's inequality gives
```math
 U_R^N\ge
 \frac{\sqrt{\pi/2}}{2L_*}
 [1+1/(4d)+(3/2)R^2]^{-1/2}
 \ge\frac{\sqrt{\pi/21}}{R L_*}\quad(R\ge1).
 \tag{FH7}
```
For the last bound, $`d\ge2`$ and $`R\ge1`$ give a squared
denominator at most $`(21/8)R^2`$.
For the upper bound, the denominator in (FH6) is at least $`|S|`$:
```math
 \mathbb E|S|^{-1}=\frac{K_m}{R},\qquad
 K_m=\sqrt{m/2}\frac{\Gamma((m-1)/2)}{\Gamma(m/2)}.
```
Here $`m\ge2`$ is even, $`K_2=\sqrt\pi`$, and
```math
 \frac{K_{m+2}}{K_m}
 =\sqrt{\frac{m+2}{m}}\frac{m-1}{m}<1.
```
Consequently
```math
 \boxed{\displaystyle
 \frac{\sqrt{\pi/21}}{R L_*}
 \le U_R^N\le\frac{\pi}{2\sqrt2\,R L_*}\quad(R\ge1).}
 \tag{FH8}
```
In particular the retained subseries is finite. The full positive
count is a nonnegative extended integral until an upper bound is
proved.

There is also an exact compact-symmetry statement. For
$`k\in M_{\rm full}=SO(m)`$, viewed in the maximal compact group,
$`F_d(gk)=F_d(g)`$ and $`ku_Sk^{-1}=u_{kS}`$.
Thus
```math
 P_R^NF_d(gk)=P_R^NF_d(g).
 \tag{FH9}
```
The same identity holds for the relative-unit subseries, since
its unaveraged test is also right-maximal-compact invariant.
If an initial exceptional set has conditional compact Haar measure
at most $`\delta`$ at every Cartan time and is selected independently
of $`S`$, it therefore removes at most a fraction $`\delta`$ of
either averaged nonnegative count. In particular it retains at least
$`(1-\delta)U_R^N`$. This remains an extended-integral statement for
the full shell and supplies no upper bound for it.

## 4. A source-matched multidimensional closing interface

The external dependency is
[Lindenstrauss--Margulis--Mohammadi--Shah--Wieser,
arXiv:2410.19305v1, Theorem 1.2 and (1.3), printed page 4](https://arxiv.org/pdf/2410.19305v1).
Use an integral field basis for its rational group and integral Lie
lattice. Its fixed Euclidean matrix norm may be chosen to be the
pullback of the physical Frobenius norm under that basis change.
The resulting primitive integral Lie wedge has norm exactly
$`\mathcal H_H`$: rational Lie-lattice intersections are saturated.
The dependence of the source constants on this chosen model and norm
is not bounded here.

In that norm use the unit basis $`e_i=N_{\mathbf e_i}/2`$.
Because this group is abelian, the source expansion
$`\lambda=e\,\mathrm{Id}`$ satisfies (1.3) with $`k_0=1`$;
the two smaller coefficient boxes sum inside the larger one since
$`2/e<1`$. Write $`T=e^k`$, $`k\in\mathbb N`$, and use $`R_c`$
for the source's second scale. Its box has physical $`S_i`$
half-width $`T/2`$. This is not the radial Gaussian scale $`R`$
in (FH5), whose coordinate standard deviations are $`R/\sqrt m`$.

The source requires a sufficiently large subset of the unit
unipotent box, with pairwise lattice returns of controlled matrix
size and controlled projective displacement of a prescribed nonzero proper
Lie algebra. Its constants $`A_3,A_4,E_0`$ are not uniform in the
varying arithmetic data; the conventions preceding Theorem 1.2 also
retain the chosen expansion data. These return hypotheses are not
consequences of (FH8).

If its hypotheses hold with
$`T>R_c>E_0(2M)^{A_3}`$, the saved physical Lie minimum
$`1/M`$ permits the thick-part parameter $`\tau=1/(2M)`$.
Real simplicity of $`\mathfrak{so}(2d-1,1)`$, including $`d=2`$,
excludes the normal-subgroup alternative. At the initial frame its
remaining output is a proper nontrivial rational class-H subgroup
with primitive wedge $`w_H`$ satisfying
```math
 \|w_H\|_{\mathrm F}\le R_c^{A_4},\qquad
 \max_i\|e_i\wedge w_H\|_{\mathrm F}
       \le T^{-1/A_4}R_c^{A_4}.
 \tag{FH10}
```
Set $`W=(M\sqrt m)^m`$. The saved lower Lie height (LH2) gives
$`\|w_H\|_{\mathrm F}\ge1/W`$, so (FH10) implies
```math
 \max_i\mathop{\mathrm{dist}}_{\mathrm F}(e_i,\mathfrak h)
 \le W T^{-1/A_4}R_c^{A_4}.
```
By (FH3), this output is impossible whenever
```math
 \boxed{\displaystyle
 T>\bigl(160M^4m^{5/2}W\bigr)^{A_4}
       R_c^{\,7A_4^2},\qquad
 T>R_c>\max\{1,E_0(2M)^{A_3}\}.}
 \tag{FH11}
```
This contrapositive eliminates subgroup counting: the power of the
output height in (FH3) is six, independent of dimension. It does not
make $`A_3,A_4,E_0`$, or the prefactor involving $`W`$, uniform.
With a fixed integral-coordinate source norm instead, the conjugation
map and normalized generators require their operator-norm comparison;
no such comparison is bounded here.
Nor is a theorem on a finite box an estimate for an unbounded Gaussian.

## 5. The remaining full-shell upper estimate

In degree $`2d\ge6`$, the [saved exact component Haar mean](orthogonal-haar-mean.md#1-the-shell-and-the-exact-mean)
is unchanged by this root probability:
$`m_X(P_R^NF_d)=m_X(F_d)=I_d`$.
At a fixed measure ceiling $`M\le B_0`$, it satisfies
$`I_d\le K_{B_0}\mathop{\mathrm{poly}}(d)\rho^d`$, with
$`\rho=2\pi e/21.8<1`$. Put $`c_0=-\tfrac12\log\rho>0`$ and
$`R_d=e^{c_0d}`$.

A sufficient estimate, not proved here, is
```math
 \mu(P_{R_d}^NF_d)\le I_d+\frac{A}{R_d},
 \tag{FH12}
```
with $`A`$ depending at most on $`B_0`$. Equations (FH7)--(FH8)
would then give
```math
 L\ge\frac{\sqrt{\pi/21}}{A+R_dI_d},
 \tag{FH13}
```
whose denominator is uniformly bounded. The degree-four cases at
a fixed measure ceiling are finite. This would be a Salem lower
bound, not a reduction of full Lehmer.

Full horospherical averaging retains order $`1/R`$, whereas the
one-root calculation retains order $`\log R/R`$. Thus (FH12) needs
a degree-independent error coefficient, unlike the earlier
one-root sufficient target $`Ad/R_d`$. The gains here are the
simultaneous-root subgroup exclusion, the short-radical height
bound, and exact compact-phase invariance. Producing the source
returns, controlling its constants at a compatible scale, and
obtaining the full-shell upper bound remain open.

## 6. Written-proof review

The saved dependencies were independently reviewed previously.
On 2026-11-30 the coordinating and independent reviewers passed
the actual (FH1)--(FH13) draft and the original primary-source
statements. They checked the radical covolume, simultaneous-root
constants, exact Gaussian and unit multiplicities, compact symmetry,
and two-scale scope.
No numerical or Lean verification is claimed.

Both reviewers then passed the final saved repository proof, dependency
links and campaign README. Scoped Markdown and whitespace checks passed.
The reviews do not establish any of the remaining dynamics hypotheses
or the full-shell upper estimate.
