# Arithmetic collars, averaged kernels, and actual theta energy

**Reviewed research, 2026-12-01.** This applies the fixed-dimensional
Frączyk--Hurtado--Raimbault estimates to the actual Salem quaternary
quotient. It proves a larger embedded tube and an averaged off-identity
kernel bound. It does not estimate the remaining source-dependent
density-times-energy factor.

## 1. Primary statements and the actual trace field

The source is Frączyk--Hurtado--Raimbault,
[*Topological complexity of arithmetic locally symmetric spaces*,
arXiv:2202.13619v2](https://arxiv.org/pdf/2202.13619v2).
Theorem C / Theorem 3.1 gives an arithmetic Margulis displacement
threshold proportional to the adjoint trace-field degree.
Theorem D gives exponentially small relative thin volume at a radius
proportional to that degree. For uniform lattices, Proposition 5.1 bounds
the number of elements moving a point by at most a small multiple of
the degree by a fixed power of that degree. These include orbifolds.
Theorem D is repeated in
[*Benjamini--Schramm convergence of arithmetic locally symmetric spaces*,
arXiv:2602.01784v1](https://arxiv.org/pdf/2602.01784v1).

The tensor researcher read these statements, the Theorem 3.1 proof, and the
Proposition 5.1--Corollary 5.6--Theorem 5.7 derivation.
This is not a complete independent audit of their external inputs.

Use the actual time-oriented scalar quotient of the
[quaternary construction](quaternary-km-norm-and-volume.md) or its
[normalized diagonal continuation](diagonal-auxiliary-plane-optimization.md):
```math
 X=\Gamma\backslash\mathbb H^3,\qquad
 V=\mathop{\mathrm{vol}}(X),\qquad d=[F:\mathbb Q].
 \tag{FM1}
```
The curvature is $`-1`$. The primitive $`\beta`$ acts as a pure
translation of length $`L=\log\beta`$. Its quadratic-representation
eigenvalues are $`\beta,\beta^{-1},1,1`$. Hence its exterior square,
the adjoint representation, gives
```math
 \mathop{\mathrm{tr}}\mathop{\mathrm{Ad}}(\beta)
                  =2+2(\beta+\beta^{-1}).
 \tag{FM2}
```
Every adjoint trace is in $`F`$. Conversely, $`\alpha=\beta^k`$
implies by the Chebyshev recurrence that
$`\alpha+\alpha^{-1}\in\mathbb Q(\beta+\beta^{-1})`$. Therefore
```math
            k_{\rm Ad}(\Gamma)=\mathbb Q(\beta+\beta^{-1})=F.
 \tag{FM3}
```
The real symmetric space is the fixed $`\mathbb H^3`$; there is no
restriction-of-scalars dimension loss in this application.
Changing FHR's Killing metric to curvature $`-1`$ changes only
fixed constants.

There are constants $`\epsilon_M,\epsilon_N,\eta,c,m>0`$, depending
only on $`\mathbb H^3`$, such that elements moving a point by at most
$`\epsilon_Md`$ generate a virtually abelian group, the number moving
it by less than $`\epsilon_Nd`$ is $`O(d^m)`$, and
```math
                \mathop{\mathrm{vol}}(X_{\le\eta d})\le Ve^{-cd}.
 \tag{FM4}
```
Use usual half-displacement injectivity radius; any factor-of-two
convention in the source is absorbed by reducing the fixed constants.

## 2. Exact collar and the rank-one centralizer

Put
```math
       a=\tfrac12\min(\epsilon_M,\epsilon_N,2\eta),\quad D=ad,
 \qquad 0\lt L\lt D.
 \tag{FM5}
```
At distance $`r`$ from the axis $`\mathcal A`$, the hyperboloid model
gives
```math
 \sinh\bigl(d(x,\beta x)/2\bigr)=\cosh r\,\sinh(L/2).
 \tag{FM6}
```
Indeed $`\cosh d(x,\beta x)=\cosh^2r\cosh L-\sinh^2r`$.
Thus every point in the open tube of radius
```math
 R_d(L)=\mathop{\mathrm{arcosh}}
              \frac{\sinh(ad/2)}{\sinh(L/2)}
 \tag{FM7}
```
is moved by less than $`ad`$.

Distinct translated axes have disjoint such tubes. Otherwise two
loxodromics with distinct axes move one point by less than the
arithmetic Margulis threshold. Their generated group is virtually
abelian. A finite-index abelian subgroup contains powers of both;
these powers commute and have the same fixed-point pair, a
contradiction.

QG/NT identify the actual scalar axis normalizer as
```math
                \Gamma_{\mathcal A}=\beta^{\mathbb Z}\times C,
                 \qquad w=|C|\le4.
 \tag{FM8}
```
For the free diagonal $`\langle1,3\rangle`$ lattice one has
$`w\le2`$; for the normalized ideal lattice retain $`w\le4`$.
The actual invariant scalar form of period two excludes a reversal.
The tube modulo FM8 therefore embeds in the actual quotient,
including precisely this finite rotation factor.

The real centralizer is $`\mathbb R\times SO(2)`$: one noncompact
translation direction and a compact rotation direction. If
$`\beta`$ and another element move a point by less than the
Margulis threshold, write the other element as $`g`$ and take a
normal finite-index abelian subgroup $`A`$ of $`\langle\beta,g\rangle`$.
Some $`\beta^n`$ lies in $`A`$. By normality,
$`g\beta^ng^{-1}\in A`$, so it commutes with $`\beta^n`$.
These two loxodromics have the same axis; hence $`g\mathcal A=\mathcal A`$.
This also covers finite-order $`g`$; taking powers of $`g`$ alone
would not suffice. Among these elements a displacement cutoff $`T`$
allows at most
```math
                   w(2\lfloor T/L\rfloor+1)-1
 \tag{FM9}
```
nonidentity elements, because their axial parts are $`jL`$.

A conservative radius is
```math
            R_{\log}=\mathop{\mathrm{arcosh}}(ad/L)\le R_d(L).
 \tag{FM10}
```
For $`C\ge1`$, differentiating proves
$`\mathop{\mathrm{arsinh}}(C\sinh x)\le Cx`$, which gives FM10
from FM6. Hence $`R_{\log}=\log(d/L)+O(1)`$ at large ratio.
The exact radius satisfies
$`R_d(L)=ad/2+\log(1/L)+O(1)`$ uniformly for $`ad\ge1`$,
$`L\le1/10`$.

## 3. Volume and closed-form consequences

The cylindrical metric is
$`dr^2+\cosh^2r\,ds^2+\sinh^2r\,d\theta^2`$. Thus
```math
 \mathop{\mathrm{vol}}(\mathcal T_R)=\frac{\pi L}{w}\sinh^2R.
 \tag{FM11}
```
The saved closed-form tube identity, or directly closedness followed
by angular/longitudinal Cauchy--Schwarz, gives
```math
 \|\omega\|_{\mathcal T_R}^2
   \ge\frac{A_3(R)}{wL}\left|\int_\gamma\omega\right|^2,
 \qquad A_3(R)=2\pi\log\cosh R.
 \tag{FM12}
```
For the actual theta form, its period is two. Write $`N_\omega`$
for its full adelic probability norm and $`\mathcal V_X=V/m_X`$
for the actual principal marked density. Then
```math
 \frac{8\pi}{wL}
       \log\frac{\sinh(ad/2)}{\sinh(L/2)}
 \le\|\omega\|_{X,\mathrm{phys}}^2\le\mathcal V_XN_\omega.
 \tag{FM13}
```
The gain over radius one is linear in $`d+\log(1/L)`$, not
exponential in degree. It does not change the exponential threshold
for the unproved density-times-Rallis estimate.

The tube of radius FM7 lies in $`X_{\le\eta d}`$. FM4 and FM11 give
```math
 VL\ge\frac{\pi e^{cd}}{w}
       \left[
       \frac{L^2\sinh^2(ad/2)}{\sinh^2(L/2)}-L^2
       \right].
 \tag{FM14}
```
For $`L\le1/10`$ and sufficiently large $`d`$ this is
$`VL\gg w^{-1}e^{(c+a)d}`$. This is a lower bound for ambient
volume times length, not an upper bound for the actual density
ratio $`J_3`$.

## 4. An averaged off-identity kernel bound

For $`0<T\le ad`$ let
```math
 \mathcal N_T(x)=
 \#\{\gamma\in\Gamma\setminus\{1\}:
          d(\widetilde x,\gamma\widetilde x)\lt T\}.
 \tag{FM15}
```
This is lift-independent, is $`O(d^m)`$ by FHR Proposition 5.1,
and vanishes outside $`X_{\le T/2}\subset X_{\le\eta d}`$.
Consequently
```math
                 \frac1V\int_X\mathcal N_T(x)\,dx
                              \ll d^m e^{-cd}.
 \tag{FM16}
```
This estimate is uniform in the actual finite index, discriminant,
and trace field of degree $`d`$, for this fixed real group.
Unfolding gives the same estimate for the corresponding sum of
centralizer-covolume-weighted orbital integrals.

If $`b(g)`$ is supported on $`d(o,go)<T`$ and bounded by $`B`$,
the triangle inequality gives
```math
 \frac1V\int_{\Gamma\backslash G}
       \left|\sum_{\gamma\ne1}b(g^{-1}\gamma g)\right|\,dg
                       \ll B\,d^m e^{-cd}.
 \tag{FM17}
```
The compact Haar mass is one. The same operator-norm inequality
holds for a matrix kernel with pointwise operator norm at most
$`B`$; taking an unnormalized matrix trace additionally costs the
fiber dimension. No unknown compact multiplicity is discarded.

This is an averaged geometric estimate. It is not an operator-norm
bound for an arbitrary source-dependent theta Gram form. To use it
there requires an exact identity or domination, including the
source coefficients, finite lattice vector, identity term and
physical measure.

For example, Hölder gives for $`E_\omega=|\omega|^2`$ only
```math
 \int_{X_{\le\eta d}}E_\omega\,\frac{dx}{V}
       \le e^{-cd(1-1/p)}
             \|E_\omega\|_{L^p(X,dx/V)},\qquad p>1.
 \tag{FM18}
```
The relative $`L^p`$ norm of this source is a further input. Thin
volume alone cannot replace it by its probability $`L^1`$ norm.
Small measure does not preclude concentration of source energy.

## 5. Remaining target and scope

FM13 improves the existing period-energy inequality by an explicit
degree factor. FM16--FM17 are genuine uniform averaged kernel
estimates. Neither bounds $`J_3R_{\max,3}`$ or the weaker energy of
an optimized admissible source.

The next sufficient input could be a source-specific comparison of
the coupled Gram form with FM17, or a spectral trimming estimate
that retains the actual period functional. The
[cyclic-source and spectral trimming construction](spectral-trimming-and-cyclic-source.md)
provides an exact formulation of that remaining comparison. Counting the full finite
coefficient space does not determine the rank or position of its
actual theta image relative to the large-eigenvalue subspace.

The cycle argument here remains Salem-specific. FHR's theorems hold
for every fixed symmetric space; the higher-signature cycle and its
shortest-direction-versus-regulator issue require a separate proof.

## Written-proof review

The tensor researcher wrote and read FM1--FM18 against the cited primary statements. The coordinating and five-flow researchers each read the complete actual draft, reopened FHR Theorem 3.1, Proposition 5.1 and the thin-volume derivation, and passed its mathematical review. They checked the actual trace field, normal finite-index subgroup argument, rotation factor, exact collar, physical energy and volume directions, and averaged scalar/matrix kernel estimate. The imported FHR results are used with their stated hypotheses; their external dependencies were not independently re-proved. No uniform coupled theta-energy bound or formal verification is claimed.
