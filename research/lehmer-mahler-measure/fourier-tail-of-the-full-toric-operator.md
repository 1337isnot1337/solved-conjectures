# A frequency cutoff for the original full toric operator

The [global multiplication bound and trace duality](global-upper-bound-for-the-genus-multiplication-norm.md) give $`\|W\|_1/B_*\ge(5/4)^d`$ for the even-degree finite-split source at bounded Mahler measure and large degree. The refined mean estimate raises the lower bound to $`(\sqrt{6900}/4)^d`$ and retains an additional discriminant-dependent lower bound. The relative distribution of those singular values remains open. [Discriminant bound and toric trace](discriminant-decay-of-the-full-multiplication-packet.md#6-consequence-for-the-singular-values-of-the-toric-operator).

Let $`W:X\to Y_Z`$ be the full probability-Haar operator on the
norm-one torus from the [original trace pairing](polynomial-cutoff-on-the-binary-torus.md).
In particular $`\mathop{\mathrm{tr}}(W^*S)=P`$ for the original
genus multiplication map. The following cutoff applies to this
$`W`$ with its original real-jet projection and Petersson metric.
The same construction on just one branch applies to $`W_U`$.

Use the [arithmetic cylinder and its constants](hilbert-geodesic-cylinder-and-fourier-norm.md),
including its compact open $`K`$, finite norm-one subgroup $`U`$,
strip $`a`$, primary period $`T=mL`$, and constant $`C_3`$.
The full torus consists of $`b_0=h[K_T:U]/m`$
[equal-probability branches](positive-period-on-one-archimedean-branch.md).
On branch $`j`$, evaluate at a finite norm-one idele $`t_j`$ and
write $`g_j(s)`$, $`b_{j,\nu}(s)`$ for an output and the binary
forms in the primary analytic trivialization. The definite angles
cancel in the trace pairing. The compact finite $`U`$ fixes the data.

## A contraction on every finite branch

The cylinder estimate (2) has the **same** $`C_3`$ on each branch.
Indeed, a returning rational matrix on the finite patch $`t_j K`$
stabilizes the local fractional lattices $`t_{j,v}O_{E,v}`$.
For the map $`p x+q\bar x`$, conjugating by multiplication by
$`t_{j,v}`$ changes its second coefficient to
$`q\bar t_{j,v}/t_{j,v}`$. This lies in the local relative
codifferent by the same integral-basis computation. The quotient
$`\bar t_{j,v}/t_{j,v}`$ has relative norm one at every finite
place. Taking ideal norms gives $`|N_{E/\mathbb Q}q|\ge1/R`$ whenever
$`q\ne0`$. The archimedean return bound is identical. For a toric
return the allowed rational units are unchanged by conjugation,
since the torus commutes with $`t_j`$. The patch has the same Haar
volume and the central multiplicity is unchanged. This argument
requires only the multiplicity on each individual branch.

Let $`g_{j,n}`$ denote the Fourier coefficients of $`g_j`$,
with frequencies $`\xi_{j,n}=(2\pi n+\phi_j)/T`$ for its unitary
boundary phase $`e^{i\phi_j}`$. Define
```math
 I_{j,n}=\int_{-a}^a\cos(2y)e^{-2\xi_{j,n}y}\,dy,\qquad
 J_jG=(\sqrt{C_3 I_{j,n}}\,g_{j,n})_n .
```
The cylinder estimate makes each $`J_j:Y_Z\to\ell^2(\mathbb Z)`$
a contraction, independently of the number of output forms.

## Binary coefficients on a contour that preserves the original jets

Write $`f^\#(z)=\overline{f(\bar z)}`$ and set
```math
 k_j(z)=\sum_\nu b_{j,\nu}(z)b_{j,\nu}^\#(z),\qquad
 h_{j,\nu}(z)=\frac{\lambda_j(z)b_{j,\nu}^\#(z)}{k_j(z)} .
```
Here $`\lambda_j(z)`$ continues the compensating character on the
branch, including its constant finite phase. On the real circle
$`k_j=\sum_\nu |b_{j,\nu}|^2`$ is nonzero away from isolated
points. At a common real zero of least binary order $`m_0`$ it has
order $`2m_0`$. Every $`g_j`$ in the original $`Y_Z`$ vanishes
to order at least $`m_0`$ there. This makes $`g_j h_{j,\nu}`$
holomorphic through each real zero for every input column $`\nu`$.

The function $`k_j`$ is periodic on the complex strip by analytic
continuation of its real periodicity. Compactness of one period
and isolated zeros provide a neighborhood of the real line
containing no nonreal zero of $`k_j`$. Take a height $`0<y_j<a/4`$
inside that neighborhood. No pole is crossed for any $`g_jh_{j,\nu}`$.
The contour integrals at heights zero and $`y_j`$ agree, including
the removable values at height zero. No additional jets are imposed
on $`Y_Z`$.

Put $`H_{j,\nu}(s)=h_{j,\nu}(s+i y_j)`$ and
```math
 c_{j,\nu n}=\mathop{\mathrm{av}}_s
                  e^{i\xi_{j,n}s} H_{j,\nu}(s),\qquad
 (V_je_\nu)_n=
    \frac{e^{-\xi_{j,n}y_j}\overline{c_{j,\nu n}}}
         {\sqrt{C_3 I_{j,n}}},\qquad
 M_j^2=\mathop{\mathrm{av}}_s\sum_\nu |H_{j,\nu}(s)|^2 .
```
The product of the two boundary phases is one, so Parseval gives
$`\sum_{\nu,n}|c_{j,\nu n}|^2=M_j^2`$. The latter is finite on
the chosen contour. Pairing Fourier series there shows that the
actual branch contribution is $`W_j=J_j^* V_j`$. Indeed its
column functional evaluated on $`G`$ is
$`\sum_n g_{j,n}e^{-\xi_{j,n}y_j}c_{j,\nu n}`$. This uses the
Petersson inner product linear in the first slot.

Stack $`J=b_0^{-1/2}(J_j)_j`$ and $`V=b_0^{-1/2}(V_j)_j`$ in
the Hilbert direct sum of the branch sequence spaces. By identifying
each countable set of indices with a subset of $`\mathbb N`$, all
these spaces can be placed in a single $`\ell^2(\mathbb N)`$. Then
```math
 W=J^*V,\qquad W^*W=V^* A V,\qquad A=JJ^*,\qquad
 0\preceq A\preceq I .                                           \tag{1}
```
Only the triangle bound for the branch probabilities is needed for
contractivity. The off-diagonal branch entries of $`A`$ retain their
global Petersson correlations.

## Trace-norm tail and the finite positive matrix

Let $`P_B`$ keep $`|\xi_{j,n}|\le B`$ on each branch,
$`W_B=J^*P_B V`$, and
$`r_B=b_0(1+\lfloor TB/\pi\rfloor)`$. Then $`W_B`$ has rank at
most $`r_B`$. Take $`a_1=a/2`$, $`\delta_j=a_1-y_j\ge a/4`$.
For the eigenvalues $`\lambda_\ell(W^*W)`$ in decreasing order,
define the following explicit remainder:
```math
 \begin{aligned}
 E_B&=\frac1{b_0}\sum_j
 \frac{\sqrt{2}\,M_j e^{-\delta_j B}}{
 \sqrt{ C_3(a-a_1)\cos(2a)\,[1-e^{-4\pi\delta_j/T}] }}
 \\[2pt]
 \sum_{\ell>r_B}\sqrt{\lambda_\ell(W^*W)}
 &\le \|W-W_B\|_1\le E_B .
 \end{aligned}                                                      \tag{2}
```
To prove this, express each discarded frequency as a rank-one row
of $`V_j`$. Its trace norm is its Euclidean row norm. On the
interval opposite in sign to the frequency,
$`I_{j,n}\ge(a-a_1)\cos(2a)e^{2a_1|\xi_{j,n}|}`$.
Cauchy–Schwarz over the rows gives their total trace norm bounded
by $`M_j/\sqrt{C_3(a-a_1)\cos(2a)}`$ times the square root of
$`\sum_{|\xi_{j,n}|>B}e^{-2\delta_j|\xi_{j,n}|}`$. On each of
the two tails the spacing is $`2\pi/T`$. Their combined geometric
sum is at most $`2e^{-2\delta_jB}/(1-e^{-4\pi\delta_j/T})`$.
Use $`\|J_j\|\le1`$ and the branch-average triangle inequality.
Finally the trace norm of the error of any rank-$`r_B`$ approximation
dominates the indicated singular-value tail by min-max.

Set $`A_B=P_B A P_B`$, $`G_B=P_B V V^* P_B`$, both restricted to
the retained coordinates. The exact finite part is
```math
 \|W_B\|_1=\mathop{\mathrm{tr}}
      \sqrt{A_B^{1/2}G_B A_B^{1/2}},\qquad
 \|W\|_1\le \|W_B\|_1+E_B .                                     \tag{3}
```
This follows from the shared positive spectrum of $`D^*D`$ and
$`DD^*`$ for $`D=A_B^{1/2}P_B V`$. In particular the whole error
bound in (2) uses the binary functions, finite levels, and the
explicit cylinder constants. The Petersson coefficient matrix is
needed only in (3).

With $`a=\pi/8`$, the decay exponent in physical frequency is at
least $`\pi/32`$ in every sufficiently large degree under the
bounded-Salem hypotheses. One fixes a transverse radius
$`r<\mathop{\mathrm{arsinh}}(1)`$ and applies (1) of the cylinder
note at its fixed primary radius. A cutoff uniform in *rank* at the
Salem scale would also require control over $`b_0,T,M_j/\sqrt{C_3}`$
and the finite part in (3). The explicit exponential rate alone
does not supply those controls.

## Simultaneous arithmetic separation gives a stronger positive-operator bound

A return from branch $`j`$ to branch $`k`$ implies
$`t_{k,v}^{-1}\gamma t_{j,v}\in K_v`$ when $`K`$ is a product,
and the same local lattice preservation follows for any $`K`$ as
chosen above. The antilinear coefficient is now
$`q\bar t_{j,v}/t_{k,v}`$. Both finite ideles have relative norm
one. The preceding codifferent norm bound and the archimedean
bounds therefore still force $`q=0`$. Thus every such return comes
from a rational multiplier $`p\in T^1(F)`$, with
$`p_f t_j U=t_k U`$. A multiplier between two different branches
can generate a fractional ideal.

Fix a lift in the union of all the fundamental cylinders. Among
its returning translates, two rational multipliers of the same
primary sign have ratio positive at the primary place, hence in
the archimedean identity component of the norm-one torus. Their
target finite representatives then define the same branch in
$`T^1(F)\backslash T^1(\mathbb A)/(T^1(F_\infty)^+U)`$.
Once their target branch is fixed, the ratio of these multipliers
has finite component in $`U`$. It is a positive norm-one unit,
hence a power of $`\beta^m`$. A nonidentity such power moves the
primary footpoint by a nonzero multiple of $`T`$, whereas every
target footpoint belongs to $`[0,T)`$. Thus at most one returning
translate is possible per sign. This includes the central sign and
bounds the total adelic multiplicity by two across *all* branches.

Integrate the squared norm over the entire union before dividing
by the quotient volume. The disk and strip integrations now give
```math
 \|G\|_{\rm prob}^2 \ge \frac{w_K}{2}
                    \sum_j \|J_jG\|^2,\qquad
 A\preceq \eta I,\qquad
 W^*W\preceq\eta V^*V,\qquad
 \eta=\min\{1,2/(w_K b_0)\}.                                     \tag{4}
```
Here $`w_K`$ entered $`C_3`$ as the individual-branch multiplicity.
The identity $`b_0=h[K_T:U]/m`$ and the definition of $`m`$ as the
order of one element of $`K_T/U`$ give $`b_0\ge h=\dim X`$.
This is precisely the relation needed to turn a Hilbert–Schmidt
error into a trace-norm estimate with a bounded coefficient.

Put $`M^2=b_0^{-1}\sum_j M_j^2`$ and $`\delta=a/4`$. Apply
the lower bound for $`I_{j,n}`$ and Parseval directly to the
squared Euclidean row norms. It gives
```math
 \|(I-P_B)V\|_{\rm HS}
 \le \frac{M e^{-\delta B}}{\sqrt{C_3(a-a_1)\cos(2a)}} .
```
Since the domain has dimension $`h`$, (4) yields
```math
 \|W-W_B\|_1\le \sqrt{\eta h}\,\|(I-P_B)V\|_{\rm HS}
 \le \sqrt{\frac{2}{w_K}}\,
       \frac{M e^{-\delta B}}{\sqrt{C_3(a-a_1)\cos(2a)}}
 =:\widetilde E_B .                                               \tag{5}
```
This bound has neither a sum over the frequency lattice nor a
multiplicative loss from the number of branches or the dimension
of the cusp space. Their arithmetic can still enter $`M`$ and $`C_3`$.

The frequency rank bound $`r_B`$ in (2) is already at least $`h`$
on the full packet. To obtain a nontrivial *index* cutoff, let
$`\mu_i(B)`$ be the decreasing eigenvalues of the binary matrix
$`V^*P_B V`$, and project the input onto its first $`r`$ eigenvectors
by $`Q_r`$. The matrix $`J^*P_BVQ_r`$ has rank at most $`r`$.
For $`0\le r\le h`$, its residual inside the band has rank at most
$`h-r`$ and Hilbert–Schmidt norm at most
$`\sqrt{\eta\sum_{i>r}\mu_i(B)}`$. Thus
```math
 \boxed{\displaystyle
 \sum_{i>r}\sqrt{\lambda_i(W^*W)}
 \le \widetilde E_B+
 \sqrt{\eta(h-r)}\,\sqrt{\sum_{i>r}\mu_i(B)} ,\qquad
 \sqrt{\eta(h-r)}\le\sqrt{2/w_K}.}                               \tag{6}
```
Only the binary restrictions occur in the remaining eigenvalue
tail. The finite leading term itself can be evaluated from the
same Petersson and binary matrices as in (3), replacing $`P_BV`$
by $`P_BVQ_r`$. To compare (5) and (6) with the genus target one
needs effective estimates of the binary contour mass and the
concentration of this positive binary matrix as the field varies.

## The bandwidth this explicit estimate needs at the Salem scale

Fix $`a=\pi/8`$. Write $`\mathcal B:e_\nu\mapsto b_\nu`$ in the
actual Petersson metric and $`F_{\rm tail}=\widetilde E_0`$ for
the prefactor in (5). Its size has an arithmetic lower bound.
On the chosen contour Cauchy–Schwarz in the binary index gives
```math
 \sum_\nu|H_{j,\nu}(s)|^2
 \ge \frac{|\lambda_j(s+iy_j)|^2}{
                     \sum_\nu |b_{j,\nu}(s+iy_j)|^2}.
```
Indeed $`k_j`$ is the pairing of the two binary vectors at
$`s+iy_j`$ and $`s-iy_j`$. Their squared norms bound $`|k_j|^2`$.
The continued character has squared modulus at least
$`e^{-|\omega|a/2}`$ because $`y_j<a/4`$ and $`|\omega|`$ is
the common primary angular frequency.

For the binary strips the Fourier weight is
$`I_1(\xi)=\int_{-a}^a\sec(2y)e^{-2\xi y}\,dy`$.
Integrating on the opposite-sign interval $`a/2\le |y|\le a`$
gives $`I_1(\xi)\ge (a/2)e^{a|\xi|}\ge(a/2)e^{-2\xi y_j}`$.
Apply the same simultaneous-cylinder count with weight one to each
binary form, then add the inequalities and divide by $`b_0`$. This yields
```math
 \frac1{b_0}\sum_j\mathop{\mathrm{av}}_s\sum_\nu
     |b_{j,\nu}(s+iy_j)|^2
 \le \frac{4\|\mathcal B\|_{\rm HS}^2}{a w_K b_0 C_1}.
```
The harmonic-arithmetic mean inequality and the definition of
$`F_{\rm tail}`$ now give
```math
 M^2\ge e^{-|\omega|a/2}\frac{a w_K b_0 C_1}{4\|\mathcal B\|_{\rm HS}^2},
 \qquad
 F_{\rm tail}^2\ge
 \frac{e^{-|\omega|a/2} b_0 C_1}
      {\cos(2a) C_3\|\mathcal B\|_{\rm HS}^2}.                    \tag{7}
```

The required trace-norm scale is $`B_* =4^d\sqrt{hL}\,P/D`$.
The norm-one torus coefficient $`P`$ satisfies
$`0<P\le P_U\le D^{o(1)}`$. For the first comparison average
the same projective torus Fourier expansion on $`j(A)`$ and on
$`j(A_U)`$. Every character trivial on the larger subgroup is
trivial on the smaller one, and all contributing terms are
nonnegative on the identity branch. The last inequality follows
from the [whole branch upper bound](upper-bound-on-the-localized-genus-period.md).
Also $`|\omega|=o(d)`$ and the binary estimate following (4) of
the [cylinder calculation](hilbert-geodesic-cylinder-and-fourier-norm.md)
sums over $`h`$ columns to give
$`\|\mathcal B\|_{\rm HS}^2\le 2^{-d}D^{-1+o(1)}/L`$.
Using $`C_1\ge C_3`$ and $`b_0\ge h`$ in (7) proves
```math
 \log(F_{\rm tail}/B_*)\ \ge
   (3/2-o(1))\log D-\tfrac12 d\log 8 .                           \tag{8}
```
Since $`D\ge58.6^d e^{-70}`$, the right side grows at least as a
positive constant times $`\log D`$. For (5) itself to give
$`\widetilde E_B\le B_* e^{o(d)}`$, its bandwidth must therefore
grow at least proportionally to $`\log D`$. This is a necessary
bandwidth for the stated explicit error bound. The actual error
$`\|W-W_B\|_1`$ can be smaller, and (8) places no lower bound on
the eigenvalues of $`W^*W`$.

## Selecting actual branch frequencies for the finite-dimensional part

Let $`D_B=P_BV`$ and let $`u_i`$ be its row Riesz vectors in the
binary input space. For a set $`S`$ of row indices put
$`d_S=\det(\langle u_i,u_j\rangle)_{i,j\in S}`$ and
$`e_k=\sum_{|S|=k}d_S`$, with $`e_0=1`$. These are nonnegative
quantities determined by the binary forms. Cauchy–Binet identifies
$`e_k`$ with the elementary symmetric polynomial of degree $`k`$
in the $`\mu_i(B)`$. If $`e_r>0`$, choose $`r`$ rows with
probability $`d_S/e_r`$ and project onto their span by $`Q_S`$.
Gram–Schmidt gives
$`d_{S\cup\{i\}}=d_S\|(1-Q_S)u_i\|^2`$ for $`i\notin S`$
and independent $`S`$. Summing over all such pairs counts each
positive determinant of order $`r+1`$ exactly $`r+1`$ times. Hence
```math
 \mathbb E\|D_B(I-Q_S)\|_{\rm HS}^2=(r+1)e_{r+1}/e_r .
```
This is the Gram determinant proof of the row volume-sampling
identity. [Deshpande, Rademacher, Vempala and Wang](https://theoryofcomputing.org/articles/v002a012/).

Some $`r`$ actual branch-frequency rows achieve this mean or
better. For their rank-$`r`$ approximation $`J^*D_BQ_S`$, (4)–(5)
give the trace-norm error bound
```math
 \widetilde E_B+
   \sqrt{\eta(h-r)(r+1)e_{r+1}/e_r}.
```
If $`e_r=0`$, the band has rank below $`r`$ and any row basis spans
it. The determinant target is comparable to the binary spectral
one at fixed $`r`$:
```math
 \sum_{i>r}\mu_i(B)
 \ \le\ (r+1)e_{r+1}/e_r
 \ \le\ (r+1)\sum_{i>r}\mu_i(B)\qquad(e_r>0).
```
For the left inequality, sum each $`r`$-fold eigenvalue product
times the sum of eigenvalues outside its index set. The latter sum
dominates the tail. For the right inequality, every product of
$`r+1`$ eigenvalues includes an index above $`r`$. Thus bounding
two consecutive sums of binary Gram determinants would select a
finite input subspace at the required scale. No such arithmetic
determinant estimate is currently available here.

## Measuring a relative spectral tail at finite bandwidth

The finite matrix in (3) gives a fieldwise test for any proposed
rank, including a rank chosen independently of the field. Write
$`s_i(U)`$ for singular values in decreasing order, with trailing
zeros, $`N(U)=\|U\|_1`$, and
$`\rho_r(U)=\sum_{i>r}s_i(U)/N(U)`$ for $`N(U)>0`$.
Let $`\varepsilon_B=\widetilde E_B`$ from (5) and assume
$`N_B=N(W_B)>0`$. Then
```math
 \left|\rho_r(W)-\rho_r(W_B)\right|
 \le\frac{\varepsilon_B}{\max(N(W),N_B)}
 \le\frac{\varepsilon_B}{N_B}.                                    \tag{9}
```
Indeed $`H_r(U)=\sum_{i\le r}s_i(U)`$ is a Ky Fan norm (or zero
for $`r=0`$). The tail $`Z_r(U)=N(U)-H_r(U)`$ is the trace-norm
distance to the set of rank-at-most-$`r`$ operators, by singular-value
truncation. Both are 1-Lipschitz in trace norm. Write $`x=\rho_r(W)`$.
Then $`N_B(\rho_r(W_B)-x)`$ equals
$`(1-x)(Z_r(W_B)-Z_r(W))-x(H_r(W_B)-H_r(W))`$.
Its absolute value is at most $`\varepsilon_B`$. Interchanging the
two operators gives the other denominator. Positivity of the
original trace pairing gives $`N(W)>0`$.

There is a sharper estimate directly on the normalized eigenvalues
of $`W^*W`$. Put $`e_B=\sqrt{\eta w_K/2}\,\varepsilon_B`$.
Before converting Hilbert–Schmidt to trace norm in (5), (4) gives
$`\|W-W_B\|_{\rm HS}\le e_B\le\varepsilon_B/\sqrt{b_0}`$.
The eigenvalues of $`A_B^{1/2}G_B A_B^{1/2}`$ are
$`t_i^2=s_i(W_B)^2`$. Write $`s_i=s_i(W)`$, also in decreasing
order. Then
```math
 \left|\frac{\sum_{i>r}s_i^2}{\sum_i s_i^2}
           -\frac{\sum_{i>r}t_i^2}{\sum_i t_i^2}\right|
 \le\frac{e_B}{\max(\|W\|_{\rm HS},\|W_B\|_{\rm HS})}
 \le\frac{\varepsilon_B}{\sqrt{b_0}\,(\sum_i t_i^2)^{1/2}} .     \tag{10}
```
In fact this bound applies to any subset of the ordered indices.
The singular-value vectors satisfy $`\|s-t\|_2\le e_B`$. To see
this, expand the squared Hilbert–Schmidt distance and use von
Neumann's trace inequality $`\mathrm{Re}\,\mathrm{tr}(W^*W_B)
\le\sum_i s_i t_i`$. Let $`x=s/\|s\|_2`$, $`y=t/\|t\|_2`$,
and let $`\theta`$ be their angle. By Cauchy–Schwarz the total
variation of the two squared-coordinate distributions is at most
$`\tfrac12\|x-y\|_2\|x+y\|_2=\sin\theta`$. The distance from
$`s`$ to the line spanned by $`t`$ is $`\|s\|_2\sin\theta`$
and it is at most $`\|s-t\|_2`$. Interchanging the vectors gives
the larger denominator in (10). In particular each eigenvalue
lies between $`(\max\{0,t_i-e_B\})^2`$ and $`(t_i+e_B)^2`$,
and $`|\|W\|_{\rm op}-t_1|\le e_B`$.

The constants in (9)–(10) are independent of the ambient dimensions.
For a given field the right side of (10) is computable from the
binary contour mass, the cylinder data and the finite matrix.
Uniform arithmetic
control requires estimating the finite spectra and the error
relative to their size as the field varies. The
[rank-one evaluation on the displaced segment](genus-growth-and-mass-in-transverse-disks.md#a-shorter-segment-and-the-exact-remaining-evaluation-scale)
gives the same trace pairing after rescaling. Its leading eigenvalue
is governed by the binary and cusp evaluation norms at that point.

Two independent readers checked (1)–(8), including the cross-branch
return count, the trace-norm conversion, and the bandwidth comparison.
The geodesic Fourier expansions in Section 5 of Ghosh, Reznikov and
Sarnak provide a related comparison for arithmetic surfaces. Their
period bound (5.0.1) is an additional hypothesis there. The estimates
above keep the field degree, the contour mass and the input Gram
matrix explicit. [Ghosh, Reznikov and Sarnak](https://arxiv.org/pdf/1510.02963#page=20).
