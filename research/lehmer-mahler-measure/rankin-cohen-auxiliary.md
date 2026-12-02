# Direct Rankin–Cohen inputs and a uniform geometric collar

**Supporting research.** For every irreducible
reciprocal unit polynomial of degree at least four, a first
Rankin–Cohen bracket gives one signed modular input whose negative
cycles avoid a Cartan tube of fixed radius. The negative index grows
with degree. The resulting normalized boundary-period lower bound
still requires an analytic upper estimate; it is not a Lehmer gap.
A second-bracket specialization retains a scalar Borcherds product
for Salem inputs. No neighbor lattice or prime is used.

## The full reciprocal lattice and the direct input

Let $`P\in\mathbb Z[z]`$ be monic, irreducible and reciprocal, of
degree $`2d\ge4`$, with unit constant coefficient and $`M(P)>1`$.
Put $`E=\mathbb Q(\alpha)`$, $`F=\mathbb Q(\alpha+\alpha^{-1})`$
and $`\iota(\alpha)=\alpha^{-1}`$. Let $`q`$ be the number of roots
outside the unit circle, counting both outer roots of each complex
quartet. The even integral lattice
```math
 L_E=\mathcal O_E,
 \qquad Q_E(x)=\mathop{\mathrm{Tr}}_{F/\mathbb Q}N_{E/F}(x)
```
has signature $`(2d-q,q)`$. Write
```math
 k=4d+3q,\qquad M=4d+1,\qquad
 L_M=L_E\oplus\langle-2M\rangle^k,
 \qquad Q_M(x,v)=Q_E(x)-M\|v\|^2.
 \tag{RC1}
```
The original integral isometry is $`C=(\alpha,I_k)`$. Its
characteristic polynomial is exactly $`P(z)(z-1)^k`$, so its total
Mahler measure is unchanged. The positive and negative indices are
```math
 p_+=2d-q\ge2,\qquad q_-=q+k=4(d+q).
```
In particular the negative index is even; no assertion that it is
at most two, or at most the positive index, is made.

Use the [Cartan path and parameter convention](higher-index-linking.md#exact-index-and-period)
already established for this trace model. Its parameter period is
$`L=\log M(P)`$; its metric length need not equal $`L`$. Scaling the
fixed auxiliary coordinates by $`\sqrt M`$ identifies its real
geometry with the previous model. Every Cartan plane contains the
entire auxiliary negative space. The balanced normal $`a_0=(1,0)`$
has $`Q_M(a_0)=d`$, and $`C^j a_0`$ meets the path at parameter $`jL`$.

Let $`A_E`$ denote the finite quadratic module of $`L_E^-`$.
[Raum's Algorithm 2.3](https://arxiv.org/pdf/1212.1834v2) gives a
positive even lattice $`P_E`$ of rank $`14d-6q`$ with this module.
No additional positive $`E_8`$ summands are needed here. Put
```math
 h_E=|O(A_E)|,
 \qquad
 g=\sum_{\sigma\in O(A_E)}
      \sigma\left(\frac{\Theta_{P_E}}{\Delta^d}\right),
 \qquad
 \vartheta=\Theta_{\langle2M\rangle^k}.
 \tag{RC2}
```
Their weights are respectively
```math
 \kappa=-5d-3q=-d-k,
 \qquad \lambda=k/2.
```
The representation of $`g\otimes\vartheta`$ is
$`\rho_{L_M^-}`$. The coefficients of $`g`$ are nonnegative integers,
its depth is $`d`$, and its coefficient at $`q^{-d}\mathbf e_0`$ is
$`h_E`$. Only $`O(A_E)`$ is averaged: averaging over the full padded
discriminant group could mix the auxiliary labels and is not used.

With $`D=(2\pi i)^{-1}d/d\tau`$, take the classical first bracket
```math
 f_0=[g,\vartheta]_1
       =\kappa g\otimes D\vartheta
           -\lambda Dg\otimes\vartheta.
 \tag{RC3}
```
It has weight
```math
 \kappa+\lambda+2
 =2-d-k/2
 =2-\mathop{\mathrm{rank}}(L_M)/2.
```
This is the normalization of [Zagier, Section 1 and printed page 60](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/BF02830874/fulltext.pdf).
For completeness, covariance needs no positive-weight hypothesis:
if $`H`$ has weight $`w`$, write $`j=c\tau+d`$ and
$`\eta=c/(2\pi i)`$ for a metaplectic lift of a matrix $`\gamma`$.
Differentiating its transformation law gives
```math
 DH(\gamma\tau)
 =j^{w+2}\rho(\gamma)DH
       +w\eta j^{w+1}\rho(\gamma)H.
 \tag{RC4}
```
The powers use the chosen metaplectic branch. The two anomalous
terms in (RC3) cancel. The bracket is consequently weakly holomorphic
for the tensor representation, including these negative and
half-integral weights. It has depth at most $`d`$.

If $`N_E`$ is a level of $`A_E`$, all exponents of $`g`$ lie in
$`N_E^{-1}\mathbb Z`$, while those of $`\vartheta`$ lie in
$`(4M)^{-1}\mathbb Z`$. Thus $`2\mathop{\mathrm{lcm}}(N_E,4M)`$
clears every Fourier denominator in (RC3). Choose such a positive
integer $`A`$ and set $`f=Af_0`$.

The isometry $`C`$ fixes $`g`$ through its discriminant action and is
the identity on the auxiliary theta factor. Therefore $`f`$ is
$`C`$-invariant. Its stabilizer in the integral orthogonal group has
finite index because the discriminant action has finite image.

## Exact coefficient signs and the fixed-radius exclusion

The zero auxiliary component satisfies
$`\vartheta_0=1+O(q^M)`$. Since $`M>d`$, only its constant term can
contribute at a total Fourier index $`n\le0`$. Hence
```math
 b_{\mu,0}(n)=-A\lambda n\,g_\mu(n)
 \quad(n\le0),
 \qquad
 c:=b_{0,0}(-d)=A\lambda d h_E>0.
 \tag{RC5}
```
All principal coefficients with auxiliary label zero are
nonnegative, and their entire constant subvector vanishes. In
particular $`b_{0,0}(0)=0`$. Constants at nonzero auxiliary labels may
be nonzero; the input is not asserted to be cuspidal. Its depth is
exactly $`d`$ by (RC5).

Fix an auxiliary coset $`\eta`$ and a principal index $`-m<0`$.
An auxiliary theta representative $`v\in\eta+\mathbb Z^k`$
contributing to that coefficient has
```math
 b=M\|v\|^2\le d-m\lt d,
 \qquad \|v\|<1/2.
```
There is at most one such representative: two would differ by a
nonzero integer vector of norm less than one. Every coordinate of
this representative lies strictly between $`-1/2`$ and $`1/2`$.
Consequently every representative of its coset has at least its
Euclidean norm. This argument is independent of the number $`k`$ of
auxiliary coordinates.

If no short representative exists the coefficient is zero.
Otherwise the whole coefficient, with no remaining auxiliary-norm
sum, is
```math
 b_{\mu,\eta}(-m)
  =A g_\mu(-m-b)\bigl(\lambda m-(d+\lambda)b\bigr).
 \tag{RC6}
```
Since $`g_\mu(-m-b)\ge0`$, a negative coefficient requires
```math
 \frac b m>\frac{\lambda}{d+\lambda}>\frac23.
 \tag{RC7}
```
The last inequality follows from $`\lambda=2d+3q/2>2d`$.

For any physical normal $`(x,w)\in L_M^\vee`$ in this component,
$`w`$ represents the same auxiliary coset, so $`M\|w\|^2\ge b`$.
At every Cartan plane $`Z`$ its negative projection therefore
satisfies $`-Q_M((x,w)_Z)\ge b`$. The
[cycle-distance formula](higher-index-linking.md#positive-input-and-a-safe-family-in-every-signature)
for a positive normal of norm $`m`$ gives
```math
 \mathop{\mathrm{dist}}(Z,D_{(x,w)})
 =\mathop{\mathrm{arsinh}}
       \sqrt{\frac{-Q_M((x,w)_Z)}m}.
```
Every negatively weighted cycle thus misses the fixed tube
```math
 \rho_0=\mathop{\mathrm{arsinh}}\sqrt{2/3}
 \tag{RC8}
```
around the entire Cartan path. Positively weighted cycles may meet
this tube away from the path. This is a negative-cycle exclusion,
not a statement that the complete divisor is supported on the path.

Every path normal has auxiliary coordinate zero, so its coefficient
is nonnegative. Each balanced translate has coefficient at least
$`c`$. The usual half-sum over opposite normals introduces no extra
factor: their orientations agree because $`q_-`$ is even.

## The normalized full-scope boundary-period inequality

The [Bruinier–Funke current and positive-ball construction](higher-index-linking.md#the-classical-current-and-transverse-chains)
apply to this input. Weak holomorphy and $`b_{0,0}(0)=0`$ give
```math
 d[\Phi(f,\psi)]+\delta_{Z(f)}=0.
 \tag{RC9}
```
The classical source is [Bruinier–Funke, Theorems 6.2(ii) and 7.2](https://www.mathematik.tu-darmstadt.de/media/algebra/homepages/bruinier/publikationen/theta_rev.pdf).
Here the lift is a singular $`(q_--1)`$-form. It is not a scalar
meromorphic function in this growing negative index.

Put $`u=f/c`$. Let $`\varepsilon=1`$ when $`C`$ preserves the
orientation of the negative plane and $`\varepsilon=2`$ otherwise.
Use the cyclic quotient by $`C^\varepsilon`$, with parameter period
$`\varepsilon\log M(P)`$. This is the same explicit orientation
cover as before; it does not replace $`P`$ by an asserted
equal-measure power.

For $`0<R<\rho_0`$, average the parametrized positive hyperbolic
$`q_-`$-balls $`B_R(t,a)`$ over one period of centres and over the
positive unit sphere in $`\gamma(t)^\perp`$. Orient the balls so
that each transverse positive-cycle intersection is positive, and
retain all multiplicities after projection to the cyclic quotient.
Define
```math
 \mathcal B_R
   =-\mathbb E_{t,a}\int_{\partial B_R(t,a)}\Phi(u,\psi),
 \qquad
 w_R=\mathop{\mathrm{artanh}}
            \frac{\tanh R}{\sqrt{2p_+}}.
```
The full [excision and bounded-intersection-count averaging proof](higher-index-linking.md#positive-hyperbolic-balls-and-their-averaged-boundary-periods)
is unchanged. The scaled auxiliary metric does not affect it. The
compact union of balls meets only finitely many contributing
normals; exceptional boundary and contained-ball parameters have
measure zero. Stokes identifies each generic period with the signed
intersection count. No interchange of absolute singular form
integrals is used.

There are no negative cycles in these balls by (RC8), and every
translated balanced cycle has coefficient at least $`c`$. The
translated-window estimate (T10), including overlapping windows,
therefore yields
```math
 \mathcal B_R\ge
       \frac{w_R}{6\varepsilon\log M(P)}.
 \tag{RC10}
```
Take the fixed radius $`R_0=\rho_0/2`$. Then
```math
 \tanh R_0=\frac{\sqrt2}{\sqrt5+\sqrt3}>\frac13.
```
Since $`p_+\le2d`$ and $`\varepsilon\le2`$,
```math
 \boxed{\displaystyle
 \mathcal B_{R_0}\ge\frac1{72\sqrt d\,\log M(P)}.}
 \tag{RC11}
```
Both geometric radii are independent of degree and discriminant.
The negative index $`q_-=4(d+q)`$ does grow with degree. The
normalization $`u=f/c`$ removes the denominator-clearing integer and
the overall multiplicity of the finite $`O(A_E)`$-sum; the normalized
average remains, and $`u`$ need not be an integral modular input.
No analytic upper bound for $`\mathcal B_{R_0}`$ is supplied.

## A second bracket retains the scalar Salem case

For a Salem polynomial take $`q=1`$ and **instead** use one auxiliary
line, $`k=1`$, still with $`M=4d+1`$. Then $`L_M`$ has signature
$`(2d-1,2)`$. Starting from Raum's rank-$`14d-6`$ lattice for
$`L_E^-`$, add $`d`$ copies of $`E_8`$ to get rank $`22d-6`$.
Form $`g`$ as in (RC2) with that positive lattice; now
$`\kappa=-d-3`$ and $`\lambda=1/2`$. Use
```math
 f_0=[g,\vartheta]_2
 =\frac{\kappa(\kappa+1)}2 g\otimes D^2\vartheta
  -(\kappa+1)(\lambda+1)Dg\otimes D\vartheta
  +\frac{\lambda(\lambda+1)}2 D^2g\otimes\vartheta.
 \tag{RC12}
```
Its weight is $`\kappa+\lambda+4=3/2-d`$, as required for the
scalar Borcherds lift. This is the second bracket in the same
[Zagier source, printed page 60](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/BF02830874/fulltext.pdf).
For the negative-weight covariance, differentiate (RC4) once more:
```math
 D^2H(\gamma\tau)
 =j^{w+4}\rho(\gamma)D^2H
  +2(w+1)\eta j^{w+3}\rho(\gamma)DH
  +w(w+1)\eta^2j^{w+2}\rho(\gamma)H.
```
Substitution in (RC12) cancels both anomalous powers of $`\eta`$.
The integer $`8\mathop{\mathrm{lcm}}(N_E,4M)^2`$ clears all its
Fourier denominators. Write $`f=Af_0`$ after such clearing.

The auxiliary-zero coefficients at $`n\le0`$ are now
```math
 b_{\mu,0}(n)=\frac{3A}{8}n^2g_\mu(n),
 \qquad c=b_{0,0}(-d)=\frac{3A}{8}d^2h_E>0.
 \tag{RC13}
```
They are nonnegative at negative indices, and their constant
subvector vanishes. All preceding depth, invariance and unique-short-
representative arguments apply.

To track the sign in a nonzero auxiliary component, put
$`D_*=d+\lambda`$. At index $`-m`$ the coefficient is
$`A g_\mu(-m-b)K(b,m)`$, where
```math
 K(b,m)=\frac12\left[
  D_*(D_*+1)b^2
  -2(\lambda+1)(D_*+1)mb
  +\lambda(\lambda+1)m^2\right].
 \tag{RC14}
```
If it is negative, dropping the first nonnegative term gives
```math
 \frac b m>
 \frac{\lambda}{2(D_*+1)}
 =\frac1{4(d+3/2)}.
```
The physical representative has at least this auxiliary norm, so
the Salem disc has no poles within radius
```math
 \rho_d^{\rm Sal}
   =\mathop{\mathrm{arsinh}}\frac1{2\sqrt{d+3/2}}
 \tag{RC15}
```
of its axis. Its primary form is $`x_+x_--Mv^2`$. At a divisor point
with projected positive norm $`m_H\le m`$, the exact point-to-axis
formula is
$`\sinh\mathop{\mathrm{dist}}=\sqrt M|v|/\sqrt{m_H}`$.
This proves (RC15) within the disc as well as the ambient cycle
distance bound. There may be additional positive off-axis zeros in
this larger collar.

The input has zero total-zero constant coefficient, so its Borcherds
product $`\Psi`$ has weight zero. No rational special divisor
contains the disc, by distinguished-embedding injectivity as in the
[rational negative-line construction](rational-negative-line.md#statement-and-quadratic-form-conventions).
The product has a positive balanced zero. Clearing its finite
section character takes a power of $`\Psi`$, not a power of $`C`$;
the original period is $`\log\tau`$.

Let $`u=f/c`$ and let $`J_a`$ be the
[second difference of horizontal logarithmic means](complex-axis-neighbors.md#the-quantitative-growth-target-on-the-disc).
For
$`0<a<\arctan(1/(2\sqrt{d+3/2}))`$, Jensen's formula and the
weight-zero lift normalization give
```math
 \frac{2\pi a}{\log\tau}
 \le\frac{J_a\log|\Psi|}{c}
 =-\frac14J_a\Phi_{L_M}(u)
 =\frac14\left|J_a\Phi_{L_M}(u)\right|.
 \tag{RC16}
```
Here $`\Psi`$ is before character clearing; its absolute value is
already $`C`$-periodic. Section powers and additive lift constants
cancel in the normalization. Additional positive zeros contribute
nonnegative Jensen terms, so no axis-only divisor identity is used.

In both constructions the auxiliary-zero constant subvector
vanishes. Any remaining $`Q=0`$ cusp vector has nonzero auxiliary
label, hence its negative projection along the path has squared
quadratic norm at least $`1/(4M)`$. This does not say that the whole
constant Fourier vector vanishes or provide an estimate for the
complete regularized lift.

## Scope and review status

The bracket operations, positive-lattice construction and theta-lift
current/product theorems are classical dependencies. Their use here
gives an explicit signed input and quantitative geometric exclusion
within the full Lehmer campaign. The remaining problem is an
analytic upper estimate for the normalized signed lift or its
averaged boundary period. Neither (RC11) nor (RC16) supplies such
an estimate or resolves the conjecture.

**Written review (2026-11-30).** The coordinating and independent
mathematical reviewers checked the complete off-file construction,
then independently reread the final repository proof and README.
Both reviews passed the positive-lattice rank and parity, the first-
and second-bracket covariance at negative and half-integral weights,
rational denominator clearing, unique short auxiliary representatives,
coefficient signs and fixed-radius exclusion. They also checked the
growing negative index, explicit orientation cover, averaged-period
constant, distinct scalar Salem specialization and Jensen lower
inequality. The source checks included the primary Rankin–Cohen
normalization, Raum's construction and the applicable Bruinier–Funke
current statements; the positive-ball averaging proof and scalar
Borcherds normalization reuse the linked reviewed arguments. The final
review included the distinction between removing the multiplicity of
a finite average and removing its arithmetic dependence. This is a
symbolic written proof. No numerical test, Lean verification, uniform
analytic upper bound or full Lehmer resolution is claimed.
