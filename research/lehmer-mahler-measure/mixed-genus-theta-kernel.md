# The mixed genus-theta kernel and finite norm-torus averages

**Supporting research, 2026-12-01.** This note identifies the
literal mixed kernel of the auxiliary genus theta in the Salem
construction. It retains the compact torus average, the affine
Poisson phases and the binary weight. It also records exact
odd-place compact factors, a finite-field radial Fourier gap,
finite-ring norm-circle bounds and a depth-uniform channel estimate
modulo the full commutant.

These are supporting calculations toward the existing
[coupled lower bound](auxiliary-genus-theta-correlation.md#5-the-remaining-coupled-lower-bound).
They do not prove that lower bound. The field spectral calculation
uses classical Gauss and Jacobi identities; it is not presented as
a new standalone result. The arithmetic cycle remains Salem-only,
and the original full reciprocal-signature objective is unchanged.

## 1. The common finite module and the actual genus average

Keep $`A=F(\sqrt{-3})`$, $`P=2O_A`$ and the
[maximal-order auxiliary source](maximal-order-auxiliary-source.md#1-exact-lattice-covolume-and-a-positive-poisson-identity).
Embed $`A`$ in $`V=\mathbb C^d=\mathbb R^{2d}`$ with
Euclidean squared norm $`\sum_j|x_j|^2`$ and trace
polar pairing twice the Euclidean dot product.
Write $`P^\#`$ for the trace-polar
dual and $`D=P^\#/P`$. Its basis vectors are orthonormal.
For a finite norm-one idele $`t`$, define
```math
 \Theta_{t,\gamma}(\tau)
 =\sum_{\substack{x\in A\\t^{-1}x\in\gamma+\widehat P}}
       \exp\!\left(2\pi i\sum_j\tau_j|x_j|^2\right),
 \qquad \gamma\in D.
 \tag{MK1}
```
The summation set is a coset of
$`P_t=A\cap t\widehat P`$. The finite action of $`t`$
identifies its discriminant module with the common coefficient
module in MK1. These lattices have the same Euclidean covolume
$`c_+`$ as $`P`$.

For $`b\in T_A(F)`$, change variables by $`b`$.
Its action at every real place is a rotation, so
$`\Theta_{bt}=\Theta_t`$. An element $`k\in K_A`$
permutes $`D`$, giving a unitary action on $`\Theta_t`$.
It need not fix this full vector. Let $`P_{K_A}`$ be
probability averaging for that finite compact action. The
representative-independent full genus vector is
```math
                 \Theta_{\rm gen}
                    =\frac1{h_A}\sum_iP_{K_A}\Theta_{t_i}.
 \tag{MK2}
```
Its zero component is the
[probability genus theta](auxiliary-genus-theta-correlation.md#1-exact-coefficients-of-the-probability-genus-theta).
The compact auxiliary torus fixes the actual diagonal modular
cyclic module $`C_+`$ pointwise: it fixes its seed and commutes
with the modular Weil action. Thus
```math
 P_{C_+}(H\otimes\Theta_{\rm gen})
       =\frac1{h_A}\sum_iP_{C_+}(H\otimes\Theta_{t_i}).
 \tag{MK3}
```
This is the precise redundancy of compact averaging after the
specified cyclic projection. It does not transfer the individual
full-vector lower bound AS3 through either projection.

## 2. The pair lattice and its shifted Poisson formula

For finite norm-one ideles $`s,t`$, put
```math
 \Gamma_{s,t}=
 \left\{(x,y)\in A^2:
   s^{-1}x,t^{-1}y\in\widehat{P^\#},
   \quad s^{-1}x-t^{-1}y\in\widehat P\right\}.
 \tag{MK4}
```
This is a full lattice in $`V\oplus V`$. It contains
$`P_s\oplus P_t`$. With the first slot linear,
```math
 K_{s,t}(\tau)
 :=\langle\Theta_s(\tau),\Theta_t(\tau)\rangle
 =\sum_{(x,y)\in\Gamma_{s,t}}
   \exp\!\left(2\pi i\sum_j
     [\tau_j|x_j|^2-\bar\tau_j|y_j|^2]\right).
 \tag{MK5}
```
All sums converge absolutely at positive heights.

Let $`L_{s,t}`$ be the image of $`\Gamma_{s,t}`$ under
$`(x,y)\mapsto x-y`$, and put
$`W_{s,t}=\{w:(w,w)\in\Gamma_{s,t}\}`$.
These are full lattices: all relevant rational lattices are
commensurable, and $`P_s\cap P_t\subset W_{s,t}`$.
For each $`a\in L_{s,t}`$, choose $`w_a`$ with
$`(w_a+a/2,w_a-a/2)\in\Gamma_{s,t}`$.
Its possible values are exactly $`w_a+W_{s,t}`$;
choose $`w_0=0`$.

For $`\tau=u+iv`$, set
$`U=\mathop{\mathrm{diag}}(u_1,u_1,\ldots,u_d,u_d)`$
and $`Y=\mathop{\mathrm{diag}}(v_1,v_1,\ldots,v_d,v_d)`$.
Substitution of $`x=w+a/2`$, $`y=w-a/2`$ gives
```math
 K_{s,t}(\tau)
 =\sum_{a\in L_{s,t}}e^{-\pi a^{\mathsf t}Ya}
     \sum_{w\in w_a+W_{s,t}}
         e^{-4\pi w^{\mathsf t}Yw+4\pi i w^{\mathsf t}Ua}.
 \tag{MK6}
```
Let $`W^*`$ be the Euclidean dual of $`W=W_{s,t}`$.
Poisson summation in $`w`$ gives
```math
 K_{s,t}(\tau)
 =\frac{1}{4^d\mathop{\mathrm{covol}}(W)\prod_jv_j}
 \sum_{\substack{a\in L_{s,t}\\k\in W^*}}
  \exp\!\left[-\pi\left(
    a^{\mathsf t}Ya+
    \tfrac14(k-2Ua)^{\mathsf t}Y^{-1}(k-2Ua)\right)\right]
  e^{2\pi i k\cdot w_a}.
 \tag{MK7}
```
Changing $`w_a`$ by $`W`$ leaves the phase unchanged.
The Fourier Gaussian contributes
$`\det(4Y)^{-1/2}=4^{-d}(\prod_jv_j)^{-1}`$.
The displayed positive quadratic form is nondegenerate on the
product lattice, so the double Gaussian converges absolutely.
This also justifies summing the Poisson identities.

When $`s=t`$, one has $`L_{s,s}=P_s`$ and
$`W_{s,s}=P_s^\#`$. The half-containment
$`P_s/2\subset P_s^\#`$ permits $`w_a=0`$ for every
$`a`$. Also $`(P_s^\#)^*=2P_s`$ and
$`\mathop{\mathrm{covol}}(P_s^\#)=1/(4^dc_+)`$.
Thus MK7 recovers exactly AS3. For mixed pairs, the affine
phase is retained; its deletion would require another identity.

## 3. Genus averaging and the remaining binary weight

Self-adjoint probability averaging gives
```math
 \|\Theta_{\rm gen}(\tau)\|^2
 =\frac1{h_A^2}\sum_{i,j}\int_{K_A}
                  K_{t_i,t_jk}(\tau)\,dk.
 \tag{MK8}
```
Only one compact integral remains, but it is essential.
The action has finite image on $`D`$. Reversing $`s,t`$
conjugates $`K_{s,t}`$, and the complete expression is
nonnegative by its norm interpretation. Its individual Poisson
summands need not be nonnegative.

At $`u=0`$, every original summand in MK6 is nonnegative.
Retain $`a=0`$, then apply the positive Gaussian Poisson
identity on $`W`$. This proves
```math
 \left(\prod_jv_j\right)K_{s,t}(iv)
       \ge\frac1{4^d\mathop{\mathrm{covol}}(W_{s,t})},
 \tag{MK9}
```
and hence
```math
 \left(\prod_jv_j\right)\|\Theta_{\rm gen}(iv)\|^2
 \ge\frac1{h_A^24^d}\sum_{i,j}\int_{K_A}
          \mathop{\mathrm{covol}}(W_{t_i,t_jk})^{-1}\,dk.
 \tag{MK10}
```
These are specified arithmetic covolumes. No uniform lower bound
for their complete average is proved. The purely imaginary
slice has measure zero in the Petersson domain.

For $`(x,y)\in\Gamma_{s,t}`$, one has
$`N_{A/F}(x)-N_{A/F}(y)\in\mathfrak d_F^{-1}`$:
the finite preimages
differ by $`P`$, and pairing $`P^\#`$ with every
$`O_F`$ multiple of $`P`$ has integral trace.
Thus horizontal averaging over an $`O_F`$ translation
domain retains precisely pairs with
$`N_{A/F}(x)=N_{A/F}(y)`$,
with nonnegative Gaussian weights.

Multiplication by the actual binary period changes the condition
to $`\xi+N_{A/F}(x)=\eta+N_{A/F}(y)`$, weighted by
$`a_H(\xi)\overline{a_H(\eta)}`$. These weights need not
be nonnegative. Unweighted horizontal positivity therefore
does not prove the required binary-weighted lower bound.

## 4. The exact diagonal compact factors

In a diagonal class pair $`s=t_i`$, $`t=t_i k`$,
```math
 W_{t_i,t_i k}
 =A\cap t_i\{z\in\widehat{P^\#}:
                     (1-k^{-1})z\in\widehat P\}.
 \tag{NF1}
```
This is a rational lattice defined by finite local conditions;
it is not multiplication in the real vector space by a finite
idele. Its reference lattice $`A\cap t_i\widehat{P^\#}`$
has the same covolume as $`P^\#`$. The preimage of
$`\ker(1-k:D\to D)`$ has index
$`|D|/|\ker(1-k)|`$, so
```math
 \frac{\mathop{\mathrm{covol}}(W_{t_i,t_i k})^{-1}}
      {\mathop{\mathrm{covol}}(P^\#)^{-1}}
       =\frac{|\ker(1-k:D\to D)|}{|D|}.
 \tag{NF2}
```
Burnside's double count, with probability Haar measure, yields
```math
 \int_{K_A}\frac{|\ker(1-k:D\to D)|}{|D|}\,dk
       =\frac{\#(K_A\backslash D)}{|D|}.
 \tag{NF3}
```
This is a factor of the diagonal terms in MK10, not a
replacement for its other class terms or the binary weight.

Let $`O`$ now be a complete discrete valuation ring of odd
residue characteristic, uniformizer $`\pi`$ and residue
cardinality $`q`$. Suppose $`A_v/F_v`$ is split or unramified
quadratic and $`P_v=O_{A_v}`$. If the absolute different
exponent is $`\delta`$, then, as a norm-torus set,
```math
                     D_v\simeq O_{A_v}/\pi^\delta O_{A_v}.
 \tag{NF4}
```
The scalar identification commutes with the torus.

In the inert case, on the stratum
$`x=\pi^{\delta-r}u`$, $`1\le r\le\delta`$, the unit
norm map modulo $`\pi^r`$ is onto. Its norm-one kernel
has size $`(q+1)q^{r-1}`$ and lifts to the compact torus.
Its orbits are the unit norm fibers, so the number of orbits
on this stratum is $`(q-1)q^{r-1}`$.
Including the origin,
```math
 \#(K_{A,v}\backslash D_v)=q^\delta,\qquad
 \int_{K_{A,v}}\frac{|\mathop{\mathrm{Fix}}(k)|}{|D_v|}\,dk
                         =q^{-\delta}.
 \tag{NF5}
```

In the split case write $`R=O/\pi^\delta`$.
The action on $`R^2`$ is
$`(x,y)\mapsto(ux,u^{-1}y)`$. Zero contributes one
orbit; the one-nonzero-coordinate strata contribute
$`2\delta`$. For both coordinates nonzero, put
$`m=\delta-v(x)`$, $`n=\delta-v(y)`$.
There are $`(q-1)^2q^{m+n-2}`$ pairs, with stabilizer
$`u\equiv1\pmod{\pi^{\max(m,n)}}`$.
Their orbit count is $`(q-1)q^{\min(m,n)-1}`$.
Summing gives
```math
 \begin{aligned}
 \#(K_{A,v}\backslash D_v)
 &=1+2\delta+(q-1)\sum_{r=1}^{\delta}
                 [2(\delta-r)+1]q^{r-1}
 \\ &=q^\delta+\frac{2(q^\delta-1)}{q-1},
 \\ \int_{K_{A,v}}\frac{|\mathop{\mathrm{Fix}}(k)|}{|D_v|}\,dk
 &=q^{-\delta}
       \left[1+\frac{2(1-q^{-\delta})}{q-1}\right].
 \end{aligned}
 \tag{NF6}
```
Both local factors are one for $`\delta=0`$.
Equivalently, Burnside uses
$`|\mathop{\mathrm{Fix}}(u)|=q^{2\min(v(u-1),\delta)}`$.
The valuation-zero class has $`(q-2)q^{\delta-1}`$
units, the valuation-$`j`$ class has
$`(q-1)q^{\delta-j-1}`$ for $`1\le j\lt\delta`$,
and the identity has capped valuation $`\delta`$.

For any set $`S`$ of these odd different-supported places,
put $`D_S=\prod_{v\in S}q_v^{\delta_v}`$. Then
```math
 \prod_{v\in S}\int_{K_{A,v}}
        \frac{|\mathop{\mathrm{Fix}}(k)|}{|D_v|}\,dk
       =D_S^{-1}C_S,\qquad
 1\le C_S\le\prod_{v\in S}
                      \left(1+\frac2{q_v-1}\right).
 \tag{NF7}
```
At a fixed Mahler ceiling, this correction is
$`C_S=\exp(o_B(d))`$. To see the degree dependence
explicitly, use
[LF2 and LF6](relative-lvalue-damping.md#2-small-residue-degrees-including-ramification):
$`X_d=O_B(d\log d)`$, $`\log D_F\le X_d`$ and
$`N_q(F)\le q+\sqrt{qX_d/\log2}`$.
For $`Y=\lfloor\sqrt d\rfloor`$,
```math
 \sum_{q\le Y}\frac{N_q}{q}
       \le Y+2\sqrt{X_dY/\log2}=o_B(d),\qquad
 \sum_{\substack{v\in S\\q_v>Y}}\frac1{q_v}
       \le\frac{X_d}{Y\log Y}=o_B(d).
```
The second inequality uses support in the different.
Finally $`\log(1+2/(q-1))\le3/q`$ for odd $`q`$.
Thus the exact factor is
$`D_S^{-1}\exp(o_B(d))`$; the different itself has
not disappeared. No assertion about the omitted local factors
or the complete correlation follows from NF7.

## 5. The inert finite-field radial Fourier matrix

Let $`k=\mathbb F_q`$, $`q`$ odd,
$`S=\mathbb F_{q^2}`$, with norm $`N`$ and trace
$`\mathop{\mathrm{Tr}}`$. Fix a nontrivial additive
character $`\psi`$. On counting-measure $`\ell^2(S)`$
use
```math
 (\mathcal Ff)(\xi)=q^{-1}\sum_{x\in S}
                  \psi(\mathop{\mathrm{Tr}}(x\bar\xi))f(x).
 \tag{RF1}
```
The norm-one torus orbits are the origin and
$`C_t=\{x:Nx=t\}`$, $`t\in k^\times`$.
The normalized orbit basis is
$`e_0=1_{\{0\}}`$,
$`e_t=(q+1)^{-1/2}1_{C_t}`$. Fourier preserves this
$`q`$-dimensional space.

Put $`\mathop{\mathrm{Kl}}(a)=\sum_{z\ne0}\psi(z+a/z)`$.
The sums are real by $`z\mapsto-z`$ under conjugation.
The matrix $`U`$ of $`\mathcal F`$ is
```math
 U_{00}=\frac1q,\qquad U_{0t}=U_{t0}=\frac{\sqrt{q+1}}q,\qquad
 U_{st}=-\frac{\mathop{\mathrm{Kl}}(st)}q\quad(s,t\ne0).
 \tag{RF2}
```
Indeed $`\sum_x\psi(aNx)=-q`$ for $`a\ne0`$,
from one zero vector and $`q+1`$ vectors in every
nonzero norm fiber. Additive orthogonality for $`Nx=t`$
then gives an inner norm Gaussian. Its $`a=0`$ term
vanishes for $`\xi\ne0`$; completing the square for
$`a\ne0`$ gives
$`-q\psi(-N\xi/a)`$. The resulting sum is
$`-\mathop{\mathrm{Kl}}(tN\xi)`$, proving RF2.

The matrix $`U`$ is real, symmetric and orthogonal:
$`\mathcal F^2f(x)=f(-x)`$, and $`-1`$ belongs
to the torus. Hence
```math
                         \mathsf P_{ij}=|U_{ij}|^2
 \tag{RF3}
```
is symmetric and stochastic. Its stationary probability is
uniform on the $`q`$ orbit labels, not on the
$`q^2`$ original points.

For a nontrivial multiplicative character $`\chi`$ of
$`k^\times`$, extend it by zero at zero and define
```math
 G(\chi)=\sum_{z\ne0}\chi(z)\psi(z),\quad
 J(\chi,\chi)=\sum_{r\in k}\chi(r)\chi(1-r),\quad
 M_\chi=\sum_{u\ne0}\chi(u)\mathop{\mathrm{Kl}}(u)^2.
```
Expansion of the two Kloosterman sums gives
```math
                         M_\chi=G(\chi)^2J(\chi,\chi).
 \tag{RF4}
```
The inner $`u`$-sum vanishes when $`x+y=0`$;
otherwise it is
$`G(\chi)\chi(xy/(x+y))`$.
Set $`z=x+y`$, $`r=x/z`$. The two remaining sums
factor into $`G(\chi)`$ and $`J(\chi,\chi)`$.

For completeness, $`|G(\chi)|^2=q`$ follows by expanding
the square, writing $`x=ty`$, and using the nontrivial
character sum. If $`\chi^2\ne1`$, expanding
$`G(\chi)^2`$ by $`z=x+y`$ gives
$`G(\chi)^2=G(\chi^2)J(\chi,\chi)`$; the
$`z=0`$ terms vanish. If $`\chi`$ is quadratic,
the substitution $`r\mapsto r/(1-r)`$ gives
$`J(\chi,\chi)=-\chi(-1)`$, and conjugation of
$`G(\chi)`$ gives $`G(\chi)^2=\chi(-1)q`$.
Therefore
```math
 |M_\chi|=q^{3/2}\quad(\chi^2\ne1),\qquad
 M_\chi=-q\quad(\chi\ne1,\ \chi^2=1).
 \tag{RF5}
```
These are classical Gauss and Jacobi identities, proved here
in the precise normalization used.

Let $`v_\chi(0)=0`$ and $`v_\chi(t)=\chi(t)`$
for $`t\ne0`$. The nontrivial characters span the
subspace with zero origin coordinate and zero sum on the
other coordinates. Directly from RF2,
```math
                   \mathsf Pv_\chi=\frac{M_\chi}{q^2}
                                           v_{\chi^{-1}}.
 \tag{RF6}
```
Inverse-character pairs have eigenvalues
$`\pm|M_\chi|/q^2`$; the quadratic character has
eigenvalue $`-1/q`$. The remaining two-dimensional
subspace has value $`a`$ at zero and constant value
$`b`$ elsewhere. Its matrix is
```math
 \begin{pmatrix}
 q^{-2}&1-q^{-2}
 \\ (q+1)/q^2&1-(q+1)/q^2
 \end{pmatrix},
```
with eigenvalues $`1,-1/q`$. If $`\mathsf J`$
is the all-one matrix, the exact centered norm is
```math
 \|\mathsf P-\mathsf J/q\|=
 \begin{cases}q^{-1/2},&q>3,\\q^{-1},&q=3.\end{cases}
 \tag{RF7}
```

## 6. Which averaging operation the field gap represents

On this radial space, upper unipotents act by
$`N_ae_t=\psi(at)e_t`$, with $`t=0`$ included.
Thus
$`\mathcal D(X)=q^{-1}\sum_aN_aXN_a^*`$
erases exactly the off-diagonal entries in the orbit basis.
For a diagonal matrix,
```math
             \mathcal D(U\mathop{\mathrm{diag}}(b)U^*)
                  =\mathop{\mathrm{diag}}(\mathsf Pb).
 \tag{RF8}
```
Using the conjugate-first scalar inner product just for the
following expander estimate, RF7 gives
```math
 \left|\langle f,\mathsf Pg\rangle_{\rm unif}
          -\overline{\mathop{\mathrm{mean}}f}\,
                    \mathop{\mathrm{mean}}g\right|
 \le q^{-1/2}
       \|f-\mathop{\mathrm{mean}}f\|_{\rm unif}
       \|g-\mathop{\mathrm{mean}}g\|_{\rm unif}.
 \tag{RF9}
```
Tensor products of these kernels have centered norm at most
$`\max_vq_v^{-1/2}`$, from their orthonormal eigenbases;
the estimate is not the product of centered norms.

This is an odd finite-field inert-plane statement. In the
actual tensor product, modular upper unipotents dephase
the **total** binary-plus-auxiliary norm, rather than the
auxiliary norm independently. A coherent vector norm cannot
be replaced by RF8 without identifying that operation in
the source or controlling the omitted coherences.

## 7. Unit norm circles over every odd finite local ring

Let $`R=O/\pi^n`$, $`n\ge1`$, for an odd residue
cardinality $`q`$, and let $`\psi`$ be a primitive
additive character of $`R`$. Let $`Q`$ be a unimodular
norm plane, split with $`\epsilon=1`$ or unramified
anisotropic with $`\epsilon=-1`$, and let $`B`$ be its
polar form. The unitary counting-measure Fourier map is
```math
              (\mathcal Ff)(\xi)=q^{-n}
                     \sum_{y\in R^2}\psi(B(y,\xi))f(y).
 \tag{NF8}
```
There is no omitted self-dual Haar factor in this finite
Hilbert-space convention. For a unit $`s`$,
```math
                    \sum_{y\in R^2}\psi(sQ(y))
                                      =\epsilon^nq^n.
 \tag{NF9}
```
At level one the split sum is $`q`$ by hyperbolic
coordinates; the inert sum is $`-q`$ by norm fibers.
Summing the final residue digits at higher level forces
the other digits to be divisible by $`\pi`$.
The sum is $`q^2`$ times the level $`n-2`$ sum,
with level-zero sum one. This proves NF9 for every unit
multiple of the form over an arbitrary odd discrete
valuation ring.

For $`a\in R^\times`$ and primitive $`\xi`$, put
$`b=Q(\xi)`$, allowing $`b`$ to be nonunit.
Additive orthogonality gives a sum over $`s\in R`$.
For nonunit $`s`$, translation by $`\pi^{n-1}h`$
leaves its quadratic part fixed and gives a nontrivial
linear residue character, so the inner sum is zero.
For unit $`s`$, complete the square using
$`y\mapsto y+s^{-1}\xi`$ and apply NF9. Hence
```math
 \begin{aligned}
 S_n(a,\xi)&:=\sum_{Q(y)=a}\psi(B(y,\xi))
                   =\epsilon^n\mathop{\mathrm{Kl}}_n(-a,-b),
 \\ \mathop{\mathrm{Kl}}_n(A,B)
       &:=\sum_{s\in R^\times}\psi(As+B/s).
 \end{aligned}
 \tag{NF10}
```
At $`n=1`$, the nonunit term is simply $`s=0`$,
and the same argument applies.

A unit norm circle has
$`N_n=(q-\epsilon)q^{n-1}`$ points by smooth lifting.
For $`u_a=N_n^{-1/2}1_{\{Q=a\}}`$ and unit $`a,b`$,
the first-slot-linear matrix coefficient is
```math
       \langle\mathcal Fu_a,u_b\rangle
           =q^{-n}\epsilon^n\mathop{\mathrm{Kl}}_n(-a,-b).
 \tag{NF11}
```
This is the unit-norm block only; it omits no factor from
its normalized orbit basis.

For unit $`A,B`$ and $`n\ge2`$, elementary stationary
phase gives
```math
                     |\mathop{\mathrm{Kl}}_n(A,B)|
                                      \le2q^{n/2}.
 \tag{NF12}
```
Here are both parity cases. Put $`f(s)=As+B/s`$.
If $`n=2r`$, write $`s=u+\pi^rv`$.
Summing $`v\bmod\pi^r`$ kills the class unless
$`f'(u)=A-B/u^2\equiv0\pmod{\pi^r}`$.
There are at most two such classes by Hensel lifting;
each has contribution of modulus $`q^r`$.

If $`n=2r+1`$, $`r\ge1`$, first write
$`s=u+\pi^{r+1}v`$. The $`v`$-sum forces
$`f'(u)\equiv0\pmod{\pi^r}`$. There are no terms
unless $`B/A`$ is a residue square. Otherwise lift
its two roots to units $`\alpha\in O`$. In one surviving
ball write $`s=\alpha+\pi^rz`$,
$`z\bmod\pi^{r+1}`$. Then
```math
 f(s)\equiv f(\alpha)+\pi^{2r}(B/\alpha^3)z^2
                                    \pmod{\pi^{2r+1}}.
```
The cubic remainder vanishes because $`3r\ge2r+1`$,
including $`r=1`$. Each residue of $`z\bmod\pi`$
occurs $`q^r`$ times. The resulting nondegenerate
residue Gauss sum has modulus $`\sqrt q`$, so each
ball contributes at most $`q^{r+1/2}`$.
The Gauss modulus follows directly by squaring and
using $`(x,y)\mapsto(x-y,x+y)`$.

The stationary condition also proves vanishing for unit
$`A`$, nonunit $`B`$, $`n\ge2`$, and for two units
with $`B/A`$ a residue nonsquare. No such vanishing
is asserted at level one.

At level one use the classical finite-field Weil bound,
as stated for every $`\mathbb F_q`$ in
[Conrad, introduction equation (1)](https://kconrad.math.uconn.edu/articles/kloosterman.pdf).
Rescaling the additive character and summation variable
gives $`|\mathop{\mathrm{Kl}}_1(A,B)|\le2\sqrt q`$
for unit parameters. Thus
```math
              |\langle\mathcal Fu_a,u_b\rangle|
                                \le2q^{-n/2}
       \qquad(n\ge1,\ a,b\in R^\times).
 \tag{NF13}
```

Upper-unipotent averaging over $`R`$ distinguishes only
norm values modulo $`\pi^n`$. It is generally block
dephasing on torus invariants. At inert level two, the
origin and the $`q-1`$ norm-torus orbits of
$`\pi u`$, with $`u`$ a unit of the quadratic
residue field, all have norm zero modulo $`\pi^2`$.
Their whole $`q`$-dimensional matrix block survives.
The unit block in NF11 is therefore not a stochastic
kernel by itself. The torus-fixed module also cannot
generally be identified with the diagonal modular
cyclic module solely from commutation.

## 8. A depth-uniform channel estimate retaining the full commutant

There is an elementary ring-level mixing statement that
keeps those blocks. Write $`r=|R|=q^n`$ and put
```math
 G=SL_2(R),\quad
 U=\left\{\begin{pmatrix}1&x\\0&1\end{pmatrix}\right\},\quad
 V=\left\{\begin{pmatrix}1&0\\z&1\end{pmatrix}\right\},\quad
 B=\{g\in G:g_{21}\in R^\times\}.
 \tag{UG1}
```
All group and subgroup measures are probability measures.
There are $`r^2(1-q^{-2})`$ primitive first columns.
Each has $`r`$ determinant-one second columns. Also
$`c\in R^\times`$ permits arbitrary $`a,d`$
and uniquely determines $`b=(ad-1)/c`$. Hence
```math
 |G|=r^3(1-q^{-2}),\qquad |B|=r^3(1-q^{-1}),\qquad
                        \mu_G(B)=\frac q{q+1}.
 \tag{UG2}
```
Every $`g=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)
\in B`$ has the unique factorization
```math
                 g=n((a-1)/c)\bar n(c)n((d-1)/c).
```
Thus $`\mu=\mu_U*\mu_V*\mu_U`$ has density
$`1-q^{-2}`$ on $`B`$ relative to $`\mu_G`$:
```math
                        \mu\ge(1-q^{-2})1_B\mu_G.
 \tag{UG3}
```
The sets $`B`$ and $`gB^{-1}`$ each have mass
$`q/(q+1)`$. Their intersection has mass at least
$`(q-1)/(q+1)`$, so
```math
 \mu*\mu\ge c_q\mu_G,\qquad
 c_q=(1-q^{-2})^2\frac{q-1}{q+1}
                  =\frac{(q-1)^3(q+1)}{q^4}.
 \tag{UG4}
```
For odd $`q`$, $`c_q\ge32/81`$, independently of
depth and absolute ramification. The group calculation
also holds for even $`q`$; no dyadic Weil-model
identification is inferred.

For any unitary representation of $`G`$, let
$`P_U,P_V,P_G`$ be the orthogonal subgroup averages.
The positive self-adjoint contraction
```math
                            \mathcal M=P_UP_VP_U
 \tag{UG5}
```
represents $`\mu`$. The measure
$`(\mu*\mu-c_q\mu_G)/(1-c_q)`$ is a probability
measure and acts with norm at most one. On the
orthogonal complement of $`G`$-invariants this proves
$`\|\mathcal M^2\|\le1-c_q`$. Consequently
```math
 \|\mathcal M-P_G\|\le\sqrt{1-c_q}\le\frac79,\qquad
 \|\mathcal M^kX-P_GX\|
       \le(1-c_q)^{k/2}\|X-P_GX\|.
 \tag{UG6}
```
The $`7/9`$ bound is for odd $`q`$.
No irreducibility or multiplicity-free hypothesis occurs.

Apply this to conjugation on $`\mathop{\mathrm{End}}(W)`$
with Hilbert--Schmidt norm for a finite-dimensional
unitary $`G`$-module $`W`$. The group average is
the orthogonal expectation onto the **full commutant**
$`\mathop{\mathrm{End}}_G(W)`$. For
$`w=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)`$,
```math
 \mathcal M
 =P_U\mathop{\mathrm{Ad}}(\rho(w))P_U
         \mathop{\mathrm{Ad}}(\rho(w))^{-1}P_U.
 \tag{UG7}
```
In a norm-plane Weil module, $`P_U`$ averages the
characters $`a\mapsto\psi(aQ(x))`$. It erases entries
between different norm characters; for primitive $`\psi`$
these are exactly different norm values. In a diagonal
binary-auxiliary tensor, it averages the total-norm characters.
The limiting commutant retains old-conductor pieces,
square classes, multiplicities and the actual weights
of the seed projector.

## 9. The remaining source comparison

The [actual mean period and inverse energy](auxiliary-packet-disjoint-tubes.md#7-the-mean-functional-and-its-exact-inverse-energy)
still use the projected binary-genus product. Neither
the individual AS3 Poisson identity nor the unweighted
positive specializations in Section 3 prove a lower
bound after its compact and cyclic projections.

RF7 is a genuine finite-field spectral statement;
NF13 controls a specified finite-ring Fourier block;
UG6 contracts toward the correct full commutant.
None identifies independent dephasing operations in
the actual Petersson correlation. Even a valid insertion
would leave the seed weights and exact cyclic kernel
to be estimated. No bound on $`\eta_{\rm av}`$, its
coupled Hecke value, or the Salem gap is asserted.

## Written-proof review

The mixed-kernel draft was completely read by its author,
the coordinating researcher and the three-flow reviewer.
The finite-field draft was completely read by its
coordinating author, the tensor and five-flow reviewers.
The complete finite-ring proof was read by its author,
the coordinating researcher and the three-flow reviewer.
The complete channel proof, including its primitive-character
clarification, was read by its author, the coordinating
researcher and the five-flow reviewer.

The tensor, coordinating and three-flow researchers visually read
Conrad's actual first-page equation (1); this is a
statement-level use of the classical finite-field
Weil bound, not a claimed audit of the entire external
proof. The coordinating researcher also read
Kowalski's elementary exponential-sum notes, dated
September 14, 2021, printed pp. 17--18 and 23--24,
including the proofs of Propositions 2.4 and 2.13:
https://people.math.ethz.ch/~kowalski/exponential-sums-elementary.pdf .
The Gauss and Jacobi identities used here are proved
in Section 5. The author, coordinating researcher and
three-flow reviewer read the complete saved proof and
both navigation diffs, including the final source-title
correction in the ledger. Those final reviews passed.
No numerical experiment or Lean verification is claimed.
