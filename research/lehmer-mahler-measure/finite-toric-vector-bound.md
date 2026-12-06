# Finite toric vector costs at the exact source level

**Research status.** In the Salem marked-curve setup, this controls
all finite test-vector comparison factors in the
[coherent packet interface](toric-packet-central-value-gram.md#4-probability-conversion-and-the-actual-vector).
At a fixed Mahler ceiling, their product is bounded by an arbitrarily
small power of the trace-field discriminant, with the explicit
degree dependence in NS7. The split local formulas apply to every
generic unitary representation with trivial central character;
the uniform comparison uses the classical automorphic Satake bound.
The arithmetic depth bound and final packet application are Salem-only.

Use $`E=\mathbb Q(\alpha)`$, $`F=\mathbb Q(\alpha+\alpha^{-1})`$,
$`[F:\mathbb Q]=d`$, and the Salem minimal polynomial $`P`$ of
$`\alpha>1`$. Retain the exact source and finite-fixer hypotheses
of the [packet-axis setup](torus-packet-curve-axes.md#1-the-finite-data-and-the-union-of-marked-curves).
The local newform formulas and Ramanujan bound used below are
classical. The deductions track the actual source depth and compare
its entire fixed space with the specified Gross--Prasad line.
The quotient masses, the actual-level spectral range, the coherent
central-value average, and the geometric curve-source norm remain
separate obligations. No Mahler gap is asserted.

## 1. The exact local measure

Let $`K`$ be a nonarchimedean field, $`\mathfrak o`$ its integers,
$`\varpi`$ a uniformizer and $`q`$ its residue cardinality.
Let $`\pi`$ be an irreducible generic unitary representation of
$`PGL_2(K)`$, and let $`\Omega`$ be an unramified unitary
character of the diagonal torus $`K^\times`$.

Use one multiplicative Haar measure $`d^\times x`$ in both
the invariant Kirillov inner product and the Mellin functional:
```math
 \langle W_1,W_2\rangle
    =\int_{K^\times}W_1(x)\overline{W_2(x)}\,d^\times x,
 \qquad
 \ell(W)=\int_{K^\times}W(x)\Omega(x)^{-1}\,d^\times x,
 \qquad \kappa=\mathop{\mathrm{vol}}(\mathfrak o^\times).
 \tag{ST1}
```
For a finite-dimensional subspace $`V`$ of smooth vectors on which
these integrals converge, define $`J(V)=\sum_e|\ell(e)|^2`$ over
an orthonormal basis. This is monotone under subspace inclusion.

These are the conventions of
[Martin--Whitehouse, *Central L-values and Toric Periods for GL(2)*,
IMRN 2009, 141--191](https://kimballmartin.github.io/papers/mw-imrn.pdf),
Section 2.1, printed pages 145--147. The same measure appears in
the Whittaker inner product and both Mellin integrals defining
their local distribution. Their normalized newvector takes
value $`\kappa^{-1}`$ at its first support point. Lemmas 2.1--2.2
give the matching newvector norm and distribution.

[FMP, arXiv:1310.1765v2](https://arxiv.org/pdf/1310.1765v2),
Section 7, printed pages 43--46, imports these split calculations.
Its identity for $`\kappa\|W_\pi\|^2`$ in Section 7.3 matches
the preceding convention. Section 6's units-volume-one inner
product is a separate nonsplit normalization. We retain the exact
source $`\kappa`$; no global discriminant or quotient mass is
removed here.

If an application instead uses measures with unit masses
$`\kappa_{\rm in}`$ and $`\kappa_{\rm per}`$ in its inner product
and period, every displayed $`\kappa`$ in the distribution
formulas below is replaced by
$`\kappa_{\rm per}^2/\kappa_{\rm in}`$. The common-measure
case is precisely ST1.

## 2. Newvectors and the complete oldspace

Choose an additive character of conductor $`\mathfrak o`$ and
normalize the newvector $`W_0`$ by $`W_0(1)=1`$. Changing the
additive conductor translates its Kirillov function and does not
alter the unitary torus-translate calculations.

Put $`c=c(\pi)`$ and $`a_j=\mathop{\mathrm{diag}}(\varpi^j,1)`$.
The newvector is unit-invariant, vanishes at valuations below zero,
and is nonzero at valuation zero. In the ramified cases its values are
```math
 W_0(x)=
 \begin{cases}
 \chi(x)|x|\,1_{\mathfrak o}(x),
       &c=1,\quad \pi=\chi\,\mathrm{St},\quad \chi^2=1
          \text{ unramified},
 \\ 1_{\mathfrak o^\times}(x),&c\ge2.
 \end{cases}
 \tag{ST2}
```
The second case is exactly $`L(s,\pi)=1`$. FMP Section 6,
printed pages 37 and 39, states this classification and these
values immediately before Lemma 6.1.

For $`l\ge0`$ one has
```math
 \pi^{K_0(\mathfrak p^{c+l})}
   =\mathop{\mathrm{span}}\{
                \pi(a_{-j})W_0:0\le j\le l\},
 \qquad \dim=l+1.
 \tag{ST3}
```
The dimension is
[Casselman, *On Some Results of Atkin and Lehner*,
Math. Ann. 201 (1973), 301--314](https://lesesvre.perso.math.cnrs.fr/newforms-references/casselman.pdf),
Theorem 1, printed page 302, and its corollary on page 306.

For completeness the basis statement follows without an additional
source convention. If $`g\in K_0(\mathfrak p^{c+l})`$ and
$`0\le j\le l`$, then
$`a_jga_{-j}\in K_0(\mathfrak p^c)`$, so each displayed
translate is fixed. Its Kirillov support starts at valuation $`j`$
with a nonzero value there. These successive support endpoints
prove linear independence. The dimension formula completes ST3.

## 3. The spherical covariance and exact innovations

Suppose first $`c=0`$. For a norm-one spherical vector $`v_0`$
put $`v_j=\pi(a_j)v_0`$ and
$`r_j=\langle v_j,v_0\rangle`$. With normalized Satake parameters
$`\alpha,\alpha^{-1}`$, set
```math
 A=\frac{\alpha+\alpha^{-1}}{\sqrt q},\qquad B=-q^{-1},
 \qquad r=\frac{A}{1-B}.
 \tag{ST4}
```
The sequence is real, $`r_0=1,r_1=r`$, and
$`r_j=A r_{j-1}+B r_{j-2}`$ for $`j\ge2`$.
One can obtain this directly from the newvector's generating
$`L`$-series: if $`w_m=W_0(\varpi^m)`$, then
$`w_0=1,w_1=A,w_{m+2}=Aw_{m+1}+Bw_m`$, with $`w_m=0`$
for $`m<0`$. Summing the recurrence gives
$`\sum_{m\ge0}w_mw_{m+1}
   =A(1-B)^{-1}\sum_{m\ge0}w_m^2`$.
The other covariance recurrences follow by shifting the summation.
The unitary infinite-dimensional spherical range makes these
sequences absolutely summable.

Let $`\zeta=\Omega(\varpi)`$, so $`\ell(v_j)=\zeta^j\ell(v_0)`$.
For $`n\ge2`$, an orthogonal basis of
$`V_n=\mathop{\mathrm{span}}(v_0,\ldots,v_{n-1})`$ is
```math
 u_0=v_0,\qquad u_1=v_1-rv_0,\qquad
 u_j=v_j-A v_{j-1}-B v_{j-2}\quad(2\le j\lt n).
```
Its squared norms are respectively $`1,1-r^2,\sigma^2`$, where
```math
 \sigma^2=(1-B^2)(1-r^2).
 \tag{ST5}
```
The recurrence makes each $`u_j`$ orthogonal to all preceding
$`v_i`$; the last adjacent index uses $`r(1-B)=A`$.

The Fourier density of the covariance is
$`f(\zeta)=\sigma^2/|\zeta^2-A\zeta-B|^2`$.
Fubini in ST1 gives
```math
 \int_{K^\times}\langle\pi(a(t))W,W\rangle
                      \Omega(t)^{-1}\,d^\times t=|\ell(W)|^2.
```
For the spherical vector, the left side is
$`\kappa\sum_{j\in\mathbb Z}r_{|j|}\zeta^{-j}
   =\kappa f(\zeta)`$. All the integrals here are absolute.

Consequently
```math
 \begin{aligned}
 J(V_1)&=\kappa f(\zeta),
 \\ J(V_n)&=J(V_1)+\kappa\,\mathcal A+\kappa(n-2),\quad n\ge2,
 \\ \mathcal A&=
 \frac{(1-B^2)|\zeta-r|^2}{|\zeta^2-A\zeta-B|^2},
 \qquad \frac{q-1}{q+1}\le\mathcal A
                         \le\frac{q+1}{q-1}\le3.
 \end{aligned}
 \tag{ST6}
```
Indeed for $`\zeta=e^{i\theta}`$ the denominator is
$`(1-B)^2(\cos\theta-r)^2+(1+B)^2\sin^2\theta`$.
The numerator is $`(1-B^2)((\cos\theta-r)^2+\sin^2\theta)`$,
which proves both inequalities.

Thus the added depth cost satisfies
$`J(V_n)\le J(V_1)+\kappa(n+1)`$. No quantitative Satake
gap was used in this added-cost estimate.

## 4. Ramified representations

If $`c\ge2`$, ST2 makes the translates supported on disjoint
annuli. Their norm-one versions are orthogonal, each with
squared Mellin period $`\kappa`$. Hence
```math
                        J(V_n)=\kappa n,\qquad c\ge2.
 \tag{ST7}
```

If $`c=1`$, put $`r=\chi(\varpi)/q`$. ST2 gives
$`\langle v_j,v_0\rangle=r^{|j|}`$. The vectors
$`v_j-rv_{j-1}`$ for $`j\ge1`$ are orthogonal innovations
of squared norm $`1-r^2`$. The Fourier density is
$`(1-r^2)/|\zeta-r|^2`$, so the same Fubini identity gives
```math
 J(V_1)=\kappa\frac{1-r^2}{|\zeta-r|^2},\qquad
 J(V_n)=J(V_1)+\kappa(n-1),\qquad
                  \kappa/3\le J(V_1)\le3\kappa.
 \tag{ST8}
```
This includes both unramified quadratic twists of Steinberg.
There is again no endpoint or conductor-dependent denominator
in the added cost.

## 5. An arbitrary fixer containing maximal torus units

Let $`K_{\rm act}`$ contain $`T(\mathfrak o)`$ and the image
of $`1+\mathfrak p^N M_2(\mathfrak o)`$, where $`N\ge1`$.
A matrix calculation gives
```math
 T(\mathfrak o)K(\mathfrak p^N)
   =a_NK_0(\mathfrak p^{2N})a_{-N}.
 \tag{ST9}
```
Both sides consist, modulo scalar units, of matrices with diagonal
units and off-diagonal entries in $`\mathfrak p^N`$.
The guard $`N\ge1`$ is essential to this description.

If $`c>2N`$, the fixed space is zero. Otherwise ST3 identifies
the right side's fixed space with consecutive torus exponents
$`N-j`$, $`0\le j\le2N-c`$. Translating the whole interval
does not change its toric trace. Therefore ST6--ST8 bound
$`J(\pi^{K_{\rm act}})`$ with
$`n=2N-c+1`$. This proves a linear depth cost, instead of a
bound by the subgroup index.

For $`N=0`$ we use a different hypothesis:
$`K_{\rm act}\supset PGL_2(\mathfrak o)`$. Its fixed space is
zero unless $`c=0`$, when it is a subspace of the spherical line.

## 6. Uniform comparison with the newvector for automorphic blocks

Only this section invokes a quantitative Satake bound.
[Blomer--Brumley, *On the Ramanujan conjecture over number fields*,
Ann. Math. 174 (2011), 581--605](https://annals.math.princeton.edu/wp-content/uploads/annals-v174-n1-p18-p.pdf),
Definition 1 on page 582 and Theorem 1 on page 583, give
$`|\alpha|,|\alpha^{-1}|\le q^{7/64}`$ at an unramified
place of every cuspidal $`GL_2`$ representation over every
number field.

Put
```math
 r_*=\frac{2^{1/8}+2^{-1/8}}{2^{1/2}+2^{-1/2}}<1,
 \qquad C_*=\frac{3(1+r_*)}{1-r_*}.
 \tag{ST10}
```
Then $`|r|\le r_*`$. In the tempered case this follows from
$`|\alpha+\alpha^{-1}|\le2`$; in the complementary case it
follows from the bound just cited and $`7/64<1/8`$.
The function $`\cosh(x/8)/\cosh(x/2)`$ decreases for $`x>0`$,
since $`a\mapsto a\tanh(ax)`$ increases.

The exact innovation formula divided by $`J(V_1)`$ has initial
two-vector term at most $`2/(1-r_*)`$. Each later term is at most
```math
 \frac{|\zeta^2-A\zeta-B|^2}{\sigma^2}
 \le\frac{(3/2)^2(1+r_*)^2}{(3/4)(1-r_*^2)}
 =C_*.
```
Together with ST7--ST8, this yields for every local automorphic
block in ST9
```math
 \frac{J(\pi^{K_{\rm act}})}{J(V_1)}
       \le C_*(2N+1),\qquad N\ge1.
 \tag{ST11}
```
The case $`N=0`$ has ratio at most one. The common Haar factor
cancels from this ratio. For unramified $`\Omega`$, the split
FMP Gross--Prasad line is precisely the local newvector line
after the chosen torus identification: the unipotent in its
Section 7.1 has integral entry and lies in $`K_0(\mathfrak p^c)`$.

## 7. A depth ideal for the exact marked Salem source

Return to $`F,E,a=2-(\alpha+\alpha^{-1})`$ and the
[exact auxiliary trace lattice](positive-auxiliary-theta-contraction.md#1-the-auxiliary-trace-lattice-in-arbitrary-signature)
$`\mathcal O_E\oplus\mathcal O_F`$. At a finite
place $`v`$ split in $`E`$, use the integral identification
$`\mathcal O_{E,v}=\mathcal O_v\oplus\mathcal O_v`$ and write
```math
 q_a(x,y,u)=xy+a u^2,\qquad
 B_v((x,y,u),(x',y',u'))=xy'+x'y+2a uu'.
 \tag{ST12}
```
The rational trace form is $`\mathop{\mathrm{Tr}}_{F_v/\mathbb Q_p}B_v`$.
If $`\mathfrak d_v`$ is the different, its dual lattice is
```math
 \mathcal L_v^\vee=
 \mathfrak d_v^{-1}\oplus\mathfrak d_v^{-1}
                   \oplus(2a\mathfrak d_v)^{-1}.
```
The form is integral, so $`\mathcal L_v\subset\mathcal L_v^\vee`$.

Identify $`H(F_v)`$ with $`PGL_2(F_v)`$ by conjugation on
```math
 X(x,y,u)=
 \begin{pmatrix}u&x\\y/a&-u\end{pmatrix},
 \qquad q_a(x,y,u)=-a\det X.
```
The diagonal matrix $`\mathop{\mathrm{diag}}(t,1)`$ acts as
$`(x,y,u)\mapsto(tx,t^{-1}y,u)`$, so this is the actual
split torus, with its full maximal compact units.

Set
```math
 N_v=v(2a\mathfrak d_v)\ge0.
 \tag{ST13}
```
Every entry of $`X(\mathcal L_v^\vee)`$ lies in
$`\mathfrak p_v^{-N_v}`$. If $`N_v\ge1`$ and
$`g\in1+\mathfrak p_v^{N_v}M_2(\mathcal O_v)`$, then
$`g^{-1}`$ has the same property and
$`gXg^{-1}-X\in M_2(\mathcal O_v)`$.
The difference has trace zero, and pulling it back gives
integral $`x,u`$ and integral $`y=aX_{21}`$, because $`a`$
is integral. Hence
$`(g-1)\mathcal L_v^\vee\subset\mathcal L_v`$ in the
ternary representation. The same holds for the inverse.
This proves lattice preservation and trivial action on
$`\mathcal L_v^\vee/\mathcal L_v`$.

Such a transformation fixes every finite discriminant vector
and therefore the exact AC source. It belongs to the actual
$`K_H`$, without averaging the source. AP1 already gives the
full torus-unit subgroup. If $`N_v=0`$, then $`2,a,\mathfrak d_v`$
are units; the matrix lattice is the trace-zero integral
matrix lattice, preserved by all $`PGL_2(\mathcal O_v)`$,
and its trace discriminant group is trivial.

Thus the split-depth ideal is an actual divisor of
$`(2a)\mathfrak d_F`$, and
```math
 \mathop{\mathrm N}\mathfrak n_{\rm sp}
    :=\prod_{v\ {\rm split}}q_v^{N_v}
    \le2^dD_F|N_{F/\mathbb Q}(a)|
    =2^dD_F|P(1)|
    \le2^{3d}D_F M(P).
 \tag{ST14}
```
The last inequality follows by multiplying
$`|1-\alpha_i|\le2\max(1,|\alpha_i|)`$ over the $`2d`$
roots. This is an actual split-source depth bound. It does
not assert the same matrix model at nonsplit places.

## 8. The product cost is an arbitrarily small discriminant power

Fix a Mahler ceiling $`M(P)\le M_0`$ and $`\varepsilon>0`$.
The saved [LF6 prime-count estimate](relative-lvalue-damping.md#2-small-residue-degrees-including-ramification)
implies that, for every
fixed $`Q`$, the number of prime ideals of $`F`$ of norm
at most $`Q`$ is
$`O_{M_0,Q}(1+\sqrt{d\log(d+1)})`$.

For arbitrary nonnegative depths with finite support, let
$`\mathfrak n=\prod_v\mathfrak p_v^{N_v}`$.
Since $`2N+1\le3^N`$ for integers $`N\ge1`$, all
$`q\ge(3C_*)^{1/\varepsilon}`$ satisfy
$`C_*(2N+1)\le q^{\varepsilon N}`$.
For the remaining finitely many norms,
$`\sup_{N\ge1}C_*(2N+1)2^{-\varepsilon N}<\infty`$.
Therefore, uniformly over the depth ideal,
```math
 \prod_{N_v>0}C_*(2N_v+1)
 \le(\mathop{\mathrm N}\mathfrak n)^\varepsilon
       \exp\!\left(
          C_{M_0,\varepsilon}
             (1+\sqrt{d\log(d+1)})\right).
 \tag{ST15}
```
Combining ST11 and ST14 gives, for the product of the actual
split-place comparisons,
```math
 \prod_{v\ {\rm split}}
  \frac{J(\pi_v^{K_{H,v}})}{J(V_{1,v})}
 \le D_F^\varepsilon(8^\varepsilon)^d M_0^\varepsilon
       \exp\!\left(
          C_{M_0,\varepsilon}
             (1+\sqrt{d\log(d+1)})\right).
 \tag{ST16}
```
Here one may take the local intersections of the actual fixer;
each contains the subgroup just proved. If the full finite
fixer imposes additional coupled conditions, it only decreases
the corresponding fixed subspace. No factorization of the
global packet Gram matrix is asserted.

This controls the split-place vector comparison. The following
sections include the nonsplit comparisons in the same global
normalization; the final estimate is NS7.

## 9. The nonsplit packet character and source normalization

Let $`v`$ be a nonsplit finite place of the Salem quadratic
extension $`E/F`$. The norm-one torus $`T(F_v)`$ is compact
and equals its maximal compact subgroup in AP1. Consequently
every character of the wide packet is trivial on this local
torus. Under $`E_v^\times/F_v^\times\simeq T(F_v)`$, its
$`\Omega_v`$ is trivial on the entire quotient.

For a contributing local quaternionic representation $`\pi'_v`$,
let $`e_v`$ be its unit torus-invariant vector. Use the nonsplit
local distribution in FMP Section 7 and TW9:
```math
 J_v(K)=\langle P_K e_v,e_v\rangle
                  =\|P_K e_v\|^2\le1.
 \tag{NS1}
```
This identity uses the same unit-vector normalization for
the actual fixer and the comparison test vector. It has no
dependence on the volume of $`K`$.

The primary local calculations are
[Martin--Whitehouse, *Central L-values and Toric Periods for GL(2)*,
IMRN 2009, 141--191](https://kimballmartin.github.io/papers/mw-imrn.pdf),
Sections 2.2.1--2.2.3 and Lemma 2.4, printed pages 150--153
(the ramified calculation continues in Section 2.2.5, page 157).
They are imported
in [FMP arXiv:1310.1765v2](https://arxiv.org/pdf/1310.1765v2),
Section 7.3, printed page 46.

If $`\pi_v`$ is ramified, MW Section 2.2.1 chooses an order
containing $`\mathcal O_{E_v}`$ whose unit fixer contains
$`e_v`$. Its Gross--Prasad contribution is exactly one.
The possible two-dimensional fixed-space exception in FMP
Section 7.1 does not change that value: the selected toric
line is still $`\mathbb C e_v`$.

If both $`\pi_v`$ and $`E_v/F_v`$ are unramified, the
spherical line is torus-invariant. MW Section 2.2.3 likewise
gives the comparison contribution one. Thus
```math
 \frac{J_v(K_{\rm act})}{J_v(\mathrm{GP})}\le1
 \quad\text{unless }\pi_v\text{ is unramified and }
                         E_v/F_v\text{ is ramified}.
 \tag{NS2}
```
If the local toric functional is zero, the global contribution
is zero and no ratio is formed.

## 10. The one remaining local comparison

Suppose $`\pi_v`$ is unramified and $`E_v/F_v`$ is ramified.
Let $`q=q_v`$ and $`\alpha,\alpha^{-1}`$ be normalized
Satake parameters, and put
```math
 A=\frac{\alpha+\alpha^{-1}}{\sqrt q},
 \qquad r=\frac{A}{1+q^{-1}}.
```
MW Lemma 2.4, printed page 153, gives, since $`\Omega_v=1`$,
```math
 J_v(\mathrm{GP})
   =\frac12
      \frac{L(1/2,\pi_{E_v})L(2,1_{F_v})}
           {L(1,\pi_v,\mathrm{Ad})L(1,\eta_v)}
   =\frac{1+r}{2}.
 \tag{NS3}
```
Here $`L(1,\eta_v)=1`$. To check the last equality explicitly,
```math
 \begin{aligned}
 L(1/2,\pi_{E_v})^{-1}&=1-A+q^{-1},
 \\ L(1,\pi_v,\mathrm{Ad})^{-1}
  &=(1-q^{-1})(1-\alpha^2/q)(1-\alpha^{-2}/q),
 \\ (1-\alpha^2/q)(1-\alpha^{-2}/q)
  &=(1+q^{-1}-A)(1+q^{-1}+A).
 \end{aligned}
```
The denominator $`L(2,1_{F_v})^{-1}=1-q^{-2}`$ cancels the
remaining factor as asserted. The primary calculation includes
ramified dyadic extensions; no odd-residue-characteristic
hypothesis is introduced here.

For the globally cuspidal blocks in TW, Blomer--Brumley and
ST10 give $`|r|\le r_*<1`$. Therefore
```math
 \frac{J_v(K_{\rm act})}{J_v(\mathrm{GP})}
    \le C_{\rm ns}:=\frac{2}{1-r_*}.
 \tag{NS4}
```
The constant is independent of field degree, residue cardinality,
the representation, and the actual source level. No such
constant is asserted for arbitrary unitary local representations
without the automorphic Satake bound.

## 11. Combining all finite places

For every split place put $`N_v=v(2a\mathfrak d_F)`$
as in ST13. Its actual fixing subgroup has the ST11 comparison
$`C_*(2N_v+1)`$ if $`N_v>0`$, and comparison at most one if
$`N_v=0`$. Let
```math
 \mathfrak n_{\rm tot}
   =\left(\prod_{v\ {\rm split}}\mathfrak p_v^{N_v}\right)
      \left(\prod_{v\ {\rm ramified\ in}\ E/F}\mathfrak p_v\right).
 \tag{NS5}
```
The two supports are disjoint. Since $`C_{\rm ns}\le C_*`$,
ST15 applies to the product of all comparison factors.

For the original $`a=2-(\alpha+\alpha^{-1})`$, ST14 bounds
the first ideal's norm by $`2^{3d}D_FM(P)`$. The second
ideal divides the relative discriminant and satisfies
```math
 \mathop{\mathrm N}\mathop{\mathrm{rad}}\mathfrak d_{E/F}
 \le\mathop{\mathrm N}\mathfrak d_{E/F}
 \le |P(1)P(-1)|
 \le4^{d-1}(\alpha-\alpha^{-1})^2
 \le4^d M(P)^2.
```
The relative discriminant inequality is the saved
[LF11 order-discriminant bound](relative-lvalue-damping.md#5-relative-conductor-and-exponential-damping); the Salem product uses the unique
real exceptional pair and the $`d-1`$ unit-circle pairs.
Thus
```math
             \mathop{\mathrm N}\mathfrak n_{\rm tot}
                    \le2^{5d}D_FM(P)^3.
 \tag{NS6}
```

Let $`\mathbf t_{\pi,\chi}^{\,f}`$ be the finite part of
[TW8's comparison ratio](toric-packet-central-value-gram.md#4-probability-conversion-and-the-actual-vector), with both global test vectors normalized in
the same probability Hilbert space. Local multiplicity one
factors the toric functional on pure tensors. Ratios of
squared functional norms cancel its global scalar and the
normalizations of the Hilbert tensor realization.

The actual finite fixer need not be a product. Its fixed
space is contained in the tensor product of the spaces fixed
by its local intersections. Positivity of the toric rank-one
form gives the same product upper bound. At all but finitely
many places the local comparisons are one.

Consequently, at every fixed Mahler ceiling $`M(P)\le M_0`$,
for each $`\varepsilon>0`$,
```math
 \boxed{\displaystyle
 \mathbf t_{\pi,\chi}^{\,f}
 \le D_F^\varepsilon\,32^{\varepsilon d}M_0^{3\varepsilon}
       \exp\!\left[
          C_{M_0,\varepsilon}
              (1+\sqrt{d\log(d+1)})\right].}
 \tag{NS7}
```
This is uniform in the contributing cuspidal block and packet
character. At each real place the actual scalar observable
uses the same one-dimensional full-maximal-compact line as
the FMP comparison: compact factors have weight-two transfer,
and the primary even parity is fixed by TW Section 3.
Thus there is no further archimedean vector-comparison factor
for that observable.

The quotient factor $`\tau_G/\tau_T^2`$ in TW7 remains
outside NS7. The local finite Euler factors in TW6 also remain.
The spectrum still ranges over representations allowed by
the actual finite source level; NS7 does not bound the
resulting spectral sum or its central values. In particular,
it does not bound the [coherent matrix or weighted average](toric-packet-central-value-gram.md#6-the-coherent-gram-condition)
in TW11--TW12, or the [curve-source coefficient norm](toric-packet-central-value-gram.md#7-what-quantitative-input-would-suffice)
in TW14.

## Written-proof review

The author read the specified Casselman scans, Martin--Whitehouse
local formulas and common-Haar convention, File--Martin--Pitale
local normalization and test-vector passages, and Blomer--Brumley's
Definition 1 and Theorem 1. The saved source descent and arithmetic
prime-count dependencies were also read.

The coordinating and five-flow researchers independently read
both complete actual drafts, ST1--ST16 and NS1--NS7, and passed
the mathematics and the cited source matches. Their checks included
the ramified local cases, the dyadic trace-dual argument, the
Gross--Prasad comparison, and the uniform depth-product bound.
The coordinating and five-flow researchers then read the complete
saved proof and both navigation changes. Both passed the final
mathematical and navigation review on those files.
No numerical tests or Lean verification are claimed.
