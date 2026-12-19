# Residual realization and torus unfolding of the Salem slow theta channel

**Partial research (2026-11-30).** This note concerns Salem degree
$`2d\ge10`$ only. It identifies the already constructed slow theta
projection with residual Eisenstein data. The torus unfolding is proved
in the absolute-convergence half-plane and then continued meromorphically.
It does not bound the continued period or identify the size of its
inducing section in terms of the saved Haar-probability norm.
The [higher-signature continuation](all-signature-residual-theta.md)
extends the residual realization and cuspidal orthogonality to at
least four compact trace embeddings; its torus-period problem remains separate.
The [low-weight completion](low-weight-residual-theta.md) proves
residual-spectrum membership for the particular theta channel in every
reciprocal signature of degree at least ten, with an abstract spectral
argument in the exceptional binary weight-one case.
The [unramified scattering calculation](unramified-scattering-bound.md)
bounds the good finite-place scalar independently of the degree;
ramified operators and the continued period remain uncontrolled.

## 1. Conventions and the smaller positive-definite space

Let $`V=(E,Q)`$, $`Q(x)=\mathop{\mathrm{Tr}}_{F/\mathbb Q}N_{E/F}(x)`$,
have signature $`(2d-1,1)`$. Put $`k=d-1\ge4`$.
The integral lattice and all classical theta normalizations are those
of the [adjoint theta construction](slow-theta-norm.md#1-the-classical-adjoint-and-its-domain), GN1--GN10.
In particular the relevant adelic source is cuspidal on $`SL_2`$,
and its real component is the holomorphic discrete series of lowest
weight $`k`$, with the contragredient placed according to the Hermitian
pairing. The ordinary theta lift pairs the theta kernel with the
complex conjugate of the source cusp form.

By Meyer and the real Witt index one, there is a rational decomposition
```math
 V=V_0\perp H,\qquad
 \dim V_0=2d-2=2k,
 \qquad V_0(\mathbb R)\text{ positive definite}.
 \tag{RT1}
```
Thus $`O(V_0)`$ is anisotropic over $`\mathbb Q`$, and its adelic
automorphic quotient is compact. No integral splitting of the original
lattice is asserted.

## 2. The lower theta lift is nonzero

Fix an irreducible cuspidal constituent $`\pi`$ of the source.
We prove that its global theta lift to this particular $`O(V_0)`$
is nonzero. This is a representation-level statement: its nonzero
Schwartz function need not be the original finite coset vector.

In genus-two doubling the local Siegel--Weil map has target
```math
 \Phi_v:\mathcal S(V_0(\mathbb Q_v)^2)
 \longrightarrow I_v(s_0,\chi_{V_0}),\qquad
 s_0=k-\tfrac32.
 \tag{RT2}
```
For every finite $`v`$ its image is a nonzero subrepresentation:
evaluation at the identity is the value of the Schwartz function at
zero. In the notation of Gan--Qiu--Takeda, the doubled symplectic group
has parameter $`n=2`$, hence $`d(n)=3`$. Their Proposition 5.1 lists
all reducibility points of this Siegel principal series. For even
orthogonal dimension $`2k>6`$ none occurs. Hence
```math
 \mathop{\mathrm{im}}\Phi_v=I_v(s_0,\chi_{V_0})
 \qquad(v<\infty).
 \tag{RT3}
```
This uses Proposition 5.1 and the Siegel--Weil map in Section 5.4,
not the dimension-restricted global Theorem 11.7.

For any smooth irreducible source, the local doubling functional is
nonzero on the whole induced representation. One may choose a section
supported on the open $`SL_2\times SL_2`$ orbit and a matrix coefficient
so that the integral equals one. This is Yamana's Lemma A.2; at a finite
place it also follows directly by choosing the support in a compact
open neighborhood where the matrix coefficient is nonzero.
By RT3 such a section has a Schwartz preimage.

At infinity take $`\phi_0(x)=e^{-2\pi Q_0(x)}`$ on the positive-definite
space $`V_0(\mathbb R)`$. Use self-dual measure for the bilinear form
$`B=2Q`$. Its squared norm is $`2^{-k}`$. In the Cartan coordinate
$`a_t=\mathop{\mathrm{diag}}(e^t,e^{-t})`$, its Weil matrix coefficient
is $`2^{-k}(\cosh t)^{-k}`$, with the lowest-weight compact phases.
Pairing with the matching unit lowest-weight vector of $`D_k`$
cancels these phases and gives the strictly positive real integral
```math
 2^{-k}4\pi\int_0^\infty
      \sinh(2t)(\cosh t)^{-2k}\,dt
       =\frac{2^{2-k}\pi}{k-1}>0.
 \tag{RT4}
```
The Haar convention is the [real Gaussian convention](finite-weil-operator-bound.md#4-the-real-gaussian-factor-in-salem-signature) in MC10; only nonvanishing is used.

For completeness, the global identity needed here is in the absolute
convergence range on both sides. The doubled theta integral over the
compact quotient of $`O(V_0)`$ is the convergent genus-two Siegel--Weil
Eisenstein series at $`s_0=k-3/2>3/2`$. Unfolding it against two
source cusp forms is exactly the [open-orbit argument](slow-theta-norm.md#3-doubling-and-the-source-measure) of GN5; the other
orbit has a vanishing source constant term. Consequently the resulting
global bilinear form factors into the local doubling integrals.
At the finitely many bad places choose the nonzero data above.
At every remaining place choose a self-dual lattice in $`V_0`$,
its characteristic function, and a unit spherical source vector.
The compact cell contributes one. On the Cartan shell
$`\mathop{\mathrm{diag}}(p^a,p^{-a})`$, $`a\ge1`$, the absolute
Weil coefficient is $`p^{-ka}`$, the shell measure is
$`(1+p^{-1})p^{2a}`$, and the unitary source coefficient has
absolute value at most one. These are the same local normalization
and [Cartan count](finite-weil-operator-bound.md#1-local-setup-and-an-exact-compression) as MC1--MC4 with trivial discriminant module.
The local doubling factor therefore satisfies
```math
 |Z_p-1|\le
 \frac{1+p^{-1}}{p^{k-2}-1}
 \le\frac1{p(p-1)}\le\frac12.
 \tag{RT5}
```
Thus every good factor is nonzero and their product converges
absolutely to a nonzero number. No global $`L`$-value
nonvanishing theorem or Ramanujan estimate is needed.

A Schwartz preimage in the doubled model is a finite sum of tensors
at every bad finite place. Expanding these tensors expresses the
nonzero global doubled integral as a finite sum of inner products of
ordinary theta lifts. At least one such lift is nonzero. Since the
target quotient is anisotropic, the lift is cuspidal. Mœglin's
irreducibility and involutivity theorem therefore gives
```math
 \sigma:=\Theta_{V_0}(\pi)\ne0,\qquad
 \sigma\text{ irreducible cuspidal},\qquad
 \Theta_{SL_2}(\sigma)=\pi.
 \tag{RT6}
```
Moreover $`\sigma_\infty`$ is trivial: the nonzero global lift just
constructed uses the $`O(V_0(\mathbb R))`$-invariant Gaussian.
Its real component therefore has an invariant vector, and the
irreducibility in RT6 makes that component the trivial representation.
This is the precise reason that the compact real Levi contributes
no additional factor to the orbital integral below.

The primary sources actually read for this argument are:

- Gan--Qiu--Takeda, *The regularized Siegel--Weil formula (the second
  term identity) and the Rallis inner product formula*,
  [arXiv:1207.4709v3, 21 January 2014](https://arxiv.org/pdf/1207.4709v3),
  printed pages 24--25, Proposition 5.1 and Section 5.4.
  The absolute-convergence argument above reuses GN's convergent
  Siegel--Weil/open-orbit proof and does not extend Theorem 11.7
  outside its stated range.
- Yamana, *L-functions and theta correspondence for classical groups*,
  Inventiones 196 (2014), 651--732,
  [Appendix A, Lemma A.2](https://link.springer.com/article/10.1007/s00222-013-0476-x).
  Its statement includes nonarchimedean places.
- Mœglin, *Quelques propriétés de base des séries théta*, J. Lie
  Theory 7 (1997), 231--238,
  [printed pages 231 and 237--238](https://www.heldermann-verlag.de/jlt/jlt07/MOEG2PL.PDF).

## 3. The exact residual parameter

Let $`P`$ stabilize the rational null line in RT1. Its Levi is
$`GL_1\times O(V_0)`$. Use normalized induction
$`\mathop{\mathrm{Ind}}_P^{O(V)}(|a|^s\boxtimes\sigma)`$.
Mœglin's Section 1 theorem, printed page 232, identifies the lift
back up one hyperbolic plane with the Eisenstein residue whenever
$`d(Y)\le d(X)`$. Here $`X=V_0`$, $`Y`$ is the symplectic plane,
$`d(X)=2d-2`$, and $`d(Y)=3`$. Her character $`\chi_Y`$ is trivial
for this symplectic $`Y`$. Therefore
```math
 \Theta_V(\pi)=
 \mathop{\mathrm{Res}}_{s=d-2}
 E_P(s,\sigma),\qquad
 s=\frac{d(X)-d(Y)+1}{2}=d-2.
 \tag{RT7}
```
This is equality of the generated automorphic spaces, not a formula
with coefficient one for a prescribed original Schwartz vector.
With $`\rho=d-1`$ for real hyperbolic space, the residue is at
$`s=\rho-1`$ and its spherical eigenvalue is
$`\rho^2-s^2=2d-3`$.

In particular the canonical saved projection
$`\Pi_1F_d=\sqrt{2\pi}\,\mathcal B\mathcal Q_d/(2\omega)`$
belongs to the sum of these residual spaces. The source cusp space at
the fixed finite level is finite-dimensional, so this assertion
follows by decomposing its source into cuspidal constituents.
It does not give a norm-controlled choice of inducing section.
Mœglin's printed-page-237 orthogonality statement also shows that
this projection is orthogonal to every cuspidal automorphic form
on $`O(V)`$: its slow cuspidal component is zero.

## 4. Torus orbit decomposition in the convergence half-plane

Let $`T=\mathop{\mathrm{Res}}_{F/\mathbb Q}R^1_{E/F}\mathbb G_m`$.
A rational nonzero null vector is an element $`x\in E^\times`$ with
$`\mathop{\mathrm{Tr}}_F\beta=0`$, where $`\beta=N_{E/F}x`$.
If $`t\in T(\mathbb Q)`$ stabilizes its rational line, then
$`tx=ax`$ for $`a\in\mathbb Q^\times`$; hence $`t=a`$ and
$`a^2=1`$. Thus the stabilizer is exactly $`\{\pm1\}`$.
Moreover two such rational lines are in the same $`T(\mathbb Q)`$
orbit precisely when their relative norms differ by a rational square.
Consequently
```math
 P(\mathbb Q)\backslash O(V)(\mathbb Q)/T(\mathbb Q)
 \ \longleftrightarrow
 \ \{\beta\in N_{E/F}(E^\times):
                 \mathop{\mathrm{Tr}}_F\beta=0\}/\mathbb Q^{\times2}.
 \tag{RT8}
```

Use the [wide torus class group and compact factors](torus-packet-period.md#1-scope-and-the-classical-seesaw-dependency) of TC. For the
unnormalized product Haar in this paragraph give the full maximal
compact subgroup of $`T(\mathbb R)`$, including the split sign
component, mass one; give the logarithmic $`A`$ coordinate measure
$`dt`$, and $`K_{T,f}`$ mass one. Counting measure on rational
stabilizers then gives
```math
 v_T=\mathop{\mathrm{vol}}(T(\mathbb Q)\backslash T(\mathbb A))
        =\frac{h_TL_*}{\omega}.
 \tag{RT9}
```
In the Salem case the integral element $`-1`$ handles the sole real
sign component as in TC. Conditional probability on each component
is exactly the probability used there; changing the unnormalized
mass of the finite real sign subgroup does not change it.
For any finite torus-class character
$`\chi`$, the normalized packet period of a factorizable Eisenstein
section, initially in $`\Re s>\rho`$, unfolds as
```math
 \mathcal P_\chi E_P(s,\Phi)=
 \frac1{v_T}\sum_{[\beta]}
   \int_{\{\pm1\}\backslash T(\mathbb A)}
          \Phi_s(g_x^{-1}t)\overline{\chi(t)}\,dt.
 \tag{RT10}
```
Here $`g_x e=x`$ for a reference rational null vector, and the
section is invariant under the displayed rational stabilizer.
One may first average the section on the right over $`K_{T,f}`$;
for the particular slow projection this does not change its residue,
which is already $`K_{T,f}`$-invariant. Finite linear combinations
of factorizable sections give the same formula by linearity.
Absolute convergence and compactness of the adelic torus quotient
justify this unfolding. Both sides then have the same meromorphic
continuation. The principal-component period is the sum of RT10 over
the finite class characters, as in [TC4](torus-packet-period.md#3-finite-character-parseval-and-the-scalar-cusp-projection); it is not the trivial-character
packet period alone.

## 5. The real orbital integral and the remaining analytic issue

Fix a rational reference null vector $`e`$. Normalize the spherical
real section by
$`\Phi_{\infty,s}(g)=Q_0(g^{-1}e)^{-(s+\rho)/2}`$ times the
unit trivial real vector of the inducing representation.
In particular its value at the identity is
$`Q_0(e)^{-(s+\rho)/2}`$; no rational vector of Euclidean
length one is being assumed. In physical coordinates
$`Q=XZ+|Y|^2`$ and
$`Q_0=(X^2+Z^2)/2+|Y|^2`$. For the null vector above put
$`S=-\beta_0=\sum_{j=1}^{d-1}\beta_j>0`$.
After translating its logarithmic coordinate, its majorant is
$`Q_0(t^{-1}x)=2S\cosh^2 t`$. Compact torus phases do not change it.
The normalized section therefore has real orbital integral
```math
 \int_{\mathbb R}(2S\cosh^2 t)^{-(s+\rho)/2}\,dt
 =(2S)^{-(s+\rho)/2}\,
   \frac{\sqrt\pi\,\Gamma((s+\rho)/2)}
        {\Gamma((s+\rho+1)/2)}.
 \tag{RT11}
```
This identity holds for $`\Re(s+\rho)>0`$. With product Haar and
counting measure on $`\{\pm1\}`$, each term of RT10 is
$`1/(2v_T)`$ times RT11 times its finite orbital integral, including
the inducing automorphic datum and $`\overline\chi`$.

At the residual point $`s=\rho-1`$, the explicit real factor is
```math
 (2S)^{-d+3/2}
       \frac{\sqrt\pi\,\Gamma(d-3/2)}{\Gamma(d-1)}.
 \tag{RT12}
```
This point is outside the absolute-convergence half-plane of the
Eisenstein series. Thus RT10 does not authorize termwise evaluation
or residues of a positive null-line sum at that point. The finite
inducing datum and the continuation retain essential cancellation.
Even for the spherical real vector, the inducing section representing
the particular $`\mathcal B\mathcal Q_d`$ has not been norm-controlled.
These are the two precise additional obligations before RT7 can give
the [packet restriction bound](torus-packet-period.md#5-a-remaining-packet-estimate-and-its-exact-consequence) TC11.

For integral $`x\ne0`$, the nonzero integer
$`|N_{E/\mathbb Q}x|=S\prod_j\beta_j`$ and AM--GM give
$`S\ge(d-1)^{(d-1)/d}`$. This lower height does not by itself
control the sum of the continued orbital integrals.

## Written-proof review

The coordinating researcher and an independent reviewer read RT1--RT12
and the specified actual primary-source passages; both mathematical
and source reviews passed. The checks include the finite surjectivity,
direct nonzero good-prime product, real factor, residual parameter,
torus stabilizers and measures, and real-section normalization.
The coordinating researcher and the independent reviewer also read
the final saved file, README summary and dependency navigation;
both final reviews passed.

The residual theorem is an application of classical theta-tower and
Eisenstein theory, with the explicit source and normalization checks
given above. No numerical test, Lean check, uniform torus-period
bound, or Mahler gap is claimed.
