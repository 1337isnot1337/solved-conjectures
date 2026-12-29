# Low-weight first occurrence and the noncuspidal theta channel

**Partial research (2026-11-30).**
Use the [theta-kernel conventions](all-signature-theta-channel.md#1-setup-and-the-geometric-kernel-identity),
the [full low-weight eigenprojection](low-weight-theta-norm.md#4-the-full-low-weight-eigenprojection),
and the [normalized residual-tower convention](all-signature-residual-theta.md#3-applying-the-actual-q-step-residue-theorem).
Let the reciprocal norm-trace space have signature $`(p,q)`$, dimension
$`2d\ge10`$, and weight $`k=(p-q)/2=d-q\in\{1,2,3\}`$.
The eigenchannel is the particular shell projection
$`\Pi_\theta F_d`$ at eigenvalue $`q(p-2)`$.
This note proves residual-spectrum membership in all three weights,
and a specified residue realization in weights two and three.
The exceptional positive-definite binary first occurrence at weight
one is handled by the automorphic spectral decomposition, without
assigning it an explicit inducing parabolic or residue parameter.

## 1. A convergent member of dimension eight

Set
```math
 a_0=4-k,\qquad d_0=k+a_0=4.
 \tag{LR1}
```
Meyer splitting removes $`q-a_0=d-4\ge1`$ rational hyperbolic
planes from $`V`$, leaving a space $`W`$ of signature
$`(2k+a_0,a_0)`$ and dimension eight:
```math
 V=W\perp H^{\,q-a_0},\qquad
 \mathop{\mathrm{Witt}}_{\mathbb Q}(W)\le a_0,\qquad
 \dim W-\mathop{\mathrm{Witt}}_{\mathbb Q}(W)\ge8-a_0>3.
 \tag{LR2}
```
At every intermediate splitting step the space is indefinite of
dimension at least ten. No assertion about an integral splitting is
made. The last inequality is precisely the genus-two convergence
condition. Here $`a_0=1,2,3`$ when $`k=3,2,1`$, respectively.

For $`k=2,3`$, further Meyer splitting reaches a positive-definite
space of dimension $`2k`$, because the last indefinite dimension is
$`2k+2\ge6`$. Thus the tower members have signatures
$`(2k+b,b)`$ for every $`b\ge0`$. For $`k=1`$ the rational tower may instead
stop at an anisotropic space of signature $`(3,1)`$ and dimension four.
Consequently its bottom real negative index is zero or one; we do
not silently assume a positive-definite binary rational core.

The Meyer source is Peters--Sterk, *Symmetric and Quadratic Forms*,
version June 2024,
[Corollary 3.3.4, printed page 77](https://cpeters1.win.tue.nl/Books/QuadraticForms/QuadForms.pdf).
The convergence statement is Bruinier--Funke,
[arXiv:math/0606178v1, (2.3) and Theorem 2.1, printed pages 8--9](https://arxiv.org/pdf/math/0606178v1).

## 2. The lift to this mixed-signature member is nonzero

Let $`\pi`$ be an irreducible cuspidal $`SL_2(\mathbb A)`$ constituent
of the weight-$`k`$ source, with the Hermitian contragredient convention
of RT. The finite-place Siegel--Weil map for $`W`$ in genus-two doubling
has target $`I_v(5/2,\chi_W)`$ and is onto: dimension eight is outside
all the reducibility dimensions in the actual GQT Proposition 5.1.
The same Yamana finite-place open-cell argument as RT therefore
provides nonzero local data at every bad finite place.

At a good finite prime, take a self-dual lattice in $`W`$ and a unit
spherical vector of $`\pi_v`$. Its Weil coefficient on
$`\mathop{\mathrm{diag}}(\ell^j,\ell^{-j})`$ has absolute value
$`\ell^{-4j}`$; the source coefficient has absolute value at most one.
With maximal compact volume one and the [saved Cartan-shell measure](finite-weil-operator-bound.md#1-local-setup-and-an-exact-compression),
```math
 |Z_\ell-1|
 \le\frac{1+\ell^{-1}}{\ell^2-1}
 =\frac1{\ell(\ell-1)}\le\frac12.
 \tag{LR3}
```
Thus the good factors have a nonzero absolutely convergent product.

At infinity choose the Gaussian $`\phi_0(x)=e^{-2\pi Q_0(x)}`$,
where $`Q_0`$ is the positive majorant of the mixed-signature form
$`Q`$. With self-dual measure for $`B=2Q`$, its squared norm is
$`2^{-d_0}`$, and its Weil matrix coefficient has radial part
$`2^{-d_0}(\cosh t)^{-d_0}`$. Its compact weight is
$`(p_W-q_W)/2=k`$. The matching unit lowest-weight vector of
$`D_k`$ has radial coefficient $`(\cosh t)^{-k}`$; $`D_1`$ denotes
the holomorphic limit of discrete series. The compact phases cancel.
In the same [real Haar convention as RT4](residual-slow-theta.md#2-the-lower-theta-lift-is-nonzero),
```math
 \begin{aligned}
 Z_\infty
 &=2^{-d_0}4\pi\int_0^\infty
       \sinh(2t)(\cosh t)^{-d_0-k}\,dt
 \\ &=\frac{2^{3-d_0}\pi}{d_0+k-2}
   =\frac{\pi}{2(k+2)}>0 .
 \end{aligned}
 \tag{LR4}
```
Only nonvanishing is used.

Unlike the compact case in RT, $`O(W)`$ may be isotropic.
Nevertheless LR2 is enough for absolutely convergent genus-two
Siegel--Weil. The parameter $`5/2`$ is also in the absolute
convergence region of the genus-two Eisenstein series. Its unfolding
against the two source cusp forms is exactly the convergent
[open-orbit argument used in GN](slow-theta-norm.md#3-doubling-and-the-source-measure); the other orbit vanishes by
cuspidality. No cuspidality of the target lift is required in this
identity. The Schwartz envelope and cusp-form decay justify the
same interchange for the present mixed signature.

It follows that the doubled bilinear form is a product of nonzero
local integrals. At the finitely many bad places, expand each
doubled Schwartz preimage as a finite sum of simple tensors.
The nonzero global bilinear form is then a finite sum of inner
products of ordinary theta lifts. In particular
```math
 \Theta_W(\pi)\ne0 .
 \tag{LR5}
```
This asserts existence of suitable Schwartz data; it does not
assert nonvanishing for the prescribed original finite coset vector.

The local-map and open-cell sources are exactly the ones used
in the [reviewed lower-lift proof](residual-slow-theta.md#2-the-lower-theta-lift-is-nonzero): Gan--Qiu--Takeda
[arXiv:1207.4709v3, Proposition 5.1 and Section 5.4](https://arxiv.org/pdf/1207.4709v3),
and Yamana
[Appendix A, Lemma A.2](https://link.springer.com/article/10.1007/s00222-013-0476-x).
For the indefinite global step we use the convergent identity
itself, as in Bruinier--Funke Theorem 2.1 and Propositions 4.7--4.8,
rather than a global theorem outside its dimensional hypotheses.

## 3. First occurrence and the residue in weights two and three

Fix the rational Witt tower containing $`V`$ and $`W`$.
Let $`b=b(\pi)`$ be the smallest real negative index in this tower
for which the lift of $`\pi`$ is nonzero. By LR5,
```math
 b\le a_0,\qquad q>b,\qquad
 X=W_b\text{ has signature }(2k+b,b).
 \tag{LR6}
```
All lower lifts in this tower vanish. The tower constant-term
identity therefore makes $`\sigma=\Theta_X(\pi)`$ cuspidal.
Mœglin's irreducibility and involutivity theorem gives
```math
 \sigma\ne0\text{ irreducible cuspidal},\qquad
 \Theta_{SL_2}(\sigma)=\pi .
 \tag{LR7}
```
For the first-occurrence assertion see Rallis,
*On the Howe duality conjecture*,
[Theorem 1.1.1 and its corollary, printed pages 345 and 351](https://www.numdam.org/item/CM_1984__51_3_333_0.pdf).
The orthogonal-target part of the corollary says that all proper
constant terms vanish precisely when the corresponding lower
theta lifts vanish. Mœglin's actual
[printed pages 231 and 237--238](https://www.heldermann-verlag.de/jlt/jlt07/MOEG2PL.PDF)
then apply to this cuspidal first occurrence.

Put $`a=q-b>0`$ and let $`P_a`$ stabilize the corresponding
rational isotropic $`a`$-plane in $`V=X\perp H^a`$.
Its Levi is $`GL_a\times O(X)`$.
If $`k=2`$ or $`3`$, then
$`d(X)=2(k+b)\ge4>d(Y)=3`$, where $`Y`$ is the symplectic plane.
Mœglin's Section 1 theorem (ii), printed page 232, applies to
every $`a>0`$ and gives
```math
 \begin{aligned}
 \Theta_V(\pi)
  &=\mathop{\mathrm{Res}}_{s=s_{\pi}}
       E_{P_a}(s,\sigma),
 \\ s_{\pi}
  &=k+b-1+\frac{a-1}{2}
    =k+b-1+\frac{q-b-1}{2}.
 \end{aligned}
 \tag{LR8}
```
The induction is normalized:
$`\mathop{\mathrm{Ind}}_{P_a}^{O(V)}(|\det|^s\boxtimes\sigma)`$,
with $`\delta_{P_a}^{1/2}`$ in the transformation law.
For $`a>1`$ the $`GL_a`$ datum is one-dimensional rather than cuspidal;
the source's printed pages 234--236 explicitly handle this case.
The equality in LR8 is of generated automorphic spaces, not a
coefficient-one residue formula for a fixed original vector.
The first-occurrence index may depend on $`\pi`$.

For $`k=1`$, LR8 is also valid whenever $`b\ge1`$, since then
$`\dim X\ge4`$. When $`k=1,b=0`$, the first occurrence is positive
definite binary and $`d(X)=2<3`$. We do not extend theorem (ii)
to that case or infer a residue at a boundary parameter.

## 4. Cuspidal orthogonality also covers weight one

Mœglin's Section 2 theorem (ii), printed page 237, has no
hypothesis $`d(X)\ge d(Y)`$: for the mutually cuspidal pair
$`(\sigma,\pi)`$ in LR7 it says that every positive tower lift
$`\Theta_{X\perp H^a}(\pi)`$ is orthogonal to all cusp forms
on the higher orthogonal group. Here $`a=q-b>0`$ in every
case, including the binary first occurrence at $`k=1`$.
Thus, after decomposing the finite-level cusp source in the
saved exact projection formula,
```math
 \boxed{\ \Pi_{\mathrm{cusp}}\Pi_\theta F_d=0
       \quad (2d\ge10,\ k=1,2,3).\ }
 \tag{LR9}
```
The projection is already in Haar $`L^2`$ by the [low-weight norm bound](low-weight-theta-norm.md#4-the-full-low-weight-eigenprojection).
For $`k=2,3`$, LR8 gives its residual realization.
For $`k=1`$ this establishes LR9 without assigning every
constituent an explicit inducing residue. Together with AR and
the zero projection at $`k=0`$, the cuspidal part of the particular
theta-channel shell projection vanishes in every reciprocal
signature of degree at least ten. No assertion about all
vectors in the geometric eigenspace follows.

The existing theta norm estimates, Cartan-period problem and
higher-rank mixing limitations are unchanged. This extension
does not control the inducing data or a continued torus period.

## 5. Abstract residual membership in the weight-one boundary case

Here is the needed spectral implication, independent of any claim
about the binary first-occurrence residue. For a finite-volume
arithmetic locally symmetric quotient of a semisimple group, the
continuous automorphic spectrum is built from proper parabolics,
discrete automorphic data $`\sigma`$ on their Levi groups, and
Lebesgue measure in the imaginary split-center parameter.
Langlands gives this decomposition in
*The Trace Formula and its Applications: An Introduction to the
Work of James Arthur*,
[Section 3, printed pages 13--14, (15)--(16)](https://publications.ias.edu/sites/default/files/intro-to-work-of-arthur-trace-formula_rpl.pdf).
In particular he states that the discrete Levi data are countable
and that a proper parabolic contributes positive spectral dimension.
The discrete summand splits into its cuspidal part and its residual
orthogonal complement.

For clarity, no assertion that the eigenvalue lies below the
continuous threshold is needed. Restrict to right-maximal-compact
invariant functions, as for the physical shell. In a normalized
induced representation from a fixed spherical Levi datum, split
the infinitesimal character into its Levi part and the orthogonal
split-center part $`i\nu`$. The quadratic Casimir formula gives
```math
 \Delta_G=c_\sigma+\|\nu\|^2,\qquad
 \nu\in\mathfrak a_M^*,\qquad\dim\mathfrak a_M>0.
 \tag{LR10}
```
The norm is positive definite; changing the invariant metric only
changes this positive quadratic form and the constant $`c_\sigma`$.
The absence of a cross term follows from the orthogonality of the
derived Levi Cartan and its split center. Normalized induction
accounts for the constant rho terms. At a fixed eigenvalue
$`\lambda`$, the locus $`c_\sigma+\|\nu\|^2=\lambda`$ has Lebesgue
measure zero, also when it is empty or a single point. Thus a
direct-integral $`L^2`$ eigenvector on that continuous summand is zero.
The countable sum over Levi data has the same property. Finite Weyl
identifications or a finite extension from the connected special
orthogonal group do not create atoms in these measures.

Consequently any $`L^2`$ Laplace eigenvector orthogonal to the
cuspidal subspace belongs to the residual discrete spectrum.
Apply this to LR9 and to the already established $`L^2`$ domain and
eigenvalue of $`\Pi_\theta F_d`$. Together with the [higher-weight residual result](all-signature-residual-theta.md) and the zero
positive-index projection at weight zero, this proves
```math
 \boxed{\ \Pi_\theta F_d\in L^2_{\mathrm{res}}
       \quad (2d\ge10,\ k\ge0).\ }
 \tag{LR11}
```
At $`k=0`$ the vector is zero. At $`k=1,b=0`$, LR11 is an abstract
membership statement, not an extension of Mœglin's printed-page-232
formula beyond its hypothesis.

## 6. Review

The author, coordinating researcher and an independent reviewer
read LR1--LR11. The source checks included the actual
Bruinier--Funke convergence theorem, Rallis's printed-page-351
first-occurrence corollary, Mœglin's printed-page-232 residue
theorem and printed-page-237 orthogonality theorem, and
Langlands's printed-page-13--14 spectral decomposition.
The finite local-map and open-cell checks are reused from RT.
The coordinating researcher and independent reviewer also passed
the final saved LR proof, AR and RT scope updates, campaign README
and local navigation. No numerical tests were used; this is a
written-proof result.
