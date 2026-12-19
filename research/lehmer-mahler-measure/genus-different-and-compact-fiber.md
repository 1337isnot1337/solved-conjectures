# The genus different scalar and its actual compact determinant fiber

**Partial research, 1 December 2026.** The literal quaternion genus section is a right-translated induced section with scalar $`D_F^{-1}`$. Its product norm consequently retains $`D_F^{-2}`$. Hecke's ordinary ideal-class theorem reduces the actual determinant fiber to at most $`2^d\exp(o(d))`$ unit/sign translates. The compact action remains explicit; neither equality of their norms nor a lower product bound is asserted.

This concerns the direct binary character in the [compatible theta–Rankin realization](compatible-theta-rankin-realization.md), retaining the same finite vector and auxiliary indicator. It uses the [same-indicator character transport](relative-rankin-transport-and-division.md), [global probability normalization](global-rankin-probability-normalization.md) and [determinant-fiber Fourier identity](determinant-slice-rankin-fourier.md). Arbitrary binary superpositions are outside the compact-fiber argument below.

Use the actual GS binary form Xi=Xi_(psi_c), the actual rank-four
auxiliary indicator phi_(B,v)=1_(2O_(B,v)), and its holomorphic
weight-two real section. Let D=D_F. This argument uses only the
rank-four square signed determinant; the displayed local identity
allows split or division quaternion places and every residue
characteristic.

## 1. The literal local point-one section

At a finite v write psi_v(x)=psi_(0,v)(d_v x), where psi_(0,v)
has conductor O_v and v(d_v)=v(Different_F). Set
b_v=diag(d_v^(-1),1). RT1–2, with the SAME actual indicator,
gives

```math
 f_{\psi,v}(1,g)=f_{0,v}(1,b_v^{-1}gb_v).
```

The quaternion section has trivial central character and left
diagonal transformation

```math
 f_{0,v}(1,\mathop{\mathrm{diag}}(a,d)g)
               =|a/d|_v f_{0,v}(1,g).
```

This also follows directly from

```math
 f_{0,v}(1,g)=\bigl[\omega_{\psi_0}(g_1)\phi_{B,v}\bigr](0)\,|\det g|^{-1}.
```

The rank-four diagonal Weil action contributes $`|a|^2`$ and the
determinant factor contributes $`|ad|^{-1}`$.
Since b_v^(-1)=diag(d_v,1), the exact identity is

```math
 f_{\psi,v}(1,g)=|d_v|_v f_{0,v}(1,gb_v).                  \tag{DG1}
```

No change of Whittaker normalization or test function occurs.

## 2. Global Eisenstein summation and continuation

Let b have these finite components and b_infty=1. Let f_0 be the
pure induced section with the original real weight-two factors
and finite factors f_(0,v)(1,-). These are standard unramified
sections at almost all places. Thus f_0 is a legitimate global
induced section even though the local characters psi_(0,v) are
not asserted to globalize.

The product of |d_v|_v over finite places is D^(-1). Hence DG1
is an equality of the actual global point-one sections:

```math
                    f_\psi(1,g)=D^{-1}f_0(1,gb).          \tag{DG2}
```

For a continuation argument, choose a holomorphic induced family
f_0(s) with left diagonal factor |a/d|^s and the same real
weight-two K-type. Use D^(-s)R_b f_0(s) as the family for the
left side. At s=1 it is exactly the actual section by DG2.
In the convergence region, summing over B(F)\\GL2(F) gives
D^(-s)E_0(s,gb), term by term.
Continue meromorphically to one. The only residual spherical
constant component has real weight zero; the fixed weight-two
family is holomorphic at one, as in GR. Thus its value depends
only on the section value, with no derivative-of-section residue.
The GS anisotropic probability Siegel–Weil identity therefore gives

```math
                    \Theta_{\rm gen}(g)=D^{-1}E_0(1,gb).
                                                               \tag{DG3}
```

This is right translation of an automorphic Eisenstein series,
not conjugation of its rational summation group. No rationality
of b is required.

## 3. The product and its actual determinant fiber

Define Xi_0(g)=Xi(gb^(-1)) and Z_0=Xi_0 E_0(1,-). This is a
global automorphic cusp form with the same central character
and real weight as the original product. In particular the
binary finite function was right-translated, not replaced by an
arbitrary local newvector. Direct substitution into DG3 gives

```math
 Z(g)=\Xi(g)\Theta_{\rm gen}(g)=D^{-1}Z_0(gb),\qquad
 S_{\rm gen}=D^{-2}S_b,\qquad
 S_b=\int_{[SL2]}|Z_0(gb)|^2\,dg_{\rm prob}.                \tag{DG4}
```

The original hL binary scalar is retained.
The integral S_b is the probability norm on the actual determinant
fiber represented by b, using the same mu_2(A) quotient in DP.
It need not be the identity fiber. Its finite determinant class
is the class of the inverse different idele in DP's finite
quadratic component group.

Equivalently, for the actual common compact of Z_0 and the finite
component group C, probability disintegration gives the Fourier SUM

```math
 S_b=\sum_{\chi\in\widehat C}\chi(\det b)^{-1}
           \langle Z_0,Z_0\otimes\chi\rangle_{\rm GL2,prob}.
```

These characters are quadratic, so replacing a character or its
value by its inverse is immaterial. There is no |C| divisor.
This is the same DP formula at a specified component, not a new
equality of all component norms.

## 4. The precise remaining scale

For the even-degree quaternion source, the SU15 sufficient target
hL S_gen>=16^(-d)exp(-o(d)) becomes exactly

```math
                 hL S_b\ge D^2\,16^{-d}\exp(-o(d)).
```

The identity does not prove or disprove this estimate. In
particular one cannot remove the displayed D^2 by invoking
unitarity of right translation on the full GL2 quotient:
the original question is the specified SL2 determinant fiber,
and even a full-quotient norm would retain DG3's scalar D^(-1).
No uniform lower bound for E_0 or the product is inferred.

## 5. The external ideal-class input and exact factorization

Use Hecke's theorem that the different ideal class of a number field
is a square in its ORDINARY ideal class group. The exact statement was
read in Denis Simon, JTNB20(2008), printed824, Theorem5:
[primary PDF](https://www.numdam.org/article/JTNB_2008__20_3_811_0.pdf).
Simon attributes it to Hecke, Theorem176. This is a cited classical
input; no full audit of Hecke's proof is claimed. No narrow or ray
class assertion is substituted.

Let F be totally real, D=D_F, and b the DG adelic diagonal with
finite entries diag(d_v^(-1),1) and real entries1. Put a=det b.
Its fractional ideal is Different_F^(-1). Hecke's theorem gives a
fractional ideal J and r in F* such that

```math
\mathfrak D_F^{-1}=(r)J^2.
```

Choose a finite idele z_f representing J. At real place sigma choose
z_sigma=|sigma(r)|^(-1/2). Define u=a/(r z^2). Then

```math
u_v\in O_v^*\quad(v\text{ finite}),\qquad
u_\sigma=\mathop{\mathrm{sgn}}(\sigma(r))\in\{1,-1\}.       \tag{DH1}
```

With gamma=diag(r,1) and k=diag(u,1), the matrix
s=z^(-1)gamma^(-1)b k^(-1) has determinant1. Thus

```math
b=\gamma z s k,\qquad \gamma\in GL_2(F),\quad
s\in SL_2(\mathbb A_F),\quad
k\in\prod_{v<\infty}GL_2(O_v)\times O(2)^d.             \tag{DH2}
```

The choices need not be canonical and their heights are not bounded.
Only the displayed compact membership is used.

## 6. Exact norm transfer with the compact action retained

For any automorphic cusp form Z of unitary central character omega,

```math
\int_{[SL_2]}|Z(gb)|^2\,dg_{\rm prob}
 =\int_{[SL_2]}|Z(gk)|^2\,dg_{\rm prob}.                  \tag{DH3}
```

Indeed Z(g gamma z s k)=omega(z)Z(gamma^(-1)g gamma s k).
Conjugation by the rational gamma preserves SL_2(F) and its adelic
quotient probability; right translation by s also preserves it.
The central scalar has modulus one. This proves DH3 without asserting
that k fixes Z, and without replacing a fiber integral by the full
GL_2 quotient norm.

## 7. The actual finite norm-unit line action

Now take DG's Z_0=Xi_0 E_0(1,-), Xi_0(g)=Xi_(psi_c)(g b^(-1)).
At a finite place put U_v=N_(E_v/F_v)(O_Ev^*). For u in U_v choose
x in O_Ev^* with Nx=u and put k_u=diag(1,u).
Use the exact GS similitude formula and the same CT seed Phi_v.
The local scalar extensions are lambda_v=psi_(c,v) and
lambda'_v=psi_(a_v c,v), so both are quadratic and restrict to
chi on the norm-one torus. Unit multiplication preserves every
unit cutoff and every integral-lattice factor in CT7. Therefore

```math
L(x)\Phi_v=\lambda'_v(x)^{-1}\Phi_v.
```

For the unit-norm similitude x, the Weil covariance is

```math
\omega((gk_u)_1)=L(x)^{-1}\omega(g_1)L(x).
```

It follows on the norm-determinant domain that
Xi(g k_u)=lambda_v(x)^(-1)lambda'_v(x)^(-1) Xi(g).
For completeness, the equality follows directly by using the norm
lift t_0 x for det(g)u in GS2: L(t t_0 x) cancels the left L(x)^(-1)
in the covariance, and the character contributes lambda_v(x)^(-1).
The rational extension and zero extension obey the same equality
because k_u has norm determinant. The scalar is independent of x:
a different lift differs by a compact norm-one unit, on which both
characters agree. Equivalently the scalar is (a_v,u)_(F_v).
It has modulus one. Since b is diagonal, k_u commutes with b, so
Xi_0 has the SAME right line covariance.

For the auxiliary section choose y in O_Bv^* with Nrd y=u.
Reduced norm is onto local units for both split and division
quaternion algebras. Left multiplication by y preserves2O_Bv, so
its similitude operator fixes the actual auxiliary indicator.
The same covariance, evaluated at zero, gives
f_(0,v)(1,g k_u)=f_(0,v)(1,g): all absolute-value factors are one.
The argument uses the literal relative-character section, not a
new spherical seed. Summing and continuing the fixed weight-two
family proves E_0(1,g k_u)=E_0(1,g).

Thus Z_0 has a unit-modulus line action under every finite k_u.
It also has this property for diag(u,1), since that matrix is the
product of the central uI and diag(1,u^(-1)). In particular

```math
\big|Z_0(g\mathop{\mathrm{diag}}(u,1))\big|=|Z_0(g)|,
\qquad u\in\prod_{v<\infty} U_v,
\quad u_\infty=1.                                      \tag{DH4}
```

The local norm inputs are the previously used unramified-unit norm
surjectivity and quaternion maximal-order unit norm surjectivity;
quadratic local reciprocity identifies the remaining unit index.
At a split or unramified quadratic place U_v=O_v^*. At a ramified
quadratic field place its index in O_v^* is exactly2: the full norm
index is2 and its valuation image is all of Z. This includes dyadic
ramification. No assertion about nonmaximal orders is used.

## 8. A controlled collection of actual compact translates

Let r_E be the number of finite places ramified in E/F. Choose one
representative for each of the two unit-norm cosets at those places,
and representative1 at every other finite place. Keep every real
sign choice separately. There are at most

```math
2^{d+r_E}=2^d\exp(o(d))                                  \tag{DH5}
```

resulting diagonal compact representatives k_j. The last equality
uses r_E<=log(R_E)/log2=o(d), already proved for the Salem family.
Every k in DH2 is one of these k_j times a diagonal finite norm-unit
matrix. All factors are diagonal and commute. DH4 and DH3 therefore
show that for ONE ACTUAL j, depending on the different choices,

```math
S_b=\|R_{k_j}Z_0|_{SL_2}\|_{\rm prob}^2,\qquad
S_{\rm gen}=D^{-2}\|R_{k_j}Z_0|_{SL_2}\|_{\rm prob}^2.     \tag{DH6}
```

This is a reduction to explicit unit/sign translates, not their
average or maximum. The actual representative cannot be selected
for a better norm without another source-preserving argument.
Neither the norms of the different k_j translates nor the residual
quadratic-twist pairings are asserted equal. The determinant Fourier
formula DP remains a SUM. No ordinary class-number factor is introduced
by this reduction, but its absence is not a lower norm estimate.

This proof keeps all real signs, all relative-ramified unit cosets,
and the actual compact action on the translated binary vector. The
required estimate h L S_b >= D^2 16^(-d) exp(-o(d)) is still unproved.
The direct-character scope is the one in DG; arbitrary packet characters
or a larger joint binary operator are not imported here.

## Written-proof review and scope

The tensor researcher derived and read the complete DG argument; the coordinating and five-flow researchers independently read the entire proof and reopened its RT/GS/GR/DP normalization interfaces. The coordinator derived and read DH; the tensor and five-flow researchers independently read its complete proof and reopened the actual GS/CT convention. The coordinator and five-flow reviewer read Simon's exact Theorem 5 in the primary PDF. Hecke's classical result is a cited input; no full audit of its proof is claimed.

All three researchers read the entire saved DG/DH proof and passed its integration review, including the direct-character scope and actual compact action. The final change to this paragraph records those receipts only.

The factorization and local unit action preserve the actual source and specified determinant fiber. No lower genus-product bound, Salem gap, numerical proof or Lean verification is claimed.
