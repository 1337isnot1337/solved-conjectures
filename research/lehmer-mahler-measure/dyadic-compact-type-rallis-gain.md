# A compact-type saving in the actual dyadic scalar Rallis operator

At a dyadic place where the base field is unramified over
$`\mathbb Q_2`$ and the binary quadratic algebra is unramified or
split, assume also that the quaternion block is split. The literal
rank-six scalar Rallis operator then satisfies
```math
 \|A_{e,v}(\pi_v)\|\le 28q_v^{-2}.                              \tag{KC1}
```
The estimate is uniform over the actual tempered source
representations and every permitted quadratic extension of the CT
torus character. For the original $`B_0=(-3,-1)\otimes F`$ or the
even-degree all-finite-split quaternion source, a bounded-Mahler
Salem family with the entire Salem field unramified above two
therefore satisfies
```math
 \|\mathcal A_6\|\le4^{-d}\exp(o_B(d)).                         \tag{KC2}
```
This improves the previous subexponential upper bound for the
same evaluated operator. It changes neither the source nor its
period. The finite orthogonal frame can still have degree-root
256, as proved in the [Coxeter-family calculation](orthogonal-dyadic-planes-in-a-coxeter-salem-family.md).
No multiplication-norm lower bound is asserted here.

## 1. Compact averaging before scalar compression

Let $`K`$ be a compact group with probability Haar, let $`C`$ be a
finite-dimensional unitary $`K`$-module, and let $`e\in C`$ be a
unit vector. Suppose every irreducible constituent of
$`C_e=\mathop{\mathrm{span}}K e`$ has dimension at least $`D_0`$.
For a unitary representation $`\pi`$, put
```math
 P_K=\int_K \overline\pi(k)\otimes\rho_C(k)\,dk,
 \qquad J_e u=u\otimes e.
```
The compact integral is the orthogonal projection onto invariant
tensors. Schur orthogonality gives
```math
 \|P_KJ_e\|^2=\|J_e^*P_KJ_e\|\le D_0^{-1}.                     \tag{KC3}
```
For an explicit multiplicity check, decompose
$`C_e=\bigoplus_\tau V_\tau\otimes M_\tau`$ and write the
$`\tau`$-part of $`e`$ as $`e_\tau`$. Averaging its matrix
coefficient gives, on a matching $`\pi|_K`$-isotypic subspace,
a positive matrix of norm at most
$`\|e_\tau\|^2/\dim V_\tau`$. Distinct isotypic subspaces are
orthogonal. Taking their maximum proves KC3, including arbitrary
multiplicities. The conjugate-source convention only conjugates
the matching irreducible type.

Now let $`C\subset\mathcal S(W_v)`$ be an isometrically embedded
compact-stable coset module. Write
```math
 Z_C=\int_{SL_2(F_v)}\overline\pi(g)\otimes
                 J_C^*\omega(g)J_C\,dg,
 \qquad A_e=J_e^*Z_CJ_e .
```
The integrals are the convergent Cartan-truncation limits used in
[QB4--QB6](quaternion-auxiliary-rallis-interface.md#6-a-rank-six-matrix-envelope-for-all-compact-types).
Left and right translation by $`K`$ preserve each Cartan truncation,
and $`J_C`$ intertwines the compact action. Therefore
$`Z_C=P_KZ_CP_K`$, whence
```math
 \|A_e\|\le \|Z_C\|/D_0.                                      \tag{KC4}
```
Only the cyclic compact submodule containing $`e`$ needs the
dimension bound. The matrix estimate may be taken on the larger
full coset module. This is a scalar evaluated-operator statement,
not a replacement of the original global coefficient metric.

## 2. The literal relative dyadic model

Write $`O=O_{F_v}`$, $`k=O/2O`$ and $`q=|k|`$, assuming
$`F_v/\mathbb Q_2`$ unramified. Let $`S=O_{E_v}`$, allowing
$`S=O\times O`$, and let $`Q_E=N_{E_v/F_v}`$. Its polar pairing
$`B_E`$ is unimodular. The trace additive character $`\psi_0`$
has conductor $`O`$; set
$`\overline\psi(t)=\psi_0(\widetilde t/2)`$ on $`k`$. It is
nontrivial. Use the self-dual measure, for which $`\mathop{\mathrm{vol}}(S)=1`$.

The binary source is
$`\phi_E(x)=(c,x)_{E_v}1_{S^\times}(x)`$, where $`c`$ is a
unit anti-invariant element. In the split case the symbol and unit
cutoff mean their products over both factors. By
[CT3--CT8](odd-twisted-km-period.md#2-an-intrinsic-finite-modulus-and-the-actual-schwartz-vector),
the character is trivial on $`1+4S`$. The permitted local scalar
choices leave its restriction to the norm-one units unchanged.

Apply the exact unitary dilation of
[QB10](quaternion-auxiliary-rallis-interface.md#8-the-literal-bad-place-vector-and-dyadic-scalar-dilation).
The resulting unit seed is a scalar multiple of
```math
 e'(x_E,x_B)=\phi_E(2x_E)1_{O_B}(x_B),\qquad O_B=M_2(O).
```
The quaternion indicator is fixed by $`K=SL_2(O)`$: its split
rank-four norm lattice is self-dual, its upper unipotents act
trivially and its Weil index and unit diagonal character are one.
Thus the cyclic compact type is entirely the binary type of
$`\phi_E(2x)`$. The full rank-six module may be taken from
$`L'=2S\perp O_B`$. Its polar exponents are
```math
                  0,0,0,0,2,2.                               \tag{KC5}
```

## 3. Wave packets and a normal subgroup of the modular compact

The binary coset space is $`\mathcal S((\tfrac12 S)/(2S))`$.
For $`x_0,z\in\overline S=S/2S`$, choose lifts and define the
unit wave packet supported on $`\widetilde x_0/2+S`$ by
```math
 w_{x_0,z}(\widetilde x_0/2+y)
     =\psi_0(B_E(\widetilde z/2,y)),\qquad y\in S .
```
These $`q^4`$ packets are an orthonormal basis: distinct support
cosets are disjoint, and on one support coset the characters of
$`S/2S`$ are orthogonal. Changing the lift of $`x_0`$ changes a
packet only by a scalar phase.

Each nonzero support fiber of $`\phi_E(2x)`$ is one such packet,
times a scalar. Indeed the unit cutoff is constant there and
```math
 (c,\widetilde x_0+2y)_{E_v}
 =(c,\widetilde x_0)_{E_v}
      (c,1+2y/\widetilde x_0)_{E_v}.
```
The second factor is an additive character of $`y\bmod2S`$.
On scalar $`y=t x_0`$, its value is $`(-1,1+2\widetilde t)_{F_v}`$.
The relative discriminant character is unramified, so the factor
from $`c^2`$ is trivial on units. This scalar character is
nontrivial on $`(1+2O)/(1+4O)`$: the quadratic extension
$`F_v(i)/F_v`$ has Eisenstein uniformizer $`i-1`$ and discriminant
$`-4`$. Thus there is a fixed $`b\in k^\times`$ such that every
nonzero packet satisfies
```math
                 \overline B_E(z,x_0)=b.                       \tag{KC6}
```
This is the same local scalar-character calculation as
[FP1](orthogonal-dyadic-planes-in-a-coxeter-salem-family.md#1-a-fourier-character-identifies-its-residue-plane).
In particular $`x_0,z`$ are a basis of the two-dimensional
$`k`$-space $`\overline S`$.

Let $`K_1=\ker(SL_2(O)\to SL_2(k))`$ and
$`K_2=\ker(SL_2(O)\to SL_2(O/4O))`$. Their quotient is the
additive group of matrices
$`\left(\begin{smallmatrix}a&b_1\\c_1&a\end{smallmatrix}\right)`$
over $`k`$. On a packet, the three generating types act by
```math
 \begin{array}{c|c}
 n(2\widetilde b_1)&\overline\psi(b_1Q_E(x_0))
 \\ m(1+2\widetilde a)&\overline\psi(a\overline B_E(z,x_0))
 \\ w n(2\widetilde c_1)w^{-1}&\overline\psi(c_1Q_E(z))
 \end{array} .                                                   \tag{KC7}
```
Inverse and Weyl sign choices agree modulo two. For the first
row expand $`Q_E(\widetilde x_0/2+y)`$; only
$`Q_E(x_0)/4`$ contributes after multiplication by two. The
second row translates $`y`$ by $`a x_0`$, and its unramified
Weil diagonal character is trivial on units. Fourier transform
interchanges the packet labels $`(x_0,z)`$ with $`(z,-x_0)`$,
up to phase, proving the third row. These formulas also show that
$`K_2`$ acts trivially on this module.

The three coefficients in KC7 are precisely the coefficients of
the quadratic form
```math
                   q_{x_0,z}(s,t)=Q_E(sx_0+tz).                 \tag{KC8}
```
Different such forms give different $`K_1/K_2`$ characters, by
the nondegeneracy of the additive trace pairing. The full compact
group permutes the packet labels up to phase. Its generators act
by $`z\mapsto z+u x_0`$, by inverse scaling of the two labels,
and by their interchange. These are the usual $`SL_2(k)`$ basis
changes. Hence the normal-subgroup characters in the cyclic seed
module lie in a single $`SL_2(k)`$ orbit: the nonsingular binary
forms of the prescribed type with polar coefficient $`b`$.

Put $`\varepsilon=1`$ for split $`E_v`$ and $`-1`$ for the
unramified field. The stabilizer of one such form is
$`O_2^\varepsilon(k)`$, of order $`2(q-\varepsilon)`$. It lies
in $`SL_2(k)`$ since it preserves the alternating polar form.
The orbit has size
```math
 D_0=\frac{|SL_2(k)|}{|O_2^\varepsilon(k)|}
          =\frac{q(q+\varepsilon)}2.                            \tag{KC9}
```
Every nonzero irreducible compact constituent of the cyclic module
contains all these characters: start with one nonzero character
space and translate by $`K`$. Distinct characters have independent
eigenspaces. Its dimension is therefore at least $`D_0`$.
This argument does not assume irreducibility of the entire binary
type or invoke a multiplicity-free local correspondence.

## 4. The actual scalar bound and its global consequence

For KC5 the existing matrix/tree proof gives
```math
 \|Z_{L'}\|\le C(q)
 :=1+(1+q^{-1})\sum_{j\ge1}(2j+1)q^{-2j+\min(j,2)}
 \le\frac{73}{12}<7.                                             \tag{KC10}
```
Each summand decreases with $`q`$. At $`q=2`$ the terms at
$`j=1,2`$ and the remaining geometric tail sum to
$`1+(3/2)(3/2+5/4+23/36)=73/12`$.
The bound is the isometric full-matrix bound, before scalar
compression. Its Cartan sum and the corresponding smooth
integrals converge as in QB6. Combining KC4 and KC9 gives
```math
 \|A_{e,v}(\pi_v)\|
 \le\frac{2C(q)}{q(q+\varepsilon)}
 \le28q^{-2}.                                                    \tag{KC11}
```
The unitary dilation preserves the norm of the original scalar
operator, so KC11 proves KC1 for the unchanged finite source.

Suppose now every dyadic place is as above. Then
$`\prod_{v\mid2}q_v=2^d`$ and $`b_2=o_B(d)`$. The good Euler
factors and the other bad-place factors have subexponential
product by the [complete scalar argument QB9--QB12](quaternion-auxiliary-rallis-interface.md#9-the-complete-subexponential-scalar-bound)
and [LF6--LF7, RC3](relative-lvalue-damping.md). Cancel the bad
normalizing Euler factors as in that argument before estimating.
KC11 contributes
```math
 \prod_{v\mid2}28q_v^{-2}=4^{-d}28^{b_2},
```
which proves KC2 on the actual scalar image, with all automorphic
multiplicities retained. The stated Coxeter family meets these
local hypotheses.

Replacing the previous $`\exp(o_B(d))`$ scalar envelope by KC2
in [PN6--PN10](direct-probability-norm-budget.md#2-the-actual-scalar-physical-norm)
saves a factor $`4^d`$ in the energy upper estimate. For the
even-degree all-finite-split quaternion source, the fixed-radius
comparison base becomes $`3/(8\pi^3)`$ in place of
$`3/(2\pi^3)`$, before any growing-collar improvement. The
geometric frame is unchanged, and the actual covariance still
requires its own quantitative lower bound.

## Written-proof scope

This is a direct compact-projection and finite Fourier calculation.
The author reopened the complete saved CT local-character argument,
FP1--FP5, LT's isometric matrix convolution proof, QB4--QB10 and
the physical normalization PN5--PN10, and read this complete saved
proof. The external temperedness and Rallis inputs are the
previously reviewed ones used in QB; no new full external proof
audit is claimed. Scoped Markdown, repair idempotence, controls,
EOF and all eight local dependency targets were checked. The
author read the exact display-only repairs after the complete
saved read. The independent five-flow reviewer passed the complete
saved KC1--KC11 proof at SHA-256
`8897f203ee18a3593e3efa57fe27ae9be6ea01b8cf8e19b20d6f1bc36a46a872`.
The subsequent opening clarification explicitly states the split
quaternion hypothesis already used in Section 2; it changes no
formula or proof step.
