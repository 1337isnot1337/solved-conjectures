# A coherent reduction to Gross--Prasad lines

This note strengthens the finite test-vector comparison to an operator
inequality retaining cross terms between different automorphic
representations. It uses the actual Salem source depth and the same
allowed spectrum. Its cost is an arbitrarily small discriminant power
with explicit degree growth. The resulting Gross--Prasad-line operator
and the theta-source norm remain to be bounded; no conductor range is
removed.

## 1. Two operators on the same spectral set

Fix a finite set $`\Pi`$ of cuspidal representations occurring at the
actual source fixer $`K_H`$ and full real maximal compact, and positive
scalar weights $`w_\pi`$. Use the
[common probability normalization](toric-masses-and-euler-factors.md#1-one-common-final-measure).
Put
```math
 V_{\rm act}=\bigoplus_{\pi\in\Pi}V_\pi^{K_HK_\infty},
 \qquad
 \|x\|_w^2=\sum_{\pi\in\Pi}w_\pi\|x_\pi\|^2.
```
The operator $`\mathcal P_{\rm act}`$ has coordinates
$`\ell_\chi(x)`$ in the exact finite packet dual, with the
$`\ell^2`$ norm of
[TW3](toric-packet-central-value-gram.md#1-exact-group-packet-and-probability-conventions).

For each $`\pi`$, choose a probability-unit pure tensor
$`v_\pi^{\rm GP}`$ whose finite local vectors are the ST/NS
comparison vectors and whose real components are the same scalar
lines as the actual source. Define
```math
 \bigl(\mathcal P_{\rm GP}a\bigr)_\chi
   =\sum_{\pi\in\Pi}a_\pi\ell_\chi(v_\pi^{\rm GP}),
 \qquad
 \|a\|_w^2=\sum_{\pi\in\Pi}w_\pi|a_\pi|^2.
 \tag{OC1}
```
These vectors need not be fixed by the original $`K_H`$ or by
$`K_T`$. OC1 uses the full adelic toric integrals. Averaging a
comparison vector over $`K_T`$ leaves these integrals unchanged,
because every $`\chi`$ is trivial there. We do not identify them
with unaveraged marked-axis restrictions of the comparison vectors,
and do not need inversion symmetry of the comparison range.

For $`t`$ in the finite adelic torus, change of variables gives
```math
                 \ell_\chi(R(t)v)=\chi(t)\ell_\chi(v).
 \tag{OC2}
```
Thus torus translation acts on the packet output by a diagonal
unitary $`U_t`$. Its entries depend only on the class of $`t`$
in $`C_T`$. At nonsplit places, every packet character has the
same trivial local character on the whole compact torus.

Representations with zero local toric Hom at a nonsplit or real
place contribute zero to both operators and may be removed.
Global central-value zeros for individual $`\chi`$ cause no
division below.

## 2. Simultaneous nonsplit contractions

At a nonsplit place take a unit vector $`e_v`$ in the trivial
toric line, and let $`v_v^{\rm GP}`$ be the unit comparison vector.
With inner products linear in the first slot, set
```math
 \mathcal R_{\pi,v}x
      =\frac{\langle x,e_v\rangle}
             {\langle v_v^{\rm GP},e_v\rangle}.
```
Local multiplicity one shows that replacing $`x`$ by
$`\mathcal R_{\pi,v}x\,v_v^{\rm GP}`$ preserves every global
$`\ell_\chi`$, with arbitrary other local vectors. This is a
simultaneous operation for all packet characters.

The test-vector property makes the denominator nonzero.
The [nonsplit calculation](finite-toric-vector-bound.md#10-the-one-remaining-local-comparison)
gives
```math
 \|\mathcal R_{\pi,v}\|^2
 \le
 \begin{cases}
 1,&E_v/F_v\text{ unramified},
 \\ C_{\rm ns},&E_v/F_v\text{ ramified},
 \end{cases}
 \qquad
 C_{\rm ns}=\frac2{1-r_*},
 \quad
 r_*=\frac{2^{1/8}+2^{-1/8}}{\sqrt2+1/\sqrt2}\lt1.
 \tag{OC3}
```
The first bound includes ramified $`\pi_v`$. In the second,
the only nontrivial case is unramified $`\pi_v`$, whose squared
comparison-vector overlap is $`(1+r)/2`$. For ramified
$`\pi_v`$ the comparison toric vector has overlap one.

Tensoring these contractions and taking a Hilbert direct sum over
$`\pi`$ gives squared operator norm at most $`C_{\rm ns}^r`$,
where $`r`$ counts the relatively ramified finite places.
The actual fixer may impose coupled conditions. Its fixed space
is a subspace of the tensor product of local-intersection fixed
spaces, and restriction to that subspace cannot increase the norm.

## 3. Three translated terms for each split basis vector

At a split place put $`N=v(2a\mathfrak d_F)`$, as in
[ST13](finite-toric-vector-bound.md#7-a-depth-ideal-for-the-exact-marked-salem-source).
If $`N=0`$, the actual space is contained in the spherical line.
For $`N\ge1`$, the
[fixer and complete oldspace calculation](finite-toric-vector-bound.md#5-an-arbitrary-fixer-containing-maximal-torus-units)
puts the actual space inside
```math
 \pi(a_N)\pi^{K_0(\mathfrak p^{2N})},
 \qquad a_j=\mathop{\rm diag}(\varpi^j,1).
```
If $`c=c(\pi)\le2N`$, a basis is
$`u_j=\pi(a_{N-j})v_0`$, $`0\le j\le2N-c`$, with unit
newvector $`v_0`$. The space is zero if $`c>2N`$.
The saved support argument proves the basis, not only its dimension.

For $`c=0`$, put
$`A=(\alpha+\alpha^{-1})/\sqrt q`$, $`B=-1/q`$,
$`r=A/(1-B)`$, and
$`\sigma^2=(1-B^2)(1-r^2)`$.
The orthonormal innovation basis is
```math
 e_0=u_0,\qquad
 e_1=\frac{u_1-ru_0}{\sqrt{1-r^2}},\qquad
 e_j=\frac{u_j-Au_{j-1}-Bu_{j-2}}{\sigma}\quad(j\ge2).
```
For an unramified quadratic twist $`\chi_{\rm St}`$ of
Steinberg, use $`e_0=u_0`$ and
$`e_j=(u_j-ru_{j-1})/\sqrt{1-r^2}`$, with
$`r=\chi_{\rm St}(\varpi)/q`$ and $`|r|\le1/2`$.
If $`L(s,\pi)=1`$, the $`u_j`$ are already orthonormal.
These are the [reviewed split formulas](finite-toric-vector-bound.md#3-the-spherical-covariance-and-exact-innovations).
In every case,
```math
 e_{\pi,j}=\sum_{\nu=0}^2
          d_{\pi,j,\nu}\,\pi(a_{N-j+\nu})v_0.
 \tag{OC4}
```
Unused terms and indices are zero.

The uniform Ramanujan input in ST gives $`|r|\le r_*`$ in
the spherical case, and
$`\sigma\ge s_*:=\sqrt{3(1-r_*^2)/4}`$.
For each $`j`$, simultaneously over $`\pi`$, the three coefficient
suprema are bounded by
$`1/s_*`$, $`(3/2)/s_*`$, and $`(1/2)/s_*`$.
These dominate all the cases above. Consequently
```math
 \sum_{\nu=0}^2\sup_\pi|d_{\pi,j,\nu}|
   \le\frac3{s_*}=\sqrt{K_{\rm sp}},
 \qquad K_{\rm sp}=\frac{12}{1-r_*^2}.
 \tag{OC5}
```
The diagonal operators defined by these coefficients on the
$`\pi`$-indexed space have the same bounds for every scalar
weight $`w_\pi`$.

## 4. The coherent operator inequality

Let $`S_{\rm sp}^+`$ be the positive-depth split places, let
$`s=|S_{\rm sp}^+|`$, and put
$`J=\prod_{v\in S_{\rm sp}^+}(2N_v+1)`$.
After OC3, expand in the orthonormal product innovation basis.
This gives coefficient vectors $`a_{\boldsymbol j}`$, indexed
by $`0\le j_v\le2N_v`$; forbidden indices for a given
$`\pi`$ have zero coordinates. Orthogonality gives
```math
       \sum_{\boldsymbol j}\|a_{\boldsymbol j}\|_w^2
                    \le C_{\rm ns}^r\|x\|_w^2.
 \tag{OC6}
```

For a fixed $`\boldsymbol j`$, expanding OC4 at each split
place and applying OC2 expresses its packet output as
```math
 \sum_{\boldsymbol\nu\in\{0,1,2\}^s}
 U_{t(\boldsymbol j,\boldsymbol\nu)}
       \mathcal P_{\rm GP}
       D_{\boldsymbol j,\boldsymbol\nu}a_{\boldsymbol j}.
```
Here $`D_{\boldsymbol j,\boldsymbol\nu}`$ is diagonal in
$`\pi`$, and $`t(\boldsymbol j,\boldsymbol\nu)`$ has local
torus exponent $`N_v-j_v+\nu_v`$. These exponents are
independent of $`\pi`$. The triangle inequality, unitarity
and OC5 bound this output norm by
```math
 K_{\rm sp}^{s/2}
       \|\mathcal P_{\rm GP}\|_w\|a_{\boldsymbol j}\|_w.
```
Cauchy--Schwarz over $`\boldsymbol j`$ and OC6 therefore give
```math
 \|\mathcal P_{\rm act}\|_w^2
 \le C_{\rm ns}^rK_{\rm sp}^s
       \left(\prod_{v\in S_{\rm sp}^+}(2N_v+1)\right)
                       \|\mathcal P_{\rm GP}\|_w^2.
 \tag{OC7}
```

No absolute value is taken inside a sum over $`\pi`$.
All those cross terms stay in the same operator
$`\mathcal P_{\rm GP}`$. The argument introduces no factor
$`h_T`$, number of representations, or number of eigenfunctions.
It counts only the product of local oldspace dimensions.

The global scalar in a factorized toric functional can depend on
$`\pi`$ and $`\chi`$. We never divide it out: OC2 is an
identity for the actual global functional, and OC3 preserves it
by a local contraction with character one. Its possible zeros
do not obstruct OC7.

## 5. Arithmetic size and remaining scope

Put $`C_{\rm coh}=\max(1,K_{\rm sp},C_{\rm ns})`$.
For $`\mathfrak n_{\rm tot}`$ from
[NS5](finite-toric-vector-bound.md#11-combining-all-finite-places),
the multiplier in OC7 is at most
```math
       \prod_{v(\mathfrak n_{\rm tot})>0}
                C_{\rm coh}\bigl(2v(\mathfrak n_{\rm tot})+1\bigr).
```
The [ST15 product argument](finite-toric-vector-bound.md#8-the-product-cost-is-an-arbitrarily-small-discriminant-power)
works with any fixed absolute $`C_{\rm coh}`$.
Using NS6, for $`M(P)\le M_0`$ and $`\varepsilon>0`$,
```math
 \boxed{\displaystyle
 \|\mathcal P_{\rm act}\|_w^2
 \le D_F^\varepsilon32^{\varepsilon d}M_0^{3\varepsilon}
     \exp\!\left[
        C_{M_0,\varepsilon}
            \left(1+\sqrt{d\log(d+1)}\right)\right]
                  \|\mathcal P_{\rm GP}\|_w^2.}
 \tag{OC8}
```

This is uniform over finite $`\Pi`$. Taking suprema over finite
spectral sets gives the same inequality for possibly infinite
operator norms. Boundedness of the comparison operator therefore
implies boundedness with this cost; no unproved boundedness
statement at a new automorphic level is needed.

The operator on the right still ranges over the same representations
allowed by the original $`K_H`$. It is not a level-one or
bounded-conductor replacement. Its coherent Gram, central values,
physical quotient-volume conversion and special-source coefficient
norms remain to be estimated. OC8 strengthens NS7 from a diagonal
toric trace comparison to an operator reduction; it does not prove
an arithmetic bound for the comparison operator or a Mahler gap.

## 6. The normalized central-value matrix with its actual phases

Retain a finite spectral set $`\Pi`$, put
$`W=\mathop{\rm diag}(w_\pi)`$, and keep all packet characters.
Define
```math
 c_F=\frac{\sqrt{D_F/D_E}}{4\pi L_{\rm fin}(1,\eta)^2},
 \qquad
 q_\pi=\zeta_{F,{\rm fin}}(2)
                    \prod_{v\in S(\pi)}b_v.
 \tag{NC1}
```
The $`b_v`$ are exactly those of
[MF5](toric-masses-and-euler-factors.md#3-the-exact-salem-prefactor).
Each $`q_\pi`$ is positive, independent of $`\chi`$, and
contains no actual-vector comparison factor.

### 6.1. Definition retaining phases and zeros

Use the actual probability-unit Gross--Prasad periods to define
the complex matrix
```math
 Z_{\chi,\pi}
       =\frac{\ell_\chi(v_\pi^{\rm GP})}{\sqrt{c_Fq_\pi}}.
 \tag{NC2}
```
MF6 applied to a single comparison line, whose vector-comparison
factor is one, gives
```math
 |Z_{\chi,\pi}|^2
   =\frac{L_{\rm cmp}^{S_0}(1/2,\pi_E\otimes\Omega_\chi)}
           {L_{\rm cmp}^{S_0}(1,\pi,{\rm Ad})}.
 \tag{NC3}
```
The completion contains all archimedean local factors and no
discriminant power; $`S_0`$ is the original FMP omitted finite
set. At a global period zero, $`Z_{\chi,\pi}=0`$ and NC3
remains valid. Representations without a local toric model
have already been discarded as in Section 1.

The phases in NC2 are those of the actual periods; NC3 alone
does not define $`Z`$. Changing the unit phase of
$`v_\pi^{\rm GP}`$ multiplies a column by a unit scalar and
preserves $`\|ZW^{-1/2}\|`$. The latter norm is therefore
independent of those tensor phase choices. Its off-diagonal
Gram entries are not determined by central values alone.

There is an exact factorization
```math
 \mathcal P_{\rm GP}
     =\sqrt{c_F}\,Z\mathop{\rm diag}(\sqrt{q_\pi}).
```
Since the two diagonal matrices commute,
```math
 \|\mathcal P_{\rm GP}\|_w^2
     \le c_F\left(\sup_{\pi\in\Pi}q_\pi\right)
                              \|ZW^{-1/2}\|^2.
 \tag{NC4}
```

### 6.2. One joint arithmetic bound

Before applying OC8, retain OC7's explicit multiplier
```math
 K_{\rm old}
       =C_{\rm ns}^rK_{\rm sp}^s
                  \prod_{v\in S_{\rm sp}^+}(2N_v+1).
```
Every split factor $`b_v`$ appearing in $`q_\pi`$ occurs at
positive depth and is at most two. At an unramified field place it is at most
one, and at a ramified field place it is at most two.
Consequently
```math
 K_{\rm old}\sup_\pi q_\pi
  \le\zeta_{F,{\rm fin}}(2)
       \prod_{v(\mathfrak n_{\rm tot})>0}
          C_{\rm joint}\bigl(2v(\mathfrak n_{\rm tot})+1\bigr),
 \qquad C_{\rm joint}=2\max(1,K_{\rm sp},C_{\rm ns}).
```
Apply ST15 once with $`C_{\rm joint}`$, MF7 for the finite
zeta factor, and NS6 for the same depth ideal. For
$`M(P)\le M_0`$ and $`\varepsilon>0`$, put
```math
 Q_\varepsilon
  =D_F^\varepsilon32^{\varepsilon d}M_0^{3\varepsilon}
       \exp\!\left[
          C_{M_0,\varepsilon}
            \left(1+\sqrt{d\log(d+1)}\right)\right].
```
The preceding product is at most $`Q_\varepsilon`$.
Combining OC7 and NC4 gives
```math
          \|\mathcal P_{\rm act}\|_w^2
             \le c_FQ_\varepsilon\|ZW^{-1/2}\|^2.
 \tag{NC5}
```
This does not multiply two separately bounded discriminant
costs. The oldspace and Euler factors are combined before the
single application with exponent $`\varepsilon`$.

### 6.3. The remaining period condition

The matrix still uses the representations allowed by the
original $`K_H`$ and the full packet. No packet-cardinality or
spectral trace factor has been inserted. For an infinite
spectral set, the operator norm means the supremum over finite
restrictions and may be infinite until bounded separately.

For a finite spectral sum
$`G=G_{\rm char}+G_{\rm cusp}`$, TW5 and concatenation of
the two operators give
```math
 \|\mathcal PG\|^2
 \le\left(2+c_FQ_\varepsilon\|ZW^{-1/2}\|^2\right)
       \left(\|G_{\rm char}\|_{\rm prob}^2+
              \sum_\pi w_\pi\|G_\pi\|_{\rm prob}^2\right).
```
For the particular $`G=\mathcal B_C(\mathcal J_Af)`$,
obtaining TC11 still requires a bound of the second factor by
$`B_w`$ times the original $`E`$-side Haar norm squared.
Conditional on that specific source estimate,
```math
 A_{d,E}\le
       \left(2+c_FQ_\varepsilon\|ZW^{-1/2}\|^2\right)B_w.
```
No such source estimate is supplied here. Nor does this
normalization bound $`Z`$, its completed central/adjoint
entries, the inverse relative $`L`$-value or physical marked
volume. It isolates the coherent matrix and source estimates
after controlling the elementary finite factors and matching
the measures.

## Written-proof review

The coordinating and five-flow researchers independently read the
complete OC1--OC8 scratch and passed the mathematics. The actual
ST/NS basis, measure, local norm and source-depth dependencies
were reopened. Both reviews checked the common torus exponents,
weighted Hilbert norms, simultaneous nonsplit contractions and
retention of all cross terms.

The coordinating and five-flow researchers then read the complete
saved proof and both navigation changes. Both passed the final
mathematical and navigation review on the saved files.
No new external theorem, numerical tests or Lean verification
are claimed.

The coordinating and five-flow researchers independently read
the complete NC1--NC5 continuation scratch and passed the
mathematics. Both checked the actual-period phase definition,
single-line normalization and joint absorption with one
discriminant exponent. Both then read the complete saved
continuation and both navigation changes, and passed the final
mathematical and navigation review on the saved files.
