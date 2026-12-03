# A tempered rank-three local matrix bound

**Reviewed research, 2026-12-01.** This estimate applies to
the actual finite matrix in the [critical ternary Rallis formula](critical-ternary-rallis-interface.md#4-the-finite-scale-and-the-exact-critical-matrix).
It uses the whole lattice coset space and operator norms, so its
constant does not count coefficient vectors or automorphic copies.
It applies in every residual characteristic. The good-place
envelopes are deliberately not multiplied over all primes.
The [harmonic source reduction](harmonic-tempered-source-reduction.md)
provides the required finite-tempered, period-preserving source
in the Salem construction. The global central value and marked
component density remain unbounded here.

## 1. Local lattice, measure and compressed Weil matrix

Let $`k`$ be a nonarchimedean local field of characteristic zero,
with ring $`O`$, uniformizer $`\varpi`$ and residue size $`q`$.
Let $`\psi`$ be the actual additive character, possibly ramified.
For a nondegenerate rank-three quadratic space $`(W,Q)`$ put
$`B(x,y)=Q(x+y)-Q(x)-Q(y)`$. Let $`L`$ be an $`O`$-lattice with
$`\psi(bQ(x))=1`$ for every $`b\in O`$ and $`x\in L`$.
Write
```math
 L^\#=\{y:\psi(B(x,y))=1\text{ for all }x\in L\},\qquad
 D=L^\#/L\simeq\bigoplus_{i=1}^3 O/\varpi^{a_i}O,
 \quad 0\le a_1\le a_2\le a_3=A,\quad e=a_1+a_2+a_3.
 \tag{LT1}
```
Zero exponents are allowed. Use the self-dual additive measure
for $`\psi B`$; then
```math
                 v_L=\mathop{\rm vol}(L)=q^{-e/2}.
 \tag{LT2}
```
The functions $`1_{\mu+L}`$, $`\mu\in D`$, are orthogonal with
squared norm $`v_L`$. Denote their span by $`\mathcal E_L`$
and give the coefficient basis its Euclidean norm.
The integral lattice hypothesis makes this span stable under
the full compact preimage
$`\widetilde K\subset Mp_2(k)`$ of $`SL_2(O)`$.
The finite Weil action is unitary; no splitting of this compact
cover is assumed at two.

For the unnormalized indicator embedding $`j_L`$ define
```math
 M_L(g)=j_L^*\omega_\psi(g)j_L,\qquad
 a_j=\mathop{\rm diag}(\varpi^j,\varpi^{-j}),\quad j\ge0.
 \tag{LT3}
```
A chosen lift of $`a_j`$ acts by dilation, up to a scalar of
absolute value one. Its matrix has the exact form
```math
 M_L(a_j)_{\nu,\mu}
  =\varepsilon_j\,q^{-e/2-3j/2}\,
                        1_{\{\mu=\varpi^j\nu\text{ in }D\}},
 \qquad |\varepsilon_j|=1.
 \tag{LT4}
```
Every row has one nonzero entry. Each nonempty column has
$`|D[\varpi^j]|`$ such entries. Therefore
```math
 \|M_L(a_j)\|
   =q^{-e/2-3j/2+\frac12\sum_i\min(j,a_i)}.
 \tag{LT5}
```
This is the [saved MC dilation proof](finite-weil-operator-bound.md#1-local-setup-and-an-exact-compression) over $`k`$ in rank three.
It uses no odd-residue Gauss-sum identity. Compact multiplication
does not change this norm.

Haar measure on the metaplectic group is the pushforward-compatible
measure with $`\mathop{\rm vol}(\widetilde K)=1`$. The Cartan cell
has volume
```math
 v_j=(1+q^{-1})q^{2j}\quad(j\ge1),\qquad v_0=1.
 \tag{LT6}
```
For example the index is the number of lines over
$`O/\varpi^{2j}O`$. The finite central kernel produces no
additional factor.

## 2. A matrix convolution estimate without a dimension loss

Let $`\pi`$ be an irreducible tempered unitary representation of
$`Mp_2(k)`$, with the central sign required by the source
contraction. Tempered smooth coefficients lie in
$`L^{2+\epsilon}`$ for every $`\epsilon>0`$.
Cowling--Haagerup--Howe, *Almost L2 matrix coefficients*,
J. reine angew. Math. 387 (1988), Theorem 1 on printed p. 98,
therefore implies weak containment in the regular representation.
The theorem is for arbitrary locally compact groups, so applies
to this cover. Its statement and the operator-norm characterization
(2) on p. 98 were actually read in the
[primary paper scan](https://www.isibang.ac.in/~soumyashant/misc/collected-works-of-haagerup/1980s/1988_Almost_L2_matrix_coefficients.pdf).

For a compactly supported matrix-valued kernel $`M`$, weak
containment gives
```math
 \left\|\int \pi(g)\otimes M(g)\,dg\right\|
 \le
 \left\|\int \lambda(g)\otimes M(g)\,dg\right\|.
 \tag{LT7}
```
For clarity, the scalar inequality extends the representation to
the reduced group $`C^*`$-algebra; its matrix amplification is
contractive. This follows from the $`C^*`$ identity applied to
the positive matrix $`X^*X`$. Thus LT7 has no factor equal to
the matrix size.

Pointwise domination of vector-valued convolution by scalar
convolution gives, for $`F(g)\ge\|M(g)\|`$,
```math
 \left\|\int \lambda(g)\otimes M(g)\,dg\right\|
                         \le\|\lambda(F)\|.
 \tag{LT8}
```
Indeed the pointwise norm of the output is at most
$`F*\|f\|`$, and taking the scalar $`L^2`$ norm proves LT8.
It suffices here to take the nonnegative bi-compact envelope
from LT5, truncated to finitely many Cartan cells.

## 3. The required regular tree bound

The bi-compact convolution operator projects on both sides
to compact-fixed functions. These identify with square-summable
functions on one color class of the $`(q+1)`$-regular
Bruhat--Tits tree. The cell $`Ka_jK`$ acts as the sum over
vertices at distance $`2j`$. This also describes the scalar
operator on the cover: its central-even kernel and compact
average descend with the pushforward measure.

Here is an elementary bound for those distance operators.
Let $`\mathcal A`$ be the full-tree adjacency operator.
Orient edges toward one end. If $`S`$ is the normalized sum
over the $`q`$ children, then $`SS^*=1`$ and
$`\mathcal A=\sqrt q(S+S^*)`$. Hence
$`\|\mathcal A\|\le2\sqrt q`$.
Let $`\mathcal A_n`$ sum over distance $`n`$.
The nonbacktracking recurrence gives, for $`n\ge1`$,
```math
 \mathcal A_n=q^{n/2}
   \left[
      U_n\!\left(\frac{\mathcal A}{2\sqrt q}\right)
        -q^{-1}U_{n-2}\!\left(\frac{\mathcal A}{2\sqrt q}\right)
   \right],
 \qquad U_{-1}=0,
 \tag{LT9}
```
where $`U_n`$ is the second-kind Chebyshev polynomial.
The initial identities are
$`\mathcal A_1=\mathcal A`$ and
$`\mathcal A_2=\mathcal A^2-(q+1)1`$.
For $`|x|\le1`$, $`|U_n(x)|\le n+1`$, from its finite
trigonometric sum. Functional calculus therefore gives
```math
 \|\mathcal A_{2j}\|
 \le q^j\bigl((2j+1)+q^{-1}(2j-1)\bigr)
 \le v_j(2j+1)q^{-j}.
 \tag{LT10}
```
Restriction to either tree color cannot increase the norm.
Consequently any nonnegative radial envelope $`F`$ satisfies,
first for finite support,
```math
 \|\lambda(F)\|
 \le F(1)+\sum_{j\ge1}v_j F(a_j)(2j+1)q^{-j}.
 \tag{LT11}
```
No source-vector compact dimension occurs here.

## 4. The exact exponent and a uniform constant

Combining LT5--LT11 yields a bound by the convergent series
```math
 q^{-e/2}+
 (1+q^{-1})\sum_{j\ge1}(2j+1)
      q^{-e/2-j/2+\frac12\sum_i\min(j,a_i)}.
 \tag{LT12}
```
The exponent in the summand is at most $`-A/2`$.
To check this exactly, its slopes before, between and after
the three ordered elementary exponents are respectively
$`1,1/2,0,-1/2`$. Its maximum is attained throughout
$`a_2\le j\le A`$, where it equals $`-A/2`$.
For $`j>A`$ it equals $`-j/2`$.

Put $`u=q^{-1/2}`$. The compact term and the ranges
$`1\le j\le A`$, $`j=A+r`$ give
```math
 \left\|\int\pi(g)\otimes M_L(g)\,dg\right\|
 \le q^{-A/2}\left[
  1+(1+q^{-1})\left\{
      A(A+2)+(2A+1)\frac{u}{1-u}
                         +\frac{2u}{(1-u)^2}\right\}\right].
 \tag{LT13}
```
Since $`q\ge2`$,
$`u/(1-u)\le1+\sqrt2<5/2`$ and
$`2u/(1-u)^2\le8+6\sqrt2<17`$.
The bracket is at most
$`\tfrac32 A^2+\tfrac{21}{2}A+\tfrac{121}{4}`$,
which is at most $`32(A+1)^2`$ for every $`A\ge0`$.
Thus
```math
 \boxed{\quad
 \left\|\int\pi(g)\otimes M_L(g)\,dg\right\|
                   \le32(A+1)^2q^{-A/2}.
 \quad}
 \tag{LT14}
```
The integral is the operator-norm limit of its Cartan truncations:
LT11--LT12 give a summable bound for the differences.
On smooth source vectors this agrees with the ordinary
absolutely convergent local zeta integral at zero. To see
absolute convergence without a quantitative compact-type bound,
use Hölder: a tempered coefficient is in $`L^3`$, whereas
the Weil envelope is in $`L^{3/2}`$. In the latter test the
tail is $`q^{2j}q^{-9j/4}=q^{-j/4}`$.
Finite sums of coefficient pairs preserve this assertion.
The quantitative operator estimate remains LT14, without
inserting any of those finite dimensions.

## 5. Isometric subspaces and the normalized bad factor

The isometric full embedding is
$`J_L=v_L^{-1/2}j_L`$. If the actual finite family is any
isometrically embedded subspace of its coefficient space,
its zeta operator is a compression of the full operator
above. The same is true after restricting to the actual
compact-invariant source/Schwartz tensors. Compression has
norm at most one and may retain a nontrivial kernel.
No completeness or injectivity of the chosen family is used.

It follows that the raw isometric local matrix $`\mathcal Z_v(0)`$
in WR satisfies
```math
        \|\mathcal Z_v(0)\|
          \le32(A_v+1)^2q_v^{(e_v-A_v)/2}.
 \tag{LT15}
```
The conjugate source and unit Weil phases do not affect this
bound. In particular LT15 applies to WR's coupled
$`U\otimes\mathcal E_A`$ family inside the full coset space
for $`L_v=\mathfrak m_v\oplus O_{F,v}`$. The elementary
exponents are for the actual trace-additive dual, including
the different and the factor two.

For a tempered rank-one genuine representation, its standard
local factor, also after the actual quadratic twist, has
degree at most two and unitary-normalized inverse roots
of modulus at most one. This is the local parameter and
standard-factor compatibility in Gan--Savin Theorem 1.3(vii),
with the dyadic extension stated by Gan--Takeda and retained
in [HT Section 4](harmonic-tempered-source-reduction.md#4-local-theta-matching-includes-the-dyadic-places). Hence
```math
 \left|\frac{\zeta_v(2)}
 {L_v(1/2,\pi_v\times\chi_{W,v},\psi_v)}\right|
 \le \frac{(1+q_v^{-1/2})^2}{1-q_v^{-2}}<4.
 \tag{LT16}
```
There is no local pole or zero at this point for these
tempered factors. Combining with the actual WR normalization,
```math
 \boxed{\quad
 \|\mathcal Z_v^*(0)\|
       \le128(A_v+1)^2q_v^{(e_v-A_v)/2}.
 \quad}
 \tag{LT17}
```
This is a matrix estimate on the actual finite source space,
not a replacement by one spherical test vector.

## 6. What can and cannot be multiplied globally

Apply LT17 only at WR's finite set $`S_f`$ of bad places.
At all other places use the exact normalized spherical
identity $`\mathcal Z_v^*=1`$.
For any occurring finite-tempered block whose global central
value is finite, [WR10](critical-ternary-rallis-interface.md#4-the-finite-scale-and-the-exact-critical-matrix) consequently gives
```math
 \|\mathcal R_\pi\|
 \le
 \frac{|L_{\rm fin}(1/2,\pi\times\chi_W,\psi)|}
      {\zeta_{F,\mathrm{fin}}(2)}
 \prod_{v\in S_f}
       128(A_v+1)^2q_v^{(e_v-A_v)/2}.
 \tag{LT18}
```
If the global expression requires the continued interpretation,
that convention remains in force; LT18 is not used to separate
a pole from a canceling zero.

The crude regular-tree envelope at a good place begins with
$`1+O(q_v^{-1/2})`$. Its unrestricted Euler product is not
convergent. It cannot replace the global central value in LT18.
No bound for that central value, for the number or total depth
of bad places, or for the marked density $`\mathcal V_X`$ is
claimed here. The finite product is explicit and retains all
different, modulus and level costs.

The subsequent [orthogonal orbit-frame local system](orthogonal-orbit-local-system.md)
changes the geometric quotient while preserving the original scalar
probability norm. It therefore uses these same local matrices,
with a residual compact orbit rank and base component density;
it does not replace the actual source by a larger Schwartz family.

## Review status

The tensor researcher wrote and read the complete local proof,
checked the exact MC compression, WR normalization and HT
source scope, and read the specified Cowling--Haagerup--Howe
statement and operator criterion from the primary scan.
The coordinating and three-flow researchers each read the
complete actual draft, reopened its saved dependencies and
specified primary passages, and passed the mathematical and
source-normalization reviews. These reviews use the external
theorems at their stated scope; they do not claim an independent
proof audit of the complete source papers. No numerical test
or Lean verification is claimed.
The tensor and three-flow researchers also read the complete
saved proof and both navigation diffs and passed their final
reviews. The coordinating researcher checked whole-file
equivalence to the fully reviewed draft, read every integration
difference and both navigation diffs, and passed the final
saved-file review.
