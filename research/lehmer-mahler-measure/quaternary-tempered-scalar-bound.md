# Holomorphic source temperedness and a scalar rank-four local bound

**Reviewed research, 2026-12-01.** Retain the literal function
$`\Psi_+=\phi_E\otimes1_{2\widehat O_A}`$, $`A=F(\sqrt{-3})`$, and
its parallel-weight-two cuspidal source from the
[maximal-order auxiliary construction](maximal-order-auxiliary-source.md#2-physical-holomorphic-source-and-its-adjoint).
This proves finite temperedness of the actual $`SL_2`$ source blocks
and bounds their scalar evaluated local Rallis operators after
removing the common trace different. It does not give the same bound
on the original full cyclic coefficient operator, or any lower bound
for the [one-period inverse energy](one-period-inverse-energy.md#4-the-actual-norm-still-needed).
The [unitary-dilation refinement](dyadic-dilation-scalar-bound.md)
uses the matrix bound proved here to remove the entire dyadic
exponential factor from the scalar estimate below. It leaves
the global source and period vector unchanged.

## 1. A finite-order central extension, with the global-unit issue retained

Let $`F`$ be totally real and $`\pi`$ an irreducible cuspidal
representation of $`SL_2(\mathbb A_F)`$ with holomorphic discrete
series of lowest weight two at every real place. Its central
character $`\chi`$ on $`\mu_2(\mathbb A_F)`$ is continuous, has values
in $`\{+1,-1\}`$, and is trivial on $`\mu_2(F)`$.

Let $`C_F=\mathbb A_F^*/F^*`$. The image $`B`$ of
$`\mu_2(\mathbb A_F)`$ is compact, isomorphic to
$`\mu_2(\mathbb A_F)/\mu_2(F)`$, and has exponent two. The exact
idele-class structure used here is Voight, *Quaternion Algebras*,
v1.0.7u, Sections 27.5.13–14, printed 455, and the solenoid definition
recalled in Exercise 27.5, printed 463:

```math
 C_F^0\simeq\mathbb R\times\mathrm{Sol}^{d-1},\qquad
 \mathrm{Sol}=(\mathbb R\times\widehat{\mathbb Z})/\mathbb Z
 \quad\text{with diagonal }\mathbb Z.
 \tag{TS1}
```

The absence of complex places removes the $`\mathbb R/\mathbb Z`$
factors. The solenoid is torsion-free: if
$`n(r,z)=(m,m)`$ for an integer $`m`$, then
$`z=m/n\in\widehat{\mathbb Z}\cap\mathbb Q=\mathbb Z`$, so
$`n\mid m`$ and $`(r,z)`$ is itself diagonal. Thus $`C_F^0`$ is
torsion-free and $`B\cap C_F^0=1`$. By the same cited
structure/class-field assertion, $`C_F/C_F^0`$ is profinite.
Consequently $`B`$ injects as a compact, hence closed, subgroup of
that profinite quotient.

Choose an open subgroup $`U`$ of the profinite quotient with
$`U\cap B\subseteq\ker\chi`$; the subspace topology and continuity
of $`\chi`$ give such a subgroup. On the finite image $`BU/U`$,
$`\chi`$ is a character. A character of a subgroup of a finite
abelian group extends to the whole group: adjoin generators one at a
time and choose the required finite-order roots of their prescribed
powers. Extend to $`(C_F/C_F^0)/U`$ and pull back. We obtain

```math
 \text{a finite-order Hecke character }\omega\text{ of }C_F
 \text{ extending }\chi.
 \tag{TS2}
```

This uses more than abstract unitary character extension. The
positive real ideles lie in $`C_F^0`$ and are killed. The element
$`-1`$ at any single real place has $`\chi`$-value $`+1`$, since the
local weight is two, so $`\omega`$ is trivial on each entire real
multiplicative factor.

## 2. A source-matched GL2 lift and finite temperedness

Apply Labesse–Schwermer, *Central morphisms and Cuspidal automorphic
Representations*, arXiv:1812.03033v2 (23 April 2019), Theorem 5.2.2
and its proof, printed 11–12, with $`H=SL_2`$ and $`G=GL_2`$.
We need the chosen center, not only an unspecified extension. In
their notation,

```math
 Z_1=Z_G(\mathbb A_F)GL_2(F)\cap SL_2(\mathbb A_F)
       =\mu_2(\mathbb A_F)SL_2(F).
 \tag{TS3}
```

Indeed, for $`z\gamma\in Z_1`$, $`\det\gamma`$ is a square at
every place. The quadratic local-global principle makes
$`\det\gamma=b^2`$ in $`F`$; then $`\gamma=b\gamma_0`$ with
$`\gamma_0\in SL_2(F)`$, and $`zb\in\mu_2(\mathbb A_F)`$.
This is their Section 5.5 argument, printed 13–14, for $`n=2`$.
Thus the character $`\omega_1`$ in their proof is already determined
by $`\chi`$ and triviality on $`SL_2(F)`$. Their proof permits
choosing the extension $`\omega`$ from TS2 and constructs a cuspidal
$`GL_2`$ representation $`\Pi`$ with that central character containing
the actual $`\pi`$ on restriction. No conjugate packet member is
substituted for $`\pi`$.

At infinity $`\Pi`$ has holomorphic discrete-series weight two,
with trivial central character on each $`\mathbb R^*`$. It is
therefore a holomorphic Hilbert form with paritious weights at least
two and finite-order unitary central character. Blasius, *Hilbert
modular forms and the Ramanujan conjecture*, math/0511007v1,
Theorem 1 and Sections 2.1–2.2, proves finite temperedness at every
finite place for precisely this class. We use its unitary
normalization. Hence

```math
           \Pi_v\text{ and }\pi_v\text{ are tempered for every finite }v.
 \tag{TS4}
```

For the restriction assertion,
$`GL_2(F_v)/(Z(F_v)SL_2(F_v))`$ is finite and the central character
is unitary. Integrability of matrix coefficients modulo the
$`GL_2`$ center gives the same $`L^{2+\epsilon}`$ property on each
$`SL_2`$ constituent, modulo its finite center. No additional
$`SL_2`$ Ramanujan theorem is required. All automorphic multiplicities
in the original source remain.

This argument gives no conductor bound for the chosen lift and no
bound for a standard value at one. It does not silently bound the
lift's central conductor. Only TS4 is used below.

## 3. The rank-four matrix envelope

Use the [LT1–LT11 matrix and tree argument](tempered-ternary-local-matrix-bound.md#1-local-lattice-measure-and-compressed-weil-matrix)
with rank four instead of rank three. Let $`k`$ have ring $`O`$,
uniformizer $`\varpi`$, residue cardinality $`q`$ and an unramified
additive character $`\psi_0`$. Let $`L`$ be an integral quadratic
$`O`$-lattice of rank four, with polar-dual elementary exponents

```math
 0\le a_1\le a_2\le a_3\le a_4=A,\qquad
 S=a_1+a_2+a_3+a_4.
```

Give its coset indicators the self-dual additive measure, so their
squared norm is $`v_L=q^{-S/2}`$. For
$`a_j=\mathop{\rm diag}(\varpi^j,\varpi^{-j})`$, the exact
unnormalized compressed Weil matrix has norm

```math
 \|M_L(a_j)\|=q^{-S/2-2j+\frac12\sum_i\min(j,a_i)}.
 \tag{TS5}
```

This is the literal dilation and one-nonzero-entry-per-row
calculation of MC/LT; it does not require odd residue characteristic.
The coefficient module is stable under $`K=SL_2(O)`$, and compact
factors preserve this norm.

For a tempered unitary $`SL_2`$ representation, LT7–LT11's weak
containment, matrix amplification and regular-tree envelope bound
apply unchanged. On the $`j`$th Cartan cell its contribution is at most

```math
 (1+q^{-1})(2j+1)q^{-S/2-j+\frac12\sum_i\min(j,a_i)}.
```

The exponent has successive slopes $`1,\frac12,0,-\frac12,-1`$;
its maximum is $`-(a_3+a_4)/2`$ on $`a_2\le j\le a_3`$.
Beyond $`j>A`$ it is $`-j`$. The compact term is also at most
$`q^{-(a_3+a_4)/2}`$. Splitting at $`A`$, and using
$`\sum_{r\ge1}q^{-r}\le1`$ and
$`\sum_{r\ge1}rq^{-r}\le2`$, gives the bound

```math
 q^{-(a_3+a_4)/2}
 [1+(1+q^{-1})\{A(A+2)+(2A+1)+4\}]
 \le16(A+1)^2q^{-(a_3+a_4)/2}.
```

Normalize the embedding by $`v_L^{-1/2}`$. The full isometric local
convolution therefore satisfies

```math
               \|Z_L\|\le16(A+1)^2q^{(a_1+a_2)/2}.
 \tag{TS6}
```

Cartan truncations converge in operator norm by the same summable
tail; smooth matrix coefficients also converge absolutely. For
example, a tempered coefficient is $`L^3`$ and the rank-four tail
$`q^{-2j}`$ is $`L^{3/2}`$, since Cartan volume is $`O(q^{2j})`$.

The scalar kernel generated by any unit $`e`$ in this full coset
space is a compression of this matrix operator, so

```math
 \left\|\int_{SL_2(k)}\langle\omega(g)e,e\rangle
                       \overline\pi(g)\,dg\right\|
       \le16(A+1)^2q^{(a_1+a_2)/2}.
 \tag{TS7}
```

This bounds the evaluated operator of
[CW10](cyclic-riesz-energy-frame.md#4-the-relative-unimodular-common-different-local-factor)
and [OP11](one-period-inverse-energy.md#3-scalar-evaluation-and-the-inverse-identity).
It does not require that the original compact cyclic module equal
the full module.

## 4. The actual relative lattice after trace-character transport

At a finite place write the actual trace character as
$`\psi(x)=\psi_0(c^{-1}x)`$, with $`\psi_0`$ unramified. The
even-rank change-character identity in CW/SG expresses
$`\omega_\psi`$ through $`\omega_{\psi_0}`$ by conjugating
$`SL_2`$ by $`\mathop{\rm diag}(c^{-1},1)`$. Conjugation preserves
Haar measure and temperedness of $`\pi`$. Thus TS7 applies to the
original scalar operator after this variable change. No absolute
different exponent enters the following relative lattice.

At $`v\mid2`$ let $`e=v(2)`$. The literal CT binary factor is
constant on $`\mathfrak m_E=4O_E`$ if $`E`$ is unramified or split,
or on $`4\mathfrak P_E`$ if $`E`$ is ramified; see the
[literal local source](odd-twisted-km-period.md#2-an-intrinsic-finite-modulus-and-the-actual-schwartz-vector).
Choose

```math
                  L=\mathfrak m_E\perp2O_A.
 \tag{TS8}
```

This contains the literal function in its full coset span. The
auxiliary norm plane is unramified or split and polar-unimodular,
so its two elementary exponents after scaling by two are
$`2e,2e`$. In the unramified binary case they are $`4e,4e`$.
In the ramified binary case, choose a uniformizer $`\theta_E`$:
multiplication by it scales $`N_E`$ by $`N(\theta_E)`$, of
$`F`$-valuation one. If the polar exponents of $`O_E`$ are
$`b_1,b_2\ge0`$ with $`b_1+b_2=\delta_E`$, the binary exponents
are $`4e+1+b_1,4e+1+b_2`$. In all cases the two smallest total
exponents are exactly $`2e,2e`$, and $`A\le6e+2`$, since
$`\delta_E\le2e+1`$. Consequently

```math
       \|A_{v,\mathrm{raw}}\|\le16(6e+3)^2q^{2e}
       \qquad(v\mid2).
 \tag{TS9}
```

At an odd relatively $`E`$-ramified place,
$`\mathfrak m_E=\mathfrak P_E`$, so its binary exponents are
$`1,2`$ by tame quadratic ramification. The auxiliary maximal norm
plane has exponents $`0,0`$ except where $`A/F`$ ramifies, which
can occur only above three and has exponents $`0,1`$. Thus the two
smallest exponents are $`0,0`$ or $`0,1`$, and $`A\le2`$:

```math
 \|A_{v,\mathrm{raw}}\|\le144,
 \quad\text{or}\quad
 \|A_{v,\mathrm{raw}}\|\le144q^{1/2}
 \text{ in the simultaneous case}.
 \tag{TS10}
```

At an odd place with $`E`$ unramified but $`A`$ ramified, the
exponents are $`0,0,0,1`$ and TS7 gives $`64`$. Elsewhere the
literal vector is the self-dual relative-lattice indicator; use
the exact adapted spherical formula CW11, rather than TS7 at
infinitely many good places.

For multiplication below, cancel the bad-place normalizing factors
against the full Euler product in
[QA13](quaternary-km-norm-and-volume.md#5-the-unramified-finite-denominator)
first. This leaves the raw operators TS9–10 and the incomplete good
standard function. No estimate for a separately normalized singular
factor is used.

## 5. What can be multiplied and what remains

In a bounded-Mahler family, the number of places above two and three
is $`o_B(d)`$, and $`\log R_E=o_B(d)`$. The product of the
polynomial $`e+1`$ factors at dyadic places is
$`\exp(o_B(d))`$: Jensen gives
$`\sum\log(e+1)\le b_2\log(1+d/b_2)`$, since $`\sum e\le d`$.
The number of other relatively ramified places is $`o_B(d)`$,
bounded by $`\log R_E/\log2`$. The $`q^{1/2}`$ term in TS10
is charged to $`R_E^{1/2}`$. Also
$`\prod_{v\mid2}q^{2e}=4^d`$. The raw bad local scalar operators
therefore have product upper bound

```math
                         4^d\exp(o_B(d)).
 \tag{TS11}
```

Good factors retain their exact normalized spherical projections.
Let $`S`$ consist of the dyadic places and the relatively
$`E`$- or $`A`$-ramified places. After the exact QA cancellations,
the full scalar operator $`A`$ of OP11 obeys, blockwise,

```math
 \|A\|\le4^d\exp(o_B(d))
       \sup_\pi|L_{\mathrm{fin}}^S(1,\pi,\mathrm{std}\otimes\chi_W)|.
 \tag{TS12}
```

The convergent $`\zeta^S(2),L^S(2,\chi_W)`$ reciprocal is bounded
by $`\exp(o_B(d))`$. This is not a uniform estimate for the
displayed value. For nonzero global theta blocks,
[QA's actual GQT11.4(ii) application](quaternary-km-norm-and-volume.md#3-the-exact-rallis-range-and-character)
supplies holomorphy at one, with the same rational space and real
kernel and the new finite source. Zero theta blocks contribute
zero quadratic form and can be omitted from this upper bound.
No separate central-zero division is used, and all remaining
multiplicities are retained.

At places outside $`S`$, a nonzero evaluated block is spherical
for the adapted maximal compact by CW11. Its projective Satake
parameter is the projectivization of any TS3 lift. Thus the good
standard factors equal those of $`\mathop{\rm Ad}(\Pi)\otimes\chi_W`$.
One may rewrite TS12 using the complete adjoint value at additional
cost $`\exp(o_B(d))`$: the missing local inverse factors have
absolute value at most $`(1+q^{-1})^3`$, since the tempered
Weil–Deligne decomposition gives adjoint local inverse roots of
modulus at most one. This is an identity of incomplete Euler
products followed by continuation; it assumes no control of the
chosen central conductor. The
[relative projective conductor](relative-projective-conductor.md)
and [analytic comparison](adjoint-value-discriminant-damping.md)
make that continuation quantitative.

Most importantly, TS12 does not bound the original cyclic $`R_C`$
by the same expression. The evaluation congruence is $`A=ER_CE^*`$,
and the original compact Gram may contain common-different loss.
OP's inverse identity avoids that Gram but still needs a lower bound
for its specific scalar period-product vector $`z`$. Neither that
norm/overlap nor an actual near-one energy bound is proved here.
The target is along hypothetical Salem sequences tending to one
(or below one fixed sufficiently small ceiling), not a uniform
decaying-energy claim for arbitrary bounded-Mahler Salem families.

## Written-proof and source review

The author opened the actual [Labesse–Schwermer v2](https://arxiv.org/pdf/1812.03033v2)
Theorem 5.2.2 and proof plus Section 5.5 (printed 11–14),
[Blasius v1](https://arxiv.org/pdf/math/0511007v1) Theorem 1 and
Sections 2.1–2.2 (printed 1, 14–15), and
[Voight](https://math.dartmouth.edu/~jvoight/quat-book.pdf)'s stated
idele-class structure and exact solenoid definition (printed 455, 463).
This is a theorem/application audit, not a rereading of the entire
external papers. The LT matrix/tree proof, CT literal modulus, CW
change-character/scalar evaluation and QA local normalization were
also reopened.

The coordinating reviewer and an independent research reviewer
both read the complete TS1–TS12 draft and the actual cited primary
passages, and passed the proof at SHA-256
`04605a2293b3a419a1eca45a92ad8bf057801a32b3fab0b36bd00bdb458abc32`.
The author read the complete saved proof and verified the local links;
final saved-file review is pending. No numerical experiment or Lean
formalization is claimed.
