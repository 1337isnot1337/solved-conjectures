# The exact auxiliary source has a uniform ambient mean bound

**Partial research (2026-11-30).** The original
[exact auxiliary source](positive-auxiliary-theta-contraction.md#5-the-adjoint-source-and-exact-cartan-observable)
has an explicit ambient scalar-mean bound in every positive-weight
reciprocal signature of degree at least ten. The proof retains
the same possibly indefinite auxiliary $`a=2-s`$ and the
pointwise identity for the original Cartan observable.

Together with the [centered norm estimate](centered-noncuspidal-theta-lift.md),
this bounds the entire ambient Haar norm, including the source's
noncuspidal modular component. It does not bound restriction
to the smaller marked arithmetic subgroup or its Cartan period.

## 1. The source and the positive auxiliary norm

Use the saved AC, SD and CK conventions. The original trace
lattice has rank $`2d`$, signature $`(p_E,q_E)`$,
$`k_E=d-q_E\ge1`$ and $`d\ge5`$.
The auxiliary lattice has rank $`d`$, negative index
$`q_A`$, weight $`k_A=d/2-q_A`$ and physical Euclidean
lattice $`\Lambda`$. Set $`m=d/2`$ and
$`C=E\perp A`$. Thus

```math
 q_C=q_E+q_A,\qquad k_C=k_E+k_A,\qquad
                         q_C+k_C=3d/2.
```

The [physical auxiliary minimum](all-signature-axis-theta-transfer.md#1-the-auxiliary-lattice-and-exact-tensor-factorization)
is $`|\ell|^2\ge d`$ for $`\ell\ne0`$, and
$`c_A=\sqrt{D_F|N_{F/\mathbb Q}(a)|}\ge1`$.
Define

```math
 \begin{aligned}
 p(\tau)&=v^{k_A}\|\Theta_A(\tau)\|^2,
 &p_0(v)&=c_A\theta_\Lambda(1/v),
 \\ \theta_\Lambda(t)&=\sum_{\ell\in\Lambda}e^{-\pi t|\ell|^2},
 &\delta_d(v)&=\theta_\Lambda(v)-1.
 \end{aligned}
```

The [positive norm identity](positive-auxiliary-theta-contraction.md#2-a-positive-identity-throughout-the-upper-half-plane)
and the shifted-Gaussian maximum imply

```math
 \begin{aligned}
 p&\ge p_0\ge c_A,
 &0\le p-p_0&\le p_0\delta_d(v),
 \\ \left|\frac1p-\frac1{p_0}\right|
   &\le\frac{\delta_d(v)}p.
 \end{aligned}
 \tag{AM1}
```

The [annular packing estimate](auxiliary-sobolev-contraction.md#1-the-retained-zero-row-of-the-positive-identity)
gives, for $`v\ge1`$,

```math
 \delta_d(v)\le2(5e^{-\pi v})^d,\qquad
                         \rho=25e^{-2\pi}\lt1.
 \tag{AM2}
```

For an $`O(A_E)`$-invariant holomorphic cusp source $`f`$,
the exact source is

```math
 \mathcal J_Af
 =\frac{v^{-k_A}f\otimes\Theta_A}{\|\Theta_A\|^2}
 =\frac{f\otimes\Theta_A}{p}.
 \tag{AM3}
```

It is rapidly decreasing with every fixed modular derivative,
by the [source Sobolev bound](auxiliary-sobolev-contraction.md#5-the-exact-source-extension-on-modular-sobolev-spaces),
and has norm at most $`c_A^{-1/2}\|f\|`$.
Use the finite source-fixing level from AC and CK, retaining
the marked torus and its integral norm-one units.
The source is not asserted automorphically cuspidal.
Its geometric theta lift restricts to $`\mathcal B_Ef`$
on the $`E`$ subspace pointwise by AC12, with the same
Cartan probability period.

## 2. The Eisenstein mean and two elementary contributions

Let
$`\mathcal E_C(\tau)=\int_{Y_C}\Theta_C(\tau,Z)\,dm(Z)`$,
with probability Haar. The
[coefficient-one mean](centered-noncuspidal-theta-lift.md#2-the-closed-orbit-is-the-product-of-the-means)
holds on every component and covered source level, in either
rank parity:

```math
 \mathcal E_C=
 \sum_{\Gamma_\infty\backslash SL_2(\mathbb Z)}
               (v^{q_C/2}e_0)|_{k_C,\rho_C}\gamma.
```

Use the compatible metaplectic interpretation in odd rank.
The term with primitive bottom row $`(c,j)`$ has norm
$`v^{q_C/2}|c\tau+j|^{-3d/2}`$.
The [elementary Eisenstein estimate](positive-source-restricted-mean.md#3-a-normalized-vector-eisenstein-envelope),
with exponent $`3d/2\ge5`$, therefore gives

```math
 \begin{aligned}
 \|\mathcal E_C\|
       &\le5v^{q_C/2}&&(\tau\in\mathcal F_0),
 \\ \|\mathcal E_C-v^{q_C/2}e_0\|
       &\le4v^{q_C/2+1-3d/2}&&(\tau\in\mathcal F_1),
 \end{aligned}
 \tag{AM4}
```

where $`\mathcal F_0=\{\tau\in\mathcal F:v\le1\}`$ and
$`\mathcal F_1=\{|u|\le1/2,\ v\ge1\}`$.

Write

```math
 b_C(\mathcal J_Af)
 =\int_{\mathcal F}\langle\mathcal E_C,\mathcal J_Af\rangle
                         v^{k_C}\,\frac{du\,dv}{v^2}.
```

Hermitian products are linear in the first slot.
Fubini and absolute convergence follow from the polynomial
Eisenstein envelope and rapid source decay.
Cauchy--Schwarz against the single $`E`$ Petersson norm
bounds the compact contribution and cusp Eisenstein remainder
by $`(J_0+J_1)\|f\|`$, with

```math
 J_0^2\le\frac{25}{c_A(3d/2-1)},\qquad
 J_1^2\le\frac{16}{c_A(3d/2-1)}.
 \tag{AM5}
```

Indeed the squared functional majorant is
$`\|\mathcal E_C\|^2v^{k_C}p^{-1}\,du\,dv/v^2`$.
On $`\mathcal F_0`$, extend the height integral to
$`(0,1)`$, using width at most one. The exponent is
$`3d/2-2`$. On $`\mathcal F_1`$, the remainder exponent
is $`-3d/2`$, whose integral is $`1/(3d/2-1)`$.
No finite-vector dimension enters.

## 3. Cancelling the zero physical auxiliary vector

The zero coset component of the possibly indefinite auxiliary
theta is

```math
 \begin{aligned}
 \Theta_{A,0}(\tau)&=v^{q_A/2}(1+R_A(\tau)),
 \\ R_A(\tau)&=\sum_{\ell\in\Lambda\setminus\{0\}}
        e^{2\pi iuQ_A(\ell)-2\pi v|\ell|^2}.
 \end{aligned}
```

Thus $`|R_A|\le\delta_d(2v)\le\delta_d(v)`$ for
$`v\ge1`$. The $`C`$ seed contributes

```math
 \int_{\mathcal F_1}\overline{f_0(\tau)}
       v^{q_C/2+k_C+q_A/2}
       \frac{1+\overline{R_A(\tau)}}{p(\tau)}
                         \,\frac{du\,dv}{v^2}.
```

Here $`q_C/2+k_C+q_A/2=k_E+q_E/2+m`$.
Replace the last fraction by $`1/p_0`$.
That entire part vanishes: $`p_0`$ and the powers of $`v`$
are independent of $`u`$, whereas $`f_0`$ has only
strictly positive integer Fourier indices.
This uses neither auxiliary holomorphy nor a sign restriction
on $`Q_A`$.

The remaining factor satisfies

```math
 \left|\frac{1+\overline{R_A}}p-\frac1{p_0}\right|
 \le\frac{\delta_d(v)+\delta_d(2v)}p
 \le\frac{2\delta_d(v)}{c_A}.
 \tag{AM6}
```

Cauchy--Schwarz against $`\|f\|_E`$ bounds the seed error
by $`J_2\|f\|_E`$, where

```math
 \begin{aligned}
 J_2^2
 &\le\frac4{c_A^2}
       \int_1^\infty\delta_d(v)^2v^{q_E+2m+k_E-2}\,dv
 \\ &\le
 \frac{16c_A^{-2}\rho^d}{(2\pi-2)d+2}.
 \end{aligned}
 \tag{AM7}
```

The first exponent is $`2d-2`$. Apply AM2 and
$`\log v\le v-1`$ to integrate
$`v^{2d-2}e^{-2\pi dv}`$; the denominator is
$`2\pi d-(2d-2)=(2\pi-2)d+2`$.

## 4. The mean and the complete ambient norm

Since $`3d/2-1\ge d`$, $`(2\pi-2)d+2>4d`$,
$`\rho<1`$ and $`c_A\ge1`$, AM5 and AM7 imply

```math
 \boxed{\displaystyle
 |b_C(\mathcal J_Af)|
 \le(J_0+J_1+J_2)\|f\|
 \le\frac{11}{\sqrt{c_Ad}}\|f\|.}
 \tag{AM8}
```

The constant is uniform in degree, reciprocal signature,
field, discriminant module and finite source level. The source
and exact period observable are the original AC ones.
No projected holomorphic replacement is used.

Put $`\Delta_C=|\det B_C|`$, $`N=3d`$, and

```math
 K_N=\frac{2^{4-N/2}\pi C_0}{N/2-2},\qquad
 a_N=\frac2N+\frac{\log5}{(N-7)\log2},\qquad
 C_0=\frac{\zeta(2)\zeta(3)}{\zeta(6)}.
```

By orthogonality of the actual scalar mean to the centered
lift, and [CK4](centered-noncuspidal-theta-lift.md#4-explicit-constant-and-component-scope),

```math
 \boxed{\displaystyle
 \|\mathcal B_C\mathcal J_Af\|_{L^2(Y_C)}^2
 \le c_A^{-1}
    \left(K_{3d}\Delta_C^{-1/2+a_{3d}}+\frac{121}{d}\right)
                             \|f\|_E^2.}
 \tag{AM9}
```

This controls the entire ambient norm, including the source's
noncuspidal modular component. Restriction to the marked
subgroup remains singular; AM9 gives no uniform Cartan-period
bound or Mahler gap. The finite source-level index is not
bounded, and an auxiliary-scaling argument cannot transfer
the ambient gain silently to that restriction.

## Written-proof review

The coordinating researcher wrote AM1--AM9. The Mahler and
three-flow researchers independently read the complete actual
proof and the saved AC, SD, CK and PM dependencies. Both
mathematical reviews passed. They checked the exact source,
coefficient-one mean in both rank parities, indefinite auxiliary
seed cancellation, every exponent and constant, and the
probability-mean orthogonal decomposition. The coordinating
and three-flow researchers then read the complete saved proof,
all three navigation diffs and local anchors; both final
reviews passed. No new external theorem, numerical test or
Lean verification is claimed.
