# Fixed-order Sobolev control of the auxiliary source extension

**Partial research (2026-11-30).** The
[exact auxiliary extension](positive-auxiliary-theta-contraction.md#5-the-adjoint-source-and-exact-cartan-observable)
has a modular Sobolev bound at every fixed derivative order:
the covolume gain is retained and the additional degree cost
is polynomial. The constants depend on the derivative order.
This controls the specified modular source, not its geometric
theta lift or Cartan restriction.

## 1. The retained zero row of the positive identity

Use the [all-signature auxiliary lattice](positive-auxiliary-theta-contraction.md#1-the-auxiliary-trace-lattice-in-arbitrary-signature),
with $`d=[F:\mathbb Q]\ge2`$,
$`v_0=\sqrt3/2`$, $`k_A=d/2-q_A`$ and
$`c_A=\sqrt{D_F|N_{F/\mathbb Q}(a)|}`$.
Write

```math
 \theta_\Lambda(t)=\sum_{\ell\in\Lambda}e^{-\pi t|\ell|^2},
 \qquad W(\tau)=v^{k_A/2}\Theta_A(\tau).
```

Thus each component of $`W`$ is
$`v^{d/4}\sum_xe^{2\pi iuQ_A(x)-2\pi v|x|^2}`$.
It has unitary modular weight $`k_A`$, so
$`p(\tau)=\|W(\tau)\|^2`$ is invariant.
Keeping every term with $`\ell=0`$ in
[AC3](positive-auxiliary-theta-contraction.md#2-a-positive-identity-throughout-the-upper-half-plane)
gives

```math
 \begin{aligned}
 p(u+iv)&\ge c_A\theta_\Lambda(1/v),
 \\ p(iv)&=c_A\theta_\Lambda(v)\theta_\Lambda(1/v),
 \\ \frac{p(iv)}{ p(u+iv)}&\le\theta_\Lambda(v).
 \end{aligned}
 \tag{SD1}
```

Taking absolute values in the original theta Gram sum also
gives $`p(u+iv)\le p(iv)`$. The loss from oscillation is
therefore controlled by the integral lattice, independently of
the discriminant-module dimension.

The [auxiliary minimum](all-signature-axis-theta-transfer.md#1-the-auxiliary-lattice-and-exact-tensor-factorization)
is $`|\ell|^2\ge d`$ for $`\ell\ne0`$.
Packing balls of radius $`\sqrt d/2`$ bounds the number of
vectors in $`j\sqrt d\le|\ell|<(j+1)\sqrt d`$ by
$`(2j+3)^d`$. For $`v\ge v_0`$, put

```math
 b=5e^{-\pi v_0},\qquad r=\frac{7}{5}e^{-3\pi v_0}.
```

Both are less than $`1/2`$, and successive annular estimates
have ratio at most $`r^d`$. Hence

```math
 1\le\theta_\Lambda(v)
       \le1+\frac{b^d}{1-r^d}\le\frac{4}{3}.
 \tag{SD2}
```

SD1--SD2 hold for every real $`u`$ and $`v\ge v_0`$.

## 2. Gaussian moments without a lattice-dependent constant

For a rank-$`N`$ Euclidean lattice $`M`$, set
$`H_M(v)=\sum_{z\in M}e^{-2\pi v|z|^2}`$.
Poisson summation and monotonicity of the positive dual theta
sum imply

```math
 H_M(tv)\le t^{-N/2}H_M(v)\qquad(0\lt t\le1).
 \tag{SD3}
```

For $`N=2d`$, choose $`t=1-1/[2(d+1)]`$.
Let $`\mathbb E`$ use the probability weights
$`e^{-2\pi v|z|^2}/H_M(v)`$, and put $`E=|z|^2`$.
Then

```math
 \mathbb E e^{\pi vE/(d+1)}\le t^{-d}\le e^{1/2},
 \qquad
 \mathbb E(vE)^r
       \le e^{1/2}r!\left(\frac{d+1}{\pi}\right)^r.
 \tag{SD4}
```

The second inequality uses
$`x^r\le r!b^{-r}e^{bx}`$ with $`b=\pi/(d+1)`$.
It follows that
$`\mathbb E(d+vE)^r\le C_rd^r`$ for each fixed $`r`$,
where $`C_r`$ depends only on $`r`$.

## 3. Fixed coordinate derivatives of the full vector

Write $`X=v\partial_u`$ and $`Y=v\partial_v`$.
For any ordered word $`D`$ of length $`m`$ in $`X,Y`$,
the $`x`$-term of $`DW`$ is

```math
 v^{d/4}P_D(d,vQ_A(x),v|x|^2)
                    e^{2\pi iuQ_A(x)-2\pi v|x|^2},
 \qquad
 |P_D|\le C_m(d+v|x|^2)^m.
```

This follows inductively: $`X`$ multiplies by
$`2\pi ivQ_A(x)`$; $`Y`$ differentiates the polynomial,
contributes $`d/4`$ and multiplies by $`-2\pi v|x|^2`$.
Use $`|Q_A(x)|\le|x|^2`$.

Expand $`\|DW\|^2`$ and take absolute values termwise.
By AC2, pairs in one discriminant coset are parametrized
bijectively by $`\ell=x-y\in\Lambda`$ and
$`z=(x+y)/2\in\Lambda_B^\vee`$. Their energy is

```math
 E=|x|^2+|y|^2=|\ell|^2/2+2|z|^2.
```

This is the Euclidean squared norm on the rank-$`2d`$ lattice
$`M=(\Lambda/\sqrt2)\perp(\sqrt2\Lambda_B^\vee)`$.
Its derivative Gram sum is bounded by

```math
 C_mv^{d/2}\sum_{\ell,z}(d+vE)^{2m}e^{-2\pi vE}
             \le C'_md^{2m}p(iv).
```

SD1--SD2 therefore prove the pointwise bound

```math
 \|DW(\tau)\|\le C_md^m\|W(\tau)\|
                  \qquad(v\ge v_0).
 \tag{SD5}
```

All termwise derivatives converge absolutely locally on
$`\mathbb H`$. The constants do not depend on $`q_A`$,
$`F`$, $`a`$ or the finite Weil dimension.

## 4. Derivatives of the inverse retain the covolume gain

Put $`Z=W/p`$. Differentiating $`p=\langle W,W\rangle`$
and using SD5 gives $`|Dp|\le C_md^mp`$.
The reciprocal rule and induction give
$`|D(p^{-1})|\le C_md^mp^{-1}`$. Thus

```math
 \|DZ\|\le \frac{C_md^m}{\|W\|}
             \le C_md^mc_A^{-1/2}.
 \tag{SD6}
```

For the identity word, $`m=0`$, the constant is one.

For invariant modular derivatives use unitary weights and

```math
 \mathcal D_k^+=iv\partial_u+v\partial_v+k/2,\qquad
 \mathcal D_k^-=-iv\partial_u+v\partial_v-k/2.
```

These shift the weight by $`+2`$ and $`-2`$.
A length-$`m`$ composition expands into $`X,Y`$ words
with polynomial weight coefficients. Since $`|k_A|\le d/2`$
and intermediate shifts are at most $`2m`$, SD6 holds for
these covariant words too, with constants depending only on
$`m`$. Fundamental-domain edges contribute no additional
constant.

## 5. The exact source extension on modular Sobolev spaces

For a weight-$`k_E`$ source $`f`$, set
$`F=v^{k_E/2}f`$. The unitary representative of the
[exact extension AC10](positive-auxiliary-theta-contraction.md#5-the-adjoint-source-and-exact-cartan-observable)
is

```math
 v^{k_C/2}\mathcal J_Af=F\otimes Z.
 \tag{SD7}
```

The covariant derivatives obey the weight-additive product rule.
Define $`\|f\|_{H^m_k}`$ by summing the squared $`L^2`$
norms of all covariant words of length at most $`m`$ on
the unitary representative, over the standard modular domain,
and then taking the square root. The finite Weil vectors use
their ordinary Hilbert norm. Leibniz and SD6 yield

```math
 \|\mathcal J_Af\|_{H^m_{k_C}}
 \le C_mc_A^{-1/2}
       \sum_{j=0}^m d^{m-j}\|f\|_{H^j_{k_E}}.
 \tag{SD8}
```

The statement holds for smooth sources with the displayed
finite norms and extends by completion. There is no
discriminant-module or packet-cardinality factor. The same
bound holds for finite-character Hilbert sums. At $`m=0`$
it recovers AC11 with exact constant one.

For a holomorphic cusp source with $`1\le k_E\le d`$,
$`\mathcal D^-F=0`$. Integration by parts gives
$`(\mathcal D_k^+)^*=-\mathcal D^-_{k+2}`$.
The raising commutator then gives

```math
 \|(\mathcal D^+)^rF\|^2=r!(k_E)_r\|F\|^2.
```

On the normalized raising ladder, the one-step coefficients
are $`\sqrt{(r+1)(k_E+r)}`$ and
$`\sqrt{r(k_E+r-1)}`$. For words of fixed length $`j`$,
we have $`r\le j`$, so these coefficients are at most
$`C_j\sqrt d`$. Consequently
$`\|f\|_{H^j}\le C_jd^{j/2}\|f\|_2`$, and SD8 gives

```math
 \boxed{\displaystyle
 \|\mathcal J_Af\|_{H^m_{k_C}}
 \le C_md^m(D_F|N_{F/\mathbb Q}(a)|)^{-1/4}
                                      \|f\|_{L^2_{k_E}}.}
 \tag{SD9}
```

This covers the nonzero holomorphic
[GN/AN coefficient sources](all-signature-theta-norm.md).
It is a fixed-order estimate: no bound for $`C_m`$ uniform
in a growing order $`m=m(d)`$ is asserted. Including vertical
compact derivatives costs at most $`C_md^m`$ and preserves
the final SD9 estimate.

The result controls modular derivatives of the exact transferred
source. It does not establish automorphic cuspidality, bound
the geometric theta lift, control its restriction to the
ternary family, or bound the finite-level index. A dynamics
theorem with derivative order growing in degree requires
additional control of $`C_m`$.

## Written-proof review

On 2026-11-30 the Mahler and three-flow researchers independently
read the coordinating researcher's complete SD1--SD9 scratch.
Both actual-file mathematical reviews passed. They checked the
retained positive row, rank-$`2d`$ Gaussian moments, ordered
derivative words, inverse norm, covariant product rule and
holomorphic raising ladder, including the fixed-order limitation.
The argument uses the saved AC/AG conventions and elementary
Poisson summation and integration by parts.
The coordinating and three-flow researchers then read the complete
saved proof, both navigation diffs and every local anchor; both
final actual-file reviews passed.
No numerical tests or Lean verification are claimed.
