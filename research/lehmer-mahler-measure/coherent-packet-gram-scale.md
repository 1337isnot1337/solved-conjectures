# The coherent packet Gram saves the packet cardinality

This note proves two-sided bounds for every nonzero eigenvalue of the
geometric packet Gram operator in the exact Salem-curve setting. For
primitive length at most one tenth, the operator has scale
$`V_{\rm all}/(h_TL_*)`$, while its full positive spectral trace has
scale $`V_{\rm all}/L_*`$. The proof constructs a right inverse with
zero mean on every marked curve. It does not bound the operator
compressed to the special theta-source image or extend the curve
statement to other reciprocal signatures.

Use the actual finite fixer and scalar full maximal-compact invariant
space from the [toric interface](toric-packet-central-value-gram.md#1-exact-group-packet-and-probability-conventions).
Let $`Y`$ be the full marked compact curve union, with physical area
$`V=V_{\rm all}`$ and probability measure $`dA/V`$, as in the
[full-volume disintegration](anisotropic-ternary-doubling.md#5-the-retained-marked-finite-volume).
Write
```math
 h=|C_T|,\qquad 0\lt L=L_*\le\frac1{10},\qquad
 I=C_T/(c\sim c^{-1}),\qquad q=|I|.
```
For packet vectors use
```math
 \|y\|_{\rm pkt}^2=\frac1h\sum_{c\in C_T}|y_c|^2.
```
Let $`\mathcal E`$ be the $`q`$-dimensional subspace
$`y_c=y_{c^{-1}}`$. The packet period map
$`\mathcal P:G\mapsto(\mu_c(G))_c`$ takes values in
$`\mathcal E`$ by the
[exact inversion fibers](torus-packet-curve-axes.md#3-the-exact-unoriented-axis-fibers).
The probability $`H^1`$ norm is
```math
 \|G\|_1^2=\frac1V\int_Y
             \bigl(|G|^2+|\nabla G|^2\bigr)\,dA.
```

## 1. A right inverse with zero mean on each curve

Choose once and for all a real even function
$`\phi\in C_c^\infty((-1,1))`$ such that
```math
 \phi(0)=1,\qquad
 \int_{-1}^1\phi(r)\cosh r\,dr=0.
```
For existence, take an even central bump equal to one at zero and
subtract a multiple of an even nonzero nonnegative bump supported
away from zero. Choose the multiple to cancel the displayed integral.
Define the absolute positive constant
```math
 C_\phi=\int_{-1}^1
       \bigl(|\phi(r)|^2+|\phi'(r)|^2\bigr)\cosh r\,dr.
 \tag{PGS1}
```

For $`i\in I`$, the cyclic Fermi tube has metric
$`dr^2+\cosh^2r\,ds^2`$, with $`s`$ modulo $`L`$.
Its map to the actual embedded orbifold tube has degree $`e_i`$,
and its packet multiplicity is $`m_i`$. The saved
[multiplicity identity](torus-packet-curve-axes.md#4-the-packet-trace-inequality-with-exact-multiplicities)
is $`m_ie_i=2`$. The distinct actual tubes are disjoint by the
[short-axis tube theorem](ternary-area-and-period-trace.md#5-a-short-axis-tube-at-the-actual-marked-level).

For $`y\in\mathcal E`$, put $`G_y(s,r)=y_i\phi(r)`$ on the
$`i`$th tube and zero elsewhere. This is a smooth scalar function.
Evenness makes it invariant under any reversal
$`(s,r)\mapsto(-s,-r)`$; compact support in the transverse direction
makes extension by zero smooth.

The full-primary-compact reflection from the toric interface is
$`m_{-1}`$ on the field summand and the identity on the auxiliary
line. Its finite component lies in $`K_T`$ and commutes with every
packet representative $`a_c`$. Thus it preserves each packet tube
and acts there as $`(s,r)\mapsto(s,-r)`$. The even bump is invariant
under this reflection as well. Consequently $`G_y`$ belongs to the
specified full maximal-compact scalar subspace. Its period is $`y_i`$
on the $`i`$th axis, so
```math
 \mathcal P G_y=y.
 \tag{PGS2}
```

The integral of $`G_y`$ is zero on each tube, hence zero on every
connected component of $`Y`$. The function belongs to the
positive-Laplacian subspace. In the
[compact quaternionic decomposition](toric-packet-central-value-gram.md#2-the-one-dimensional-block-has-norm-at-most-two),
this lies in the cuspidal block: one-dimensional automorphic
characters are locally constant on each connected curve, and every
spherical cuspidal primary component has positive Laplace
eigenvalue. No averaging over component volumes or equality of those
volumes is assumed.

Since $`G_y`$ has no $`s`$ derivative, its exact norm is
```math
 \begin{aligned}
 \|G_y\|_1^2
 &=\frac{LC_\phi}{V}\sum_{i\in I}\frac{|y_i|^2}{e_i}
 \\ &=\frac{hLC_\phi}{2V}\|y\|_{\rm pkt}^2.
 \end{aligned}
 \tag{PGS3}
```
Thus $`\mathcal J:y\mapsto G_y`$ is a right inverse to the
restriction of $`\mathcal P`$ to the cuspidal $`H^1`$ space,
with squared norm exactly $`hLC_\phi/(2V)`$.

## 2. Every nonzero Gram eigenvalue

Let $`\mathcal P_1`$ denote this cuspidal $`H^1`$-to-packet map,
and form $`\mathcal B=\mathcal P_1\mathcal P_1^*`$ on
$`\mathcal E`$, using the Hilbert adjoint for the specified norms.
The [packet trace inequality](torus-packet-curve-axes.md#4-the-packet-trace-inequality-with-exact-multiplicities),
extended by density and with the full volume $`V`$, gives
```math
 \|\mathcal P_1\|^2\le\frac{2V}{hL}.
```
For $`y\in\mathcal E`$, PGS2 and Cauchy--Schwarz give
```math
 \begin{aligned}
 \|y\|_{\rm pkt}^2
 &=\langle\mathcal J y,\mathcal P_1^*y\rangle_1
 \\ &\le\sqrt{\frac{hLC_\phi}{2V}}\,
          \|y\|_{\rm pkt}\|\mathcal P_1^*y\|_1.
 \end{aligned}
```
Therefore, in quadratic-form order,
```math
 \frac{2V}{hLC_\phi}I_{\mathcal E}
 \ \le\ \mathcal B
 \ \le\ \frac{2V}{hL}I_{\mathcal E}.
 \tag{PGS4}
```

In particular $`\mathcal B`$ has rank $`q`$. Its nonzero
eigenvalues are those of the
[weighted coherent Gram operator](toric-packet-central-value-gram.md#6-the-coherent-gram-condition)
$`W^{-1/2}\mathcal K W^{-1/2}`$, with
$`W=1+\Delta`$ on the scalar cuspidal spectrum. The orthogonal
complement of $`\mathcal E`$ is its exact packet-side kernel.
The singular-value identification uses the probability
orthonormal eigenbasis scaled by $`(1+\lambda)^{-1/2}`$.

The nonnegative trace $`\mathscr S_{1+\lambda}`$ in TW12 is finite
here, since $`\mathcal P_1`$ is bounded and its target is finite
dimensional. Taking the trace yields
```math
 \frac{2qV}{hLC_\phi}
 \le\mathscr S_{1+\lambda}
 \le\frac{2qV}{hL}.
 \tag{PGS5}
```
Its largest eigenvalue is bounded instead by PGS4. Since
$`h/2\le q\le h`$, the full positive spectral trace has scale
$`V/L`$, whereas the coherent operator has scale $`V/(hL)`$,
up to absolute constants. More precisely,
```math
 \frac q{C_\phi}\le
 \frac{\mathop{\rm tr}(\mathcal B)}{\|\mathcal B\|}
 \le q.
```
This proves the packet-cardinality loss in the trace estimate;
it does not assume cancellation of automorphic cross terms.

## 3. Consequence for the period estimate

The relevant improvement over the trace route is to retain the
coherent Gram operator, or to compress it to the actual theta-source
image. In the short-length range the full cuspidal $`H^1`$ operator
already satisfies PGS4. A bound better than its scale requires
additional information about that source image, a different
weighted norm, or arithmetic control of the actual ratio
$`V_{\rm all}/(h_TL_*)`$.

Combining the packet geometry with the doubling identity still gives
the same unconditional geometric upper bound. The right inverse
adds the complete Gram rank and eigenvalue-scale statement,
quantifying the loss from replacing coherent periods by TW12's
positive trace. The
[finite test-vector estimate](finite-toric-vector-bound.md#11-combining-all-finite-places)
remains valid for a spectral estimate on the source image.
Quotient masses, actual level and the special source coefficient
norm remain part of that global calculation. No
source-specific packet restriction bound is asserted here.

A [fractional Sobolev continuation](fractional-packet-trace.md)
now proves a coherent spectral-cutoff bound with constant
$`3V_{\rm all}T/(h_TL_*)`$. Dyadic summation permits every
curve Sobolev order strictly greater than one half, retaining
the same actual area and packet factor. This weakens the
required source regularity; it does not bound that source norm.

## Written-proof review

The author wrote the complete PGS1--PGS5 derivation. The Mahler and
five-flow researchers independently read the actual scratch and
passed the proof, including the full-primary-compact reflection,
componentwise zero means, and the distinction between the trace
and coherent operator. The packet-axis, orbifold-tube, toric
spectral and volume dependencies were actually reopened.

The coordinating and five-flow researchers then read the complete
saved proof and both navigation changes. Both passed the final
mathematical and navigation review on the saved files.
No numerical tests or Lean verification are claimed.
