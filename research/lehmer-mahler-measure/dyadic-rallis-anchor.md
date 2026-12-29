# An even unimodular dyadic Rallis anchor

A unimodular dyadic Jordan layer of rank at least nine contains an even unimodular rank-eight summand. Its normalized Weil coefficient gives a two-sided comparison between the original scalar Rallis operator and an exact compact Gram, with constants $`1/2`$ and $`3/2`$. Every maximal trace lattice of even rank at least 66 has such a layer at the dyadic prime.

This reduces the problem to an exact compact operator. The [integral compact-gap theorem](dyadic-integral-compact-gap.md), its [genuine extension](genuine-dyadic-compact-gap.md) and the [odd-indicator continuation](complete-dyadic-rallis-gap.md) now control that operator in every maximal trace lattice of even rank at least 66. The original determinant cost and curve-source norm remain. This note complements the [odd-prime result](mixed-compact-frame-gap.md), without importing its finite-field or compact-type formulas at two.

## 1. Extracting an even rank-eight summand

Let $`U`$ be a unimodular symmetric bilinear $`\mathbb Z_2`$-lattice of rank $`r`$. Here even means $`B(x,x)\in2\mathbb Z_2`$, so $`Q(x)=B(x,x)/2`$ is integral. We prove

```math
r\ge9\quad\Longrightarrow\quad
U\text{ has an even unimodular orthogonal summand of rank eight}.
\tag{DA1}
```

Split off unit-norm lines while a unit-norm vector remains. Such a vector $`v`$ spans an orthogonal direct summand, by subtracting $`B(x,v)/B(v,v)`$ times $`v`$. The remaining lattice stays unimodular. When no such vector remains, the residual lattice is even. Thus $`U`$ is an orthogonal sum of odd unit lines and an even unimodular lattice $`E`$.

An even unimodular lattice splits into even unimodular planes. Modulo two its form is nondegenerate alternating. Choose $`u,v`$ with $`B(u,v)`$ odd. Their Gram matrix has even diagonal and odd off-diagonal, hence odd determinant. Its integral inverse splits off the plane; repeat in the even unimodular complement.

Three orthogonal odd unit lines with basis $`e_1,e_2,e_3`$ and norms $`u_1,u_2,u_3`$ contain the plane

```math
\begin{aligned}
 v&=e_1+e_2,\qquad w=e_2+e_3,
 \\ \mathrm{Gram}(v,w)&=
 \begin{pmatrix}u_1+u_2&u_2\\u_2&u_2+u_3\end{pmatrix}.
\end{aligned}
```

This plane is even and unimodular. Its complement in the three lines is a unimodular line, hence odd. Replacing three odd lines by the plane and its complement reduces their number by two. Continue until one or two odd lines remain, or none if there were none initially.

The even unimodular part has rank at least $`r-2`$. If $`r`$ is odd, the number of odd lines is odd, because $`E`$ has even rank. Exactly one odd line then remains, and the even part has rank $`r-1`$. Thus $`r\ge9`$ always gives an even part of rank at least eight. Extract four of its unimodular planes, proving DA1 without a dyadic classification table.

## 2. The compact-fixed indicator and exact comparison

For even unimodular $`W`$ of rank eight, use self-dual measure for $`B`$. Then $`W=W^\vee`$ and $`\mathrm{vol}(W)=1`$, so its unit indicator is $`f_W=1_W`$.

The even-rank Weil representation descends to $`\mathrm{SL}_2(\mathbb Q_2)`$. Every $`n(t)`$, $`t\in\mathbb Z_2`$, fixes $`f_W`$ because $`Q(W)`$ is integral. Choose

```math
w=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
n(1)=\begin{pmatrix}1&1\\0&1\end{pmatrix}.
```

Fourier transformation sends the self-dual indicator to itself, so $`\omega(w)f_W=cf_W`$ for a unit scalar $`c`$. The exact group relation $`(wn(1))^3=w^2`$ gives $`c^3=c^2`$, hence $`c=1`$. Integral upper unipotents and $`w`$ generate $`K=\mathrm{SL}_2(\mathbb Z_2)`$. Thus $`f_W`$ is $`K`$-fixed; no unproved Weil-index sign is assigned.

For $`a_j=\mathrm{diag}(2^j,2^{-j})`$, the [normalized dilation coefficient and Cartan volume](finite-weil-operator-bound.md#1-local-setup-and-an-exact-compression) are

```math
\phi_W(a_j)=\chi_W(2)^j2^{-4j},\qquad
\mathrm{vol}(Ka_jK)=\frac32\,2^{2j}\quad(j\ge1).
```

The compact cell has volume one and

```math
\int_{G\setminus K}|\phi_W(g)|\,dg
 =\frac32\sum_{j\ge1}2^{-2j}=\frac12.
\tag{DA2}
```

For any unitary representation $`\pi`$ of $`G=\mathrm{SL}_2(\mathbb Q_2)`$, put

```math
\mathcal A_W(\pi)=\int_G\phi_W(g)\pi(g)\,dg,\qquad
P_K=\int_K\pi(k)\,dk.
```

DA2 gives absolute convergence. Bi-invariance gives $`\mathcal A_W=P_K\mathcal A_WP_K`$; inversion gives self-adjointness. The compact cell is exactly $`P_K`$, and the remaining operator has norm at most $`1/2`$. Therefore

```math
\frac12P_K\le\mathcal A_W(\pi)\le\frac32P_K.
\tag{DA3}
```

This is a Cartan-tail comparison on every unitary source, not an inference from positive-definiteness on a nonamenable group.

## 3. Any dyadic layer of rank at least nine

Let $`Q`$ have even rank, with a Jordan summand $`2^jU`$ of rank at least nine, where $`U`$ is unimodular and may be odd. The needed Jordan splitting is elementary: choose a Gram entry of minimum valuation. After scaling, split a unit diagonal line if one exists; otherwise a two-by-two block with unit off-diagonal and even diagonal has unit determinant. Orthogonal elimination is integral at that valuation. Repeat to obtain the layers.

Scale the full quadratic form by $`c=2^{-j}`$. The [SG even-rank identity](consecutive-depth-rallis-gap.md#2-exact-even-rank-scaling), with its Haar and normalized-indicator cancellation, uses general Weil generators and Hilbert symbols, rather than the odd-prime finite-field argument. It holds over $`\mathbb Q_2`$ as well. DA1 extracts an even unimodular $`W`$ of rank eight. Its full complement $`Z`$ has even rank, although its lattice can be nonintegral.

Self-dual measures factor. Let $`f_Z=\mathrm{vol}(L_Z)^{-1/2}1_{L_Z}`$ be the normalized indicator and $`Jv=v\otimes f_Z`$. Apply DA3 to $`R_c\otimes\omega_Z`$, where $`R_c=R\circ\tau_c`$ is the exact SG unitary twist. As in [MD6](mixed-depth-rallis-gap.md#2-a-rank-eight-comparison-on-any-unitary-representation),

```math
\begin{aligned}
 \mathcal A_{cQ}(R_c)
   &=J^*\mathcal A_W(R_c\otimes\omega_Z)J,
 \\ \frac12\mathcal G_Z
   &\le\mathcal A_{cQ}(R_c)\le\frac32\mathcal G_Z,
 \\ \mathcal G_Z&=J^*P_KJ,\qquad
 \ker\mathcal A_{cQ}(R_c)=\ker\mathcal G_Z.
\end{aligned}\tag{DA4}
```

Both noncompact Weil factors have even rank. The compact orbit of $`f_Z`$ is finite-dimensional by local constancy, regardless of integrality. The [complete dyadic frame proof](complete-dyadic-rallis-gap.md#4-every-dyadic-anchor-complement-has-this-form) supplies a positive gap for this exact $`\mathcal G_Z`$, including genuinely metaplectic partial Fourier factors and the odd unimodular indicators.

SG scaling and [SH inverse congruence](scalar-hecke-rallis-form.md#3-congruence-and-the-direction-of-the-gap-comparison) transfer that compact gap, with factor $`1/2`$, to the original normalized cyclic factor above its exact kernel. There is no lattice replacement, determinant change, injectivity assertion or global realization of the twist.

## 4. The trace-lattice range and the remaining compact estimate

For a maximal trace lattice of rank $`n`$, [the different bound](elementary-prime-rallis-gap.md#7-trace-lattice-arithmetic-and-the-unresolved-depth) also applies at two:

```math
a_2\le1+\lfloor\log_2 n\rfloor.
```

Its integral Gram valuations lie between zero and $`a_2`$, so there are at most $`2+\lfloor\log_2n\rfloor`$ layers. A rank-nine layer exists if
$`n>8(2+\lfloor\log_2n\rfloor)`$.
This holds for every even $`n\ge66`$: for $`66\le n<128`$ the right side is 64, and at powers $`2^k`$ with $`k\ge7`$, $`2^k>8(k+2)`$, preserved by induction.

Thus DA4 applies to every maximal trace lattice of even rank at least 66. The [quadratic-fiber lemma](dyadic-quadratic-fiber-bound.md), [deep-type identities](dyadic-deep-compact-types.md) and [low-type continuation](dyadic-integral-compact-gap.md) first establish a gap for honest integral zero-vector frames. The [completed cover and odd-indicator argument](complete-dyadic-rallis-gap.md#5-maximal-trace-lattices-in-even-rank-at-least-66) proves a bound $`C_2n^{-32768}`$ for the original dyadic cyclic factor, with explicit absolute $`C_2>0`$ and exact kernels retained. The global determinant factor and period estimate are separate.

## Written-proof review

The coordinating and three-flow researchers independently read and passed the complete actual DA1--DA4 proof. They checked the odd-line extraction, rank-nine parity, exact compact phase and Cartan constant, normalized comparison, general even-rank scaling, and rank-66 consequence. The three-flow reviewer also read the actual general-field Kudla generator passages used by SG and reopened the saved SG/SH dependencies. No finite compact-gap theorem is imported.

The coordinating and three-flow researchers also independently read and passed the complete saved proof and its navigation changes. Exact saved-file hashes and local dependency targets were checked. No numerical test, formal verification or global period bound is claimed.
