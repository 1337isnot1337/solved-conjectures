# A scalar Hecke form for the cyclic fixed-coset source

Evaluation at the zero coset converts the [cyclic fixed-coefficient Rallis operator](cyclic-theta-coefficient-source.md) to an exact scalar Hecke form on its actual finite-level automorphic image. A positive gap for this scalar form transfers to the cyclic operator without an inverse evaluation-Gram loss.

The full angular kernel and all source multiplicities remain. The [completed local estimates](complete-dyadic-rallis-gap.md) use this exact form to control every finite cyclic factor of maximal trace lattices in even rank at least 66. This reduction itself imports no positivity on arbitrary unitary representations. The local construction covers the saved positive reciprocal weights; the separate curve application remains Salem-only.

## 1. Evaluation, its adjoint and the actual image

Fix a prime $`p`$ and use [RC's conjugate-source convention](rallis-good-rank-coercivity.md#2-local-operators-on-one-common-invariant-source-space). Let $`E=\mathbb C[A_p]`$, let $`e=e_0`$ have norm one, and put $`C=\mathop{\mathrm{span}}\rho(K)e`$, with orthogonal coefficient projection $`P_C`$. The finite Weil line satisfies $`\rho(i)e=\chi(i)e`$ for $`i\in I=K_0(N_p)`$, where $`|\chi|=1`$.

Retain the other finite source conditions and real antiholomorphic weight. Let

```math
\mathcal H_C=(\overline{\mathcal H_{\mathrm{cusp}}}\otimes C)^K,\qquad \mathcal V=\{v:\overline R(i)v=\overline{\chi(i)}v\ (i\in I)\}.
```

These include the unchanged coefficient factors at the other primes. The actual global weight and level make the relevant spaces finite-dimensional. Define

```math
\mathcal E:\mathcal H_C\longrightarrow\mathcal V,\qquad \mathcal E(w)=(I\otimes e^*)w.\tag{SH1}
```

The character $`\overline\chi`$ in $`\mathcal V`$ is necessary: on the $`e`$ coordinate, diagonal $`K`$-invariance says $`\chi(i)\overline R(i)\mathcal E(w)=\mathcal E(w)`$.

Evaluation is a contraction. It is injective: the corresponding $`K`$-intertwiner $`F:C\to\mathcal H_{\mathrm{cusp}}`$ vanishes on $`e`$ when $`\mathcal E(w)=0`$, then on $`\rho(K)e`$ and hence on all $`C`$. Let $`\mathcal V_C=\mathop{\mathrm{im}}\mathcal E`$. This may be a proper subspace of $`\mathcal V`$; no surjectivity onto the entire $`I`$-character space is asserted.

With first-slot-linear Hilbert products, the adjoint is exactly

```math
\mathcal E^*v=P_K(v\otimes e).\tag{SH2}
```

where $`P_K`$ is the probability compact average. Its range lies in $`\mathcal H_C`$ because the coefficient vectors in that average all lie in $`C`$. The identity follows by pairing against a $`K`$-invariant tensor. Thus $`\mathcal E:\mathcal H_C\to\mathcal V_C`$ is a Hilbert-space isomorphism with norm at most one, but no lower singular-value estimate has been used.

## 2. Exact scalar convolution, including the compact cell

Let $`m(g)`$ be [MC's normalized finite compression](finite-weil-operator-bound.md#1-local-setup-and-an-exact-compression), and define

```math
\begin{aligned}
 \mathcal T_C&=\int_G\overline R(g)\otimes P_Cm(g)P_C\,dg\quad\text{on }\mathcal H_C,
 \\ \phi_L(g)&=\langle m(g)e,e\rangle=\frac{\langle\omega(g)1_L,1_L\rangle}{\mathrm{vol}(L)}.
\end{aligned}\tag{SH3}
```

Haar has $`\mathrm{vol}(K)=1`$. The scalar kernel is integrable because $`|\phi_L(g)|\le\|m(g)\|`$ and MC5 is finite. It satisfies

```math
\phi_L(i_1gi_2)=\chi(i_1)\chi(i_2)\phi_L(g).
```

Hence the scalar operator

```math
\mathcal A_L=\int_G\phi_L(g)\overline R(g)\,dg\tag{SH4}
```

maps into $`\mathcal V`$ and has the matching right projection. Inversion of Haar and $`\phi_L(g^{-1})=\overline{\phi_L(g)}`$ make it self-adjoint.

The exact identity is

```math
\mathcal E\mathcal T_C\mathcal E^*=\mathcal A_L\quad\text{on }\mathcal V.\tag{SH5}
```

Indeed compact covariance gives $`\mathcal T_CP_K=\mathcal T_C`$. Therefore

```math
\begin{aligned}
 \mathcal E\mathcal T_C\mathcal E^*v&=(I\otimes e^*)\mathcal T_CP_K(v\otimes e)
 \\ &=(I\otimes e^*)\mathcal T_C(v\otimes e)
 \\ &=\int_G\overline R(g)v\,\langle P_Cm(g)P_Ce,e\rangle\,dg
 \\ &=\mathcal A_Lv.
\end{aligned}
```

The integral can be interchanged with the compact average by its operator-norm absolute convergence. The normalized compact cell is exactly $`\mathcal E\mathcal E^*`$ on $`\mathcal V`$. In particular $`\mathcal A_L`$ is zero on $`\mathcal V_C^\perp`$ and has image in $`\mathcal V_C`$. No quotient-measure or discriminant scalar is missing.

This reduction uses the full $`I`$-biequivariant kernel. Although

```math
\phi_L(\mathop{\mathrm{diag}}(p^j,p^{-j}))=\chi_V(p)^jp^{-dj},
```

its angular values generally depend on the lattice. Replacing $`\phi_L`$ by a $`K`$-radial spherical kernel would change SH5.

## 3. Congruence and the direction of the gap comparison

On $`\mathcal V_C`$, SH5 is a congruence by the invertible map $`\mathcal E`$:

```math
\mathcal T_C=\mathcal E^{-1}\mathcal A_L(\mathcal E^*)^{-1}.\tag{SH6}
```

Thus local positivity is equivalent on these two actual spaces, and their ranks agree. Their kernels are carried by $`\mathcal E^*`$:
```math
\ker(\mathcal A_L|_{\mathcal V_C})=(\mathcal E^*)^{-1}(\ker\mathcal T_C).
```
This is not the assertion that $`\mathcal E`$ itself maps one kernel to the other.

For any finite-dimensional operator $`A`$ and invertible $`L,R`$,

```math
\sigma_{\min}^+(LAR)\ge\sigma_{\min}(L)\sigma_{\min}^+(A)\sigma_{\min}(R).
```

Consequently

```math
\sigma_{\min}^+(\mathcal T_C)\ge\|\mathcal E\|^{-2}\sigma_{\min}^+(\mathcal A_L|_{\mathcal V_C})\ge\sigma_{\min}^+(\mathcal A_L|_{\mathcal V_C}).\tag{SH7}
```

If the corresponding operators are positive, these are their gaps above their exact kernels. An inverse evaluation-Gram bound is therefore not needed in this direction. SH7 supplies no lower bound for the scalar Hecke form itself.

## 4. The full finite bad block

For a finite set $`\mathcal B`$ of bad primes, evaluate at $`e_0`$ in every bad coefficient factor, using the [CS source restriction](cyclic-theta-coefficient-source.md#3-the-exact-compressed-rallis-factorization). Let $`\mathcal E_{\mathcal B}`$ be that tensor-coordinate evaluation from the CS common cyclic source into the scalar source with all $`I_p`$ characters retained, leaving the other coefficient factors unchanged. Its norm is at most one and it is injective by cyclicity at all those primes.

Different-prime factors commute. Moving the evaluation and its adjoint past the other prime's operators gives

```math
\mathcal E_{\mathcal B}\left(\prod_{p\in\mathcal B}\mathcal T_p^C\right)\mathcal E_{\mathcal B}^*=\prod_{p\in\mathcal B}\mathcal A_{L,p}.\tag{SH8}
```

on the actual evaluation image, with zero extension to its orthogonal complement. The same conclusion follows by the product integral and the probability compact average at every prime. This does not use same-prime projection/convolution commutation.

The joint block on the left is positive by the exact RC/CS global Rallis identity, after retaining the positive invertible good product. Hence the joint scalar operator on the right is positive on this actual global source. No assertion is made that an arbitrary local scalar factor is positive on every unitary representation.

The nonzero gap comparison SH7 applies to SH8. The [completed odd-prime and dyadic proofs](complete-dyadic-rallis-gap.md#6-an-explicit-global-lower-norm-on-the-cyclic-source) now give the positive product gap on this actual evaluation image in maximal-trace even rank at least 66. They retain every automorphic multiplicity; the [CS9 dimension bound](cyclic-theta-coefficient-source.md#4-the-entire-bad-coefficient-dimension-is-subexponential) still counts only the compact coefficient modules. The [determinant factor in RC16](rallis-good-rank-coercivity.md#7-exact-relevance-and-the-remaining-lower-bound-problem) and the separate [curve-source operator in KS7](minimal-theta-source.md#5-the-exact-quotient-estimate-is-a-generalized-eigenvalue) remain.

The [consecutive-depth continuation](consecutive-depth-rallis-gap.md)
uses this exact scalar form to prove a gap of $`1/(6p)`$ when an
odd-prime Gram matrix has all valuations in two consecutive levels.
Its local unitary twist retains the original kernel, level and
determinant factor. Products of local fields with incompatible levels
and dyadic factors remain outside that result.

## Written-proof review

The coordinating and five-flow researchers independently read the complete actual SH1--SH8 proof and its CS/RC/MC dependencies. Both mathematical reviews passed. Their checks included the conjugate character, evaluation adjoint, compact cell, actual image and zero extension, kernel transport by the adjoint, nonzero singular-value inequality and product identity. No new external spectral or nonvanishing theorem is used.

Both independent reviewers then read the complete saved proof and its navigation changes; both final saved-file reviews passed. No numerical tests, formal verification or quantitative positive-gap bound are claimed.
