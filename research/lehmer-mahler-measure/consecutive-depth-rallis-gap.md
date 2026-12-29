# A scalar gap for odd-prime lattices with two consecutive Gram levels

The elementary-prime calculation extends to local lattices whose whole Gram matrix has Smith valuations in two consecutive integers. It does not cover every product of local fields: their Gram levels can be incompatible.

The conclusion is a gap of at least $`1/(6p)`$ above the exact kernel of the original cyclic Rallis block, independent of the common depth. It retains the original local Haar, the original normalized indicator, all automorphic multiplicities, and the original global determinant factor. The source construction applies in every saved positive reciprocal weight; the curve application is still Salem-only.

## 1. Statement and actual source spaces

Fix an odd prime $`p`$ and an even-rank integral local lattice $`(L,Q)`$, with bilinear form $`B=2Q`$, rank $`n=2d`$ and $`d\ge5`$. Let $`G=\mathrm{SL}_2(\mathbb Q_p)`$, $`K=\mathrm{SL}_2(\mathbb Z_p)`$, and give $`K`$ Haar mass one. Suppose that for some integer $`j\ge0`$ every Smith valuation of the Gram matrix of $`B`$ belongs to $`\{j,j+1\}`$. Put

```math
Q_0=p^{-j}Q,\qquad B_0=p^{-j}B.\tag{SG1}
```

Then $`(L,Q_0)`$ is integral and its discriminant module $`A_0=L_0^\vee/L`$ is killed by $`p`$. Write $`r=\dim_{\mathbb F_p}A_0`$, allowing $`0\le r\le n`$.

Use the [RC source conventions](rallis-good-rank-coercivity.md#2-local-operators-on-one-common-invariant-source-space), the standard additive character of conductor $`\mathbb Z_p`$ and the self-dual additive measure for the indicated bilinear form. For either form $`q`$ define the normalized scalar Schwartz coefficient

```math
\phi_q(g)=\frac{\langle\omega_q(g)1_L,1_L\rangle_q}{\mathrm{vol}_q(L)},
```

and its absolutely convergent convolution on the RC conjugate scalar source representation $`\overline R`$:

```math
\mathcal A_q(\overline R)=\int_G\phi_q(g)\overline R(g)\,dg.\tag{SG2}
```

The source here is the actual global cuspidal Hilbert representation, with all other finite coefficient/compact conditions and the real antiholomorphic weight retained. At $`p`$ it is not confined to one finite level before the convolution is formed. Every open-compact character space at $`p`$, after the unchanged other conditions, is finite-dimensional. These are the same spaces used in the [scalar Hecke reduction](scalar-hecke-rallis-form.md#1-evaluation-its-adjoint-and-the-actual-image); all multiplicities are retained.

Let $`C_q=\mathrm{span}\rho_q(K)e_0`$ be the compact cyclic coefficient module, and let $`\mathcal T_q^C`$ be the normalized compressed Rallis operator on the corresponding compact invariant tensors. SH identifies $`\mathcal A_q`$ with $`\mathcal E_q\mathcal T_q^C\mathcal E_q^*`$ on the actual evaluation image, and with zero on its orthogonal complement.

The conclusion is

```math
\mathcal T_Q^C\ge0,\qquad \mathrm{spec}(\mathcal T_Q^C)\subseteq\{0\}\cup[1/(6p),\infty).\tag{SG3}
```

A zero operator is allowed. This is not a fixed-vector injectivity assertion, and it is not a conclusion about the uncompressed higher-depth coefficient space.

## 2. Exact even-rank scaling

For $`c\in\mathbb Q_p^\times`$ put

```math
\tau_c(g)=\mathrm{diag}(c,1)g\,\mathrm{diag}(c,1)^{-1}.
```

This is an automorphism of $`\mathrm{SL}_2(\mathbb Q_p)`$. In even rank, the Schrödinger formulas give the exact identity

```math
\omega_{cQ}(g)=\omega_Q(\tau_c(g)).\tag{SG4}
```

as operators on the same space of Schwartz functions. We check the scalars.

Let $`\gamma(Q)`$ denote the Weil index in the Fourier formula and let $`\chi_Q(a)=(((-1)^d\det B),a)_p`$ be the dilation character. Diagonalizing $`Q`$ and applying the normalized one-dimensional Weil-index identities gives

```math
\frac{\gamma(cQ)}{\gamma(Q)}=\chi_Q(c),\qquad\chi_{cQ}=\chi_Q.\tag{SG5}
```

Indeed the ratio is $`\gamma(c)^n(c,\det Q)_p`$. Since $`\gamma(c)^2=(-1,c)_p`$ and $`n=2d`$, this equals $`((-1)^d\det Q,c)_p`$; $`\det Q`$ and $`\det B`$ differ by the square $`2^n`$. The character has values in $`\{1,-1\}`$.

For $`n(b)`$, the two sides of SG4 multiply by $`\psi(cbQ(x))`$. For $`m(a)=\mathrm{diag}(a,a^{-1})`$, both use $`\chi_Q(a)|a|^df(ax)`$. For the Fourier generator $`w`$, $`\tau_c(w)=m(c)w`$. The self-dual measure changes by

```math
d\mu_{cQ}=|c|^d\,d\mu_Q,
```

and SG5 makes the Fourier constants match:

```math
\gamma(cQ)^{-1}|c|^d=\chi_Q(c)\gamma(Q)^{-1}|c|^d.
```

These generators establish SG4. Either consistent choice of $`w`$ versus $`-w`$ gives the same conclusion.

The primary source actually read for these conventions is Stephen S. Kudla, Notes on the Local Theta Correspondence (1996), [the primary PDF](https://www.math.utoronto.ca/skudla/castle.pdf):
I.4 Lemmas 4.1--4.2, printed pp17--18; II.3 Corollary 3.3, printed p36; II.4, printed pp38--39; and II.6 Corollary 6.1, printed p40. The last corollary identifies quadratic-form scaling with additive-character scaling. SG4 additionally records the explicit rank-one outer automorphism and checks it on the displayed generators. No odd-rank metaplectic assertion is made.

The unitary identification $`L^2(d\mu_{cQ})\to L^2(d\mu_Q)`$ is multiplication by $`|c|^{d/2}`$. It sends $`\mathrm{vol}_{cQ}(L)^{-1/2}1_L`$ to $`\mathrm{vol}_Q(L)^{-1/2}1_L`$. Therefore SG4 gives an identity of normalized scalar coefficients, without an extra power of $`p`$:

```math
\phi_{cQ}(g)=\phi_Q(\tau_c(g)).\tag{SG6}
```

The automorphism $`\tau_c`$ preserves the Haar on $`G`$: its action on the Lie algebra has eigenvalues $`1,c,c^{-1}`$, whose product is one. Equivalently $`K`$ and $`\tau_c(K)`$ have equal Haar volume by comparing their equal-index intersection. Changing variable in SG2 now gives

```math
\mathcal A_Q(\overline R)=\mathcal A_{cQ}(\overline R\circ\tau_c).\tag{SG7}
```

For SG1 use $`c=p^{-j}`$. The representation $`\overline R_c=\overline R\circ\tau_c`$ is unitary on the same Hilbert space. Its invariants under an open compact $`J`$ are the original invariants under $`\tau_c(J)`$, hence are still finite-dimensional with all other conditions fixed. This is a local unitary twist, not an assertion that a new global automorphic representation or a new global lattice has been constructed.

Both sides of SG7 are operators on that same ambient Hilbert space. Their compact/evaluation images need not be identified a priori; equality of the operators identifies their actual nonzero spectral data.

## 3. The elementary evaluation Gram, including ranks zero, one and two

Work now with an arbitrary elementary lattice of rank $`n=2d\ge10`$, and any unitary scalar representation with the finite-dimensional compact-character spaces just specified. Let $`r`$ be its discriminant dimension. The actual evaluation map $`\mathcal E_0`$ is injective on its cyclic tensor source, has norm at most one, and has image $`\mathcal V_C`$. Thus it is invertible onto $`\mathcal V_C`$, even when $`\mathcal V_C`$ is a proper subspace of the full compact-character space.

For $`r=0`$ the coefficient module and its cyclic module are trivial. Evaluation is unitary on the $`K`$-invariant scalar space:

```math
\mathcal E_0\mathcal E_0^*=I.\tag{SG8a}
```

For $`r>0`$ put $`I=K_0(p)`$, $`\epsilon(a)=\left(\frac ap\right)^r`$, and let $`\mathcal V`$ be the $`(I,\epsilon)`$-space of the conjugate scalar representation. Put

```math
h_1=P_I\overline R_c(w)P_I,\qquad\rho_0(w)e_0=\gamma p^{-r/2}\sum_xe_x,\qquad b=\gamma p^{1-r/2}.
```

Here $`P_I`$ is the probability character average. The compact evaluation Gram is exactly

```math
\mathcal E_0\mathcal E_0^*=\frac{I+b h_1}{p+1}\quad\text{on }\mathcal V,\tag{SG8b}
```

with zero on $`\mathcal V_C^\perp`$. This formula remains valid when $`I+b h_1`$ is singular.

For completeness, $`\mathcal E_0^*v=P_K(v\otimes e_0)`$, so $`\mathcal E_0\mathcal E_0^*`$ is the compact scalar coefficient convolution. In $`K=I\sqcup IwI`$, the first cell has measure $`1/(p+1)`$, the second $`p/(p+1)`$. The scalar coefficient on $`w`$ is $`\gamma p^{-r/2}`$, and its two $`I`$-characters match the character projections on the source. The two contributions are precisely SG8b. This derivation does not assume that the cyclic module is the whole finite induced representation.

The normalized Hecke relations from EP4 give:

- if $`r`$ is even, $`h_1`$ has possible eigenvalues $`1,-1/p`$;
- if $`r`$ is odd, $`h_1`$ has possible eigenvalues $`+\zeta/\sqrt p,-\zeta/\sqrt p`$, where $`\zeta^2=\epsilon(-1)`$, and $`\gamma^2=\epsilon(-1)`$.

Consequently the nonzero eigenvalues of SG8 are:

- $`r=1`$: $`2/(p+1)`$, since $`b h_1`$ has possible eigenvalues $`+1,-1`$;
- $`r=2`$, split quadratic module: $`2/(p+1)`$ and $`(p-1)/(p(p+1))`$;
- $`r=2`$, anisotropic quadratic module: $`1/p`$;
- $`r\ge3`$: all eigenvalues lie in $`[(1-p^{-1})/(p+1),(1+p^{-1})/(p+1)]`$.

In dimension two the finite Gauss sign is $`\gamma=+1`$ for the split plane and $`-1`$ for the anisotropic plane, giving the two asserted cases. In dimension one only the surviving half of the quadratic induced module occurs; no missing half is retained in $`\mathcal V_C`$. The actual occurring eigenspaces may be zero, and a central-character mismatch makes the entire space zero.

In every nonzero case, therefore,

```math
\lambda_{\min}(\mathcal E_0\mathcal E_0^*|_{\mathcal V_C})\ge\frac{p-1}{p(p+1)}\ge\frac1{2p}.\tag{SG9}
```

For $`r=0`$ the stronger SG8a applies. This is an estimate on every source multiplicity, obtained from the exact compact Gram rather than a count of coefficient dimensions.

## 4. Elementary scalar positivity and its gap

For $`r\ge3`$, the [local elementary-prime calculation](elementary-prime-rallis-gap.md#6-middle-spectrum-and-a-uniform-nonzero-gap) applies to the cyclic source for $`\overline R_c`$. It uses the two normalized Iwahori relations, the exact reduced-word tail and the explicitly self-adjoint constant-rank homotopy. Its argument is local and holds for the present unitary twist with finite-dimensional compact-character spaces; it does not require this scaled lattice to occur as a global trace lattice. Thus

```math
\mathcal T_0^C\ge0,\qquad\mathrm{spec}(\mathcal T_0^C)\subseteq\{0\}\cup[1/3,\infty).\tag{SG10a}
```

For $`r\le2`$, the unimodular Gram rank is $`n-r\ge8`$. The [RC compact-cell identity and good-rank tail bound](rallis-good-rank-coercivity.md#3-the-entire-good-rank-product-is-uniformly-coercive) are valid on any matching cyclic tensor source. They give

```math
\|\mathcal T_0^C-I\|\le\frac1{p(p-1)}\le\frac16,\qquad\mathcal T_0^C\ge\frac56 I.\tag{SG10b}
```

The scalar operator is $`\mathcal A_0=\mathcal E_0\mathcal T_0^C\mathcal E_0^*`$ on $`\mathcal V_C`$ and zero on $`\mathcal V_C^\perp`$. A congruence by an invertible map multiplies the smallest nonzero singular value by at least the square of that map's smallest singular value. Applying SG9 to SG10 gives, in every case,

```math
\mathcal A_0\ge0,\qquad\mathrm{spec}(\mathcal A_0)\subseteq\{0\}\cup[1/(6p),\infty).\tag{SG11}
```

For $`r=0`$ the stronger bound $`5/6`$ is available. This proof neither asserts positivity from the positive-definiteness of a Schwartz matrix coefficient on an arbitrary nonamenable group nor assumes fixed-vector nonvanishing. Positivity comes from the explicit elementary calculation or the compact-cell perturbation bound.

## 5. Transfer back to the original consecutive-depth source

SG7 with $`c=p^{-j}`$ says that the original scalar convolution $`\mathcal A_Q`$ has exactly the operator in SG11. Thus it has the same positivity and nonzero gap on the ambient source.

For the original higher-depth lattice, let $`\mathcal E_Q`$ be its cyclic evaluation map and $`\mathcal V_Q`$ its actual image. The [SH5--SH7 congruence](scalar-hecke-rallis-form.md#3-congruence-and-the-direction-of-the-gap-comparison) gives

```math
\begin{aligned}
 \mathcal A_Q&=\mathcal E_Q\mathcal T_Q^C\mathcal E_Q^*\quad\text{on }\mathcal V_Q,
 \\ \mathcal T_Q^C&=\mathcal E_Q^{-1}\mathcal A_Q(\mathcal E_Q^*)^{-1},
 \\ \sigma_{\min}^+(\mathcal T_Q^C)&\ge\|\mathcal E_Q\|^{-2}\sigma_{\min}^+(\mathcal A_Q|_{\mathcal V_Q}).
\end{aligned}
```

Since $`\|\mathcal E_Q\|\le1`$, this proves SG3. No inverse lower bound for the original higher-depth evaluation Gram is needed. The original kernel is retained exactly by congruence. The statement is not that the elementary and original evaluation maps are equal.

The use of scaling in this proof does not rescale the global theta problem. In particular it leaves the original factor $`D^{-1/2}`$, the classical factor two, the original source level and the actual curve operator $`U`$ in RC/KS unchanged.

## 6. Which trace lattices satisfy the condition

For the maximal trace lattice use the exact bilinear convention

```math
B(x,y)=\mathrm{Tr}_{E/\mathbb Q}(x\iota(y)).
```

Let $`K/\mathbb Q_p`$ be a local field factor, with ramification index $`e`$, residue degree $`f`$ and different exponent $`\delta`$. On a factor fixed by $`\iota`$, composing one input with $`\iota`$ preserves the lattice and its Smith invariants. The trace discriminant module is isomorphic as a $`\mathbb Z_p\text{-module}`$ to

```math
\mathfrak D_K^{-1}/\mathcal O_K\simeq\mathcal O_K/\pi^\delta\mathcal O_K.
```

Write $`\delta=je+r_0`$, $`0\le r_0<e`$. Its elementary exponents, including zero exponents in the full rank $`ef`$ Gram matrix, are

```math
\underbrace{j,\ldots,j}_{f(e-r_0)\text{ times}},\qquad\underbrace{j+1,\ldots,j+1}_{fr_0\text{ times}}.\tag{SG12}
```

One way to see this exactly is
$`|A[p^a]|=p^{f\min(ea,\delta)}`$; successive differences determine the Smith multiplicities. If $`\iota`$ exchanges two isomorphic field factors, their trace pairing is off diagonal, but composition by the lattice permutation $`\iota`$ does not change the Smith invariants. The same two exponents occur twice.

Hence a single local field, or a single exchanged pair, satisfies SG1. A product of several local fields also satisfies it whenever the union of all their Gram valuations is contained in one pair $`\{j,j+1\}`$; having the same $`\lfloor\delta_i/e_i\rfloor`$ is a sufficient condition.

This is a real restriction. Different field factors can have different floors $`\delta_i/e_i`$, and their union need not lie in two consecutive integers. Scaling one entire quadratic space then cannot make its discriminant elementary. Neither SG3 nor SG12 proves a gap at those genuinely mixed-depth primes. Dyadic primes are excluded throughout.

## 7. Product cost and the remaining budget

In the [CS common cyclic source](cyclic-theta-coefficient-source.md#3-the-exact-compressed-rallis-factorization), let $`\mathcal J`$ be the subset of RC bad odd primes satisfying the consecutive-level hypothesis. Its factors are now positive and have gaps at least $`1/(6p)`$, with exact kernels. They commute with the other prime factors. On the orthogonal complement of the kernel of their product, that product is invertible; the remaining joint factor is positive there by the exact global Rallis identity.

If $`\kappa_{\mathrm{rem}}`$ denotes its smallest positive eigenvalue on that retained space, the joint bad gap obeys

```math
\kappa_{\mathrm{bad}}^C\ge\left(\prod_{p\in\mathcal J}(6p)^{-1}\right)\kappa_{\mathrm{rem}}.\tag{SG13}
```

The zero-space case is read vacuously; no injectivity is inferred. With $`R`$ the RC bad radical and $`b`$ its number of prime divisors,

```math
\prod_{p\in\mathcal J}6p\le6^bR\le R^{1+\log_2 6},\qquad R\le n^{10/3}M(P)^6.\tag{SG14}
```

Thus this extension costs only a polynomial in $`n`$ and $`M(P)`$, independent of the common local depths. At elementary bad primes the sharper saved $`1/3`$ estimate may be kept instead.

The [mixed-depth continuation](mixed-depth-rallis-gap.md) gives a gap
of $`1/(20p^{a_{\max}-a_{\min}})`$ when the two extreme Jordan
layers have ranks at least eight and three, in either order.
Other mixed-depth odd blocks, the dyadic block, the global determinant
cost and the source-restricted curve norm remain. The coefficient-level
scaling argument proves no period estimate and no Mahler gap.

## Written-proof review

The author read the cited Kudla pages and reread the saved EP compact-cell/evaluation/tail calculation, RC good-rank estimate and the complete SH congruence. The two-cell derivation in SG8 deliberately includes the rank-one and anisotropic rank-two kernels, and SG7 is an equality on the same unitary Hilbert space, not a transfer to an unspecified global automorphic representation. The coordinating and five-flow researchers independently read the complete actual SG1--SG14 proof and the stated Kudla passages, and reopened the EP/RC/SH dependencies. Both mathematical and source reviews passed. They checked the outer-automorphism direction, exact Haar and indicator normalization, small-rank kernels, unitary source twist, gap comparison and product-field restriction. Both independent reviewers then read the entire saved proof and all three navigation changes; both final saved-file reviews passed. No numerical tests, formal verification, fixed-vector injectivity, genuinely mixed-depth gap or period bound is claimed.
