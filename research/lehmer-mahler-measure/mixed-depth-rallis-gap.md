# A mixed-depth scalar gap from two extreme Jordan layers

An odd-prime lattice may have genuinely mixed Gram levels and still admit an explicit gap for its original cyclic Rallis operator. It suffices that one extreme Jordan layer have rank at least eight and the opposite extreme have rank at least three. The gap is at least $`1/(20p^{a_{\max}-a_{\min}})`$, with every intermediate layer unrestricted.

The proof retains exact kernels, all automorphic multiplicities, the original local normalization and the global determinant factor. It applies to every saved positive reciprocal weight. The separate curve application remains Salem-only, and no curve-source bound or Mahler gap is proved.

## 1. Statement and conventions

Fix an odd prime $`p`$ and an integral nondegenerate quadratic lattice $`(L,Q)`$ of even rank $`n=2d\ge10`$, with $`B=2Q`$. Let $`a_{\min},a_{\max}`$ be the smallest and largest Smith valuations of $`B`$. Write $`A=a_{\max}-a_{\min}\ge1`$, and let $`r_{\min},r_{\max}`$ be the multiplicities of these extremes. Assume either

```math
\begin{aligned}
 r_{\min}\ge8,\quad r_{\max}\ge3,
 \\ \text{or}\qquad r_{\max}\ge8,\quad r_{\min}\ge3.
\end{aligned}\tag{MD1}
```

Intermediate Jordan layers are unrestricted. In particular, the valuations need not lie in two consecutive levels. The hypotheses themselves require enough rank for the two disjoint extreme layers.

Use $`G=\mathrm{SL}_2(\mathbb Q_p)`$, $`K=\mathrm{SL}_2(\mathbb Z_p)`$, Haar with $`\mathrm{vol}(K)=1`$, and the additive character $`\psi`$ of conductor $`\mathbb Z_p`$. For each indicated form $`q`$ and its self-dual additive measure, put

```math
\begin{aligned}
 f_{q,L}&=\mathrm{vol}_q(L)^{-1/2}1_L,
 \\ \phi_{q,L}(g)&=\langle\omega_q(g)f_{q,L},f_{q,L}\rangle,
 \\ \mathcal A_{q,L}(R)&=\int_G\phi_{q,L}(g)R(g)\,dg.
\end{aligned}\tag{MD2}
```

Hilbert products are linear in the first slot. Here $`R`$ denotes the [RC conjugate scalar source representation](rallis-good-rank-coercivity.md#2-local-operators-on-one-common-invariant-source-space), with all other finite compact conditions and real antiholomorphic weight retained. At this prime first form the operator on the ambient unitary representation; every open-compact character space with the unchanged other conditions is finite-dimensional. All automorphic multiplicities remain. The intermediate local comparison below works for any unitary representation, without an admissibility assumption.

The conclusion is

```math
\mathcal T_Q^C\ge0,\qquad
\mathrm{spec}(\mathcal T_Q^C)
 \subseteq\{0\}\cup[1/(20p^A),\infty).
\tag{MD3}
```

Here $`\mathcal T_Q^C`$ is the original normalized factor on the [CS compact cyclic coefficient source](cyclic-theta-coefficient-source.md#3-the-exact-compressed-rallis-factorization). Its exact kernel is retained. No fixed-vector injectivity or replacement of the original lattice is asserted.

## 2. A rank-eight comparison on any unitary representation

Let $`W`$ be an even unimodular $`\mathbb Z_p`$-lattice of rank eight. Its normalized indicator $`f_W`$ is $`K`$-fixed. For $`a_j=\mathrm{diag}(p^j,p^{-j})`$, $`j\ge0`$, the [scalar dilation coefficient and Cartan volume](finite-weil-operator-bound.md#1-local-setup-and-an-exact-compression) give

```math
\phi_W(a_j)=\chi_W(p)^jp^{-4j},\qquad
\int_{G\setminus K}|\phi_W(g)|\,dg
 =(1+p^{-1})\sum_{j\ge1}p^{-2j}
 =\frac1{p(p-1)}=:t_p.
\tag{MD4}
```

For any unitary representation $`\pi`$, put $`\mathcal A_W(\pi)=\int_G\phi_W(g)\pi(g)\,dg`$ and $`P_K=\int_K\pi(k)\,dk`$. These are bounded integrated operators; the displayed integrable majorant justifies compact averages and changes of variables. Bi-invariance under $`K`$ implies $`\mathcal A_W=P_K\mathcal A_WP_K`$. Its compact cell is exactly $`P_K`$, and inversion gives self-adjointness. Therefore

```math
(1-t_p)P_K\le\mathcal A_W(\pi)\le(1+t_p)P_K,\qquad
1-t_p\ge\frac56,\quad 1+t_p\le\frac76.
\tag{MD5}
```

This is an operator comparison, not an inference from positive-definiteness of a coefficient on a nonamenable group.

Now let an even-rank quadratic space decompose orthogonally as $`W\oplus Z`$, with lattice $`L_W\oplus L_Z`$, where $`L_Z`$ need not be integral. Both ranks are even, so both Weil representations descend to $`G`$. Their tensor product is the Weil representation for the orthogonal sum. Self-dual measures and normalized indicators factor exactly. Let $`f_Z`$ be the unit indicator of $`L_Z`$ and $`Jv=v\otimes f_Z`$. Applying MD5 to $`\pi=R\otimes\omega_Z`$ gives

```math
\begin{aligned}
 \mathcal A_{W\oplus Z}(R)
   &=J^*\mathcal A_W(R\otimes\omega_Z)J,
 \\ \frac56\mathcal G_Z
   &\le\mathcal A_{W\oplus Z}(R)\le\frac76\mathcal G_Z,
 \\ \mathcal G_Z&=J^*P_KJ
       =\int_K\phi_Z(k)R(k)\,dk.
\end{aligned}\tag{MD6}
```

The full convolution is absolutely bounded because $`|\phi_Z|\le1`$ and $`\phi_W`$ is integrable. The compact operator $`\mathcal G_Z`$ is positive: it is the compression of an orthogonal projection. The compact orbit of any Schwartz indicator is finite-dimensional, since that indicator is fixed by an open compact subgroup of $`K`$. Thus MD6 also covers the nonintegral complement used below, and identifies the kernel of the full scalar convolution with the kernel of its compact Gram.

## 3. An exact compact Gram estimate for an integral complement

Let $`(M,q)`$ be an integral even-rank $`\mathbb Z_p`$ quadratic lattice. Let its Gram Smith valuations be $`b_1,\ldots,b_m\ge0`$, with maximum $`A\ge1`$ occurring at least three times. Set $`\mathscr D=M^\vee/M`$, let $`e_0=\mathrm{vol}(M)^{-1/2}1_M`$, and let $`\rho`$ be the finite Weil action on the normalized coset indicators.

At odd $`p`$, orthogonal diagonalization over $`\mathbb Z_p`$ gives cyclic components of orders $`p^{b_i}`$. On each nontrivial component the finite quadratic form is $`u_ix_i^2/p^{b_i}`$, with $`u_i`$ a unit. Its level is exactly $`p^A`$. Put

```math
\begin{aligned}
 I&=K_0(p^A),\qquad N=[K:I]=p^A(1+p^{-1}),
 \\ e_{\mathscr D}&=\sum_i b_i,\qquad
 \chi(i)=\left(\frac ap\right)^{e_{\mathscr D}},
 \quad i=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in I.
\end{aligned}\tag{MD7}
```

The character has values in $`\{1,-1\}`$. We retain its conjugate in the scalar source convention. Indeed $`e_0`$ is fixed by upper unipotents, by lower unipotents with parameter in $`p^A\mathbb Z_p`$, and a diagonal unit $`m(u)`$ acts by $`(u/p)^{e_{\mathscr D}}`$. The lower-unipotent assertion follows by conjugating the finite Fourier transform and using $`p^Aq(\mathscr D)=0`$. Factoring a matrix of $`I`$ into lower unipotent, diagonal unit and upper unipotent proves $`\rho(i)e_0=\chi(i)e_0`$.

Let $`\mathcal V=\{v:R(i)v=\overline{\chi(i)}v\ (i\in I)\}`$, and let $`P_{\mathcal V}`$ be its probability character projection. The coefficient satisfies
```math
\phi_M(i_1ki_2)=\chi(i_1)\chi(i_2)\phi_M(k).
```
Hence $`\mathcal G_M=P_{\mathcal V}\mathcal G_MP_{\mathcal V}`$, where $`\mathcal G_M(R)=\int_K\phi_M(k)R(k)\,dk`$. Its $`I`$-cell equals $`N^{-1}P_{\mathcal V}`$.

Representatives for the right cosets $`K/I`$, identified with first-column projective lines over $`\mathbb Z/p^A\mathbb Z`$, are

```math
\begin{aligned}
 &n(s)w,\qquad s\in\mathbb Z/p^A\mathbb Z,
 \\ &\bar n(z),\qquad z\in p\mathbb Z_p/p^A\mathbb Z_p,
 \\ w&=\begin{pmatrix}0&-1\\1&0\end{pmatrix},
 \quad n(s)=\begin{pmatrix}1&s\\0&1\end{pmatrix},
 \quad\bar n(z)=\begin{pmatrix}1&0\\z&1\end{pmatrix}.
\end{aligned}
```

There are $`p^A`$ representatives in the first chart and $`p^{A-1}`$ in the second. The second chart includes the identity $`z=0`$. For $`1\le t<A`$, the number with $`v_p(z)=t`$ is $`(p-1)p^{A-t-1}`$.

The finite Fourier formula and $`\bar n(z)=wn(-z)w^{-1}`$ give

```math
\begin{aligned}
 |\phi_M(n(s)w)|&=|\mathscr D|^{-1/2}=p^{-\sum_i b_i/2},
 \\ \phi_M(\bar n(z))&=|\mathscr D|^{-1}
      \sum_{x\in\mathscr D}\psi(-zq(x)),
 \\ |\phi_M(\bar n(z))|
   &=p^{-\frac12\sum_i\max(b_i-t,0)},\qquad v_p(z)=t.
\end{aligned}\tag{MD8}
```

There is no unspecified phase in the displayed sum: the two Fourier phases cancel. To verify its magnitude, for a unit $`u`$ and $`h\ge1`$ use the bijection $`(x,y)\mapsto(x-y,x+y)`$ modulo $`p^h`$:

```math
\left|\sum_{x\bmod p^h}\psi(ux^2/p^h)\right|^2
 =\sum_{r,s\bmod p^h}\psi(urs/p^h)=p^h.
```

If multiplication by $`z`$ leaves conductor $`p^h`$ with $`h=\max(b_i-t,0)`$, the redundant residue classes cancel after division by $`p^{b_i}`$, giving magnitude $`p^{-h/2}`$. The orthogonal factors multiply, proving MD8. Components with $`b_i=0`$ contribute one.

For $`v\in\mathcal V`$, integration over a right coset is exactly

```math
\int_{kI}\phi_M(g)R(g)v\,dg
   =N^{-1}\phi_M(k)R(k)v.
```

The two characters cancel pointwise. Writing $`h=A-t`$ in the second chart and using the three largest $`b_i`$, the triangle inequality gives

```math
\begin{aligned}
 N\|\mathcal G_M-N^{-1}P_{\mathcal V}\|
 &\le p^{-A/2}+(1-p^{-1})\sum_{h=1}^{A-1}p^{-h/2}
 \\ &\le p^{-1/2}+p^{-1}\lt1.
\end{aligned}\tag{MD9}
```

This is an operator norm on the entire ambient representation; both sides vanish on $`\mathcal V^\perp`$. No basis-size or multiplicity factor appears. For the last inequality, set $`u=p^{-1/2}`$. The finite expression is $`u^A+(1-u^2)\sum_{h=1}^{A-1}u^h`$. Its difference from the infinite sum $`(1-u^2)u/(1-u)=u+u^2`$ is $`u^A(u^2-u)/(1-u)\le0`$.

Self-adjointness and MD9 give

```math
\frac{1-p^{-1/2}-p^{-1}}{N}P_{\mathcal V}
 \le\mathcal G_M
 \le\frac{1+p^{-1/2}+p^{-1}}{N}P_{\mathcal V}.
```

Since $`p\ge3`$ and $`1-1/\sqrt3-1/3>1/12`$,

```math
\mathcal G_M\ge\frac1{12N}P_{\mathcal V},
\qquad\ker\mathcal G_M=\mathcal V^\perp.
\tag{MD10}
```

The zero-space case is allowed, for example under a central-character mismatch. Otherwise its actual compact evaluation image is all $`\mathcal V`$; this follows from MD10, rather than a dimension count. Only the weaker nonzero spectral bound is needed below.

## 4. Anchoring at the smallest Jordan layer

Suppose $`r_{\min}\ge8`$ and $`r_{\max}\ge3`$. Diagonalize the original form orthogonally and extract exactly eight lines from the smallest layer. Scale the entire form by $`c=p^{-a_{\min}}`$. The extracted lattice $`W`$ is now unimodular of rank eight. Its complementary lattice $`Z`$ is integral, has maximum Gram valuation $`A`$, and retains all $`r_{\max}\ge3`$ lines at that maximum. MD6 and MD10 imply

```math
\begin{aligned}
 \mathcal A_{cQ,L}(R_c)&\ge0,
 \\ \mathrm{spec}(\mathcal A_{cQ,L}(R_c))
    &\subseteq\{0\}\cup[5/(72N),\infty),
 \qquad N=p^A(1+p^{-1}).
\end{aligned}\tag{MD11}
```

Here $`R_c=R\circ\tau_c`$ and $`\tau_c=\mathrm{Ad}\,\mathrm{diag}(c,1)`$. The [exact SG7 scaling identity](consecutive-depth-rallis-gap.md#2-exact-even-rank-scaling) is

```math
\mathcal A_{Q,L}(R)=\mathcal A_{cQ,L}(R\circ\tau_c).
```

It preserves Haar and the normalized indicator coefficient on the same Hilbert space. No power of $`p`$ or determinant factor is inserted. Since $`N\le4p^A/3`$, the gap in MD11 is at least $`5/(96p^A)>1/(20p^A)`$.

## 5. Anchoring at the largest Jordan layer

Suppose $`r_{\max}\ge8`$ and $`r_{\min}\ge3`$. Extract exactly eight lines from the largest layer and scale the entire form by $`c=p^{-a_{\max}}`$. Again $`W`$ is unimodular. Now all complementary Gram valuations are nonpositive, and $`Z`$ may be nonintegral. MD6 still applies.

Let $`M=L_Z^\vee`$ for the scaled complementary bilinear form. If a complementary diagonal Gram entry is $`up^{-b}`$, $`b\ge0`$, its dual lattice basis is $`u^{-1}p^b`$ times the original basis and its new Gram entry is $`u^{-1}p^b`$. Thus $`M`$ is integral, its Gram valuations are the negatives of those of $`L_Z`$, and its maximum $`A`$ occurs at least $`r_{\min}\ge3`$ times.

Self-dual Fourier transform gives a unit scalar $`\varepsilon_Z`$ with

```math
\omega_Z(w)f_{Z,L_Z}=\varepsilon_Z f_{Z,M}.
```

Indeed Fourier transformation sends $`1_L`$ to $`\mathrm{vol}(L)1_{L^\vee}`$ and $`\mathrm{vol}(L^\vee)=\mathrm{vol}(L)^{-1}`$, so the normalized indicators have exactly the same norm. No lattice-index scalar survives. Consequently

```math
\begin{aligned}
 \phi_M(k)&=\phi_{L_Z}(w^{-1}kw),
 \\ \mathcal G_{L_Z}(R_c)
     &=R_c(w)^{-1}\mathcal G_M(R_c)R_c(w).
\end{aligned}\tag{MD12}
```

The compact Gram in MD6 therefore has exactly the nonzero spectrum bounded in MD10. The argument of MD11 proves the same scalar gap $`1/(20p^A)`$. This is a conjugacy of the compact Gram; it does not substitute $`M`$ for the original arithmetic lattice or equate unrelated global theta lifts.

## 6. Original cyclic operator and arbitrary pure layers

In either case the original scalar operator has the stated positivity and gap on its full ambient unitary source. Let $`\mathcal E_Q`$ be its original cyclic evaluation and $`\mathcal V_Q`$ its actual image. The [SH5--SH7 identities](scalar-hecke-rallis-form.md#3-congruence-and-the-direction-of-the-gap-comparison) give

```math
\begin{aligned}
 \mathcal A_Q&=\mathcal E_Q\mathcal T_Q^C\mathcal E_Q^*
       \quad\text{on }\mathcal V_Q,\quad
       \mathcal A_Q=0\quad\text{on }\mathcal V_Q^\perp,
 \\ \mathcal T_Q^C
       &=\mathcal E_Q^{-1}\mathcal A_Q(\mathcal E_Q^*)^{-1},
 \\ \sigma_{\min}^+(\mathcal T_Q^C)
       &\ge\|\mathcal E_Q\|^{-2}
          \sigma_{\min}^+(\mathcal A_Q|_{\mathcal V_Q})
        \ge\sigma_{\min}^+(\mathcal A_Q|_{\mathcal V_Q}).
\end{aligned}\tag{MD13}
```

The actual evaluation image need not equal the compact-character space constructed after scaling or Fourier conjugacy. Equality of the ambient scalar operators and the exact zero extension suffice. The gap on every nonzero invariant restriction is at least the ambient gap. Positivity and MD13 prove MD3, retaining every original kernel and automorphic multiplicity.

A weaker positivity conclusion holds without the extreme-rank assumptions. If any one Jordan layer has rank at least eight, extract eight of its lines and scale at that layer. The complement may have both positive and negative Gram levels. Its unit indicator still gives a positive compact Gram $`J^*P_KJ`$. MD6 therefore proves positivity of the scalar operator and, by SH congruence, of the original cyclic factor. No quantitative gap for this general compact Gram is asserted. A large interior layer alone is not covered by MD3.

For a maximal trace lattice, the [different bound in EP13](elementary-prime-rallis-gap.md#7-trace-lattice-arithmetic-and-the-unresolved-depth) gives $`a_{\max}\le1+\lfloor\log_p n\rfloor`$. There are at most $`2+\lfloor\log_p n\rfloor`$ possible nonnegative Gram levels. Hence

```math
n>7(2+\lfloor\log_p n\rfloor)
```

guarantees a layer of rank at least eight, and supplies this weaker positivity conclusion. It need not supply the extreme ranks in MD1.

## 7. Arithmetic product and remaining scope

Let $`\mathcal J`$ be any subset of the odd RC bad primes satisfying MD1, on the common CS cyclic source. Their positive factors commute across primes and have gaps at least $`(20p^{A_p})^{-1}`$. On the orthogonal complement of their joint kernel, the remaining joint bad factor is positive by the exact global Rallis identity and invertibility of the known positive product. Thus

```math
\kappa_{\mathrm{bad}}^C
 \ge\left(\prod_{p\in\mathcal J}(20p^{A_p})^{-1}\right)
        \kappa_{\mathrm{rem}}.
\tag{MD14}
```

Here $`\kappa_{\mathrm{rem}}`$ is its smallest positive eigenvalue on that retained space; the zero-space case is vacuous. The original factor $`D^{-1/2}`$, source level and separate [KS curve-source operator](minimal-theta-source.md#5-the-exact-quotient-estimate-is-a-generalized-eigenvalue) are unchanged.

With $`R`$ now denoting the full [RC bad radical](rallis-good-rank-coercivity.md#6-exact-finite-test-and-arithmetic-size-of-the-remaining-support) and $`b`$ its number of prime divisors, the maximal trace-lattice depth bound gives

```math
\begin{aligned}
 p^{A_p}&\le p^{a_{\max,p}}\le pn,
 \\ \prod_{p\in\mathcal J}20p^{A_p}
      &\le20^bRn^b,
 \\ R&\le n^{10/3}M(P)^6,\qquad b\le\log_2R.
\end{aligned}\tag{MD15}
```

At a fixed Mahler ceiling this is $`\exp(O((\log n)^2))`$. The stronger consecutive-depth and [cyclic-complement](cyclic-discriminant-frame-gap.md) estimates remain available. The [general integral bound](general-odd-compact-frame-gap.md) handles every extreme rank-eight anchor; the [mixed open-orbit bound](mixed-compact-frame-gap.md) handles every interior one. For maximal trace lattices this covers all odd factors in rank at least 36, with their exact kernels retained. Lower ranks, dyadic factors, the global determinant cost and actual curve-source norm still need their own estimates.

## Written-proof review

The author reread the saved MC local coefficients and Cartan volumes, RC compact-cell convention, SG scaling identity and SH source/congruence. The compact Gauss scalar, coset counts, nonintegral-complement normalization and extreme-layer Fourier step are written in full. The coordinating and five-flow researchers independently read the complete actual MD1--MD15 proof and reopened its saved dependencies; both mathematical reviews passed. No new external source theorem is imported.

Both independent reviewers then read the entire saved proof and both navigation changes; both final saved-file and navigation reviews passed. No numerical tests, formal verification, general mixed-depth estimate, curve-source estimate or Mahler gap is claimed.
