# An interior Rallis anchor with one complete compact factor

At an odd prime, a rank-eight interior Jordan layer has an explicit gap above the original cyclic Rallis kernel whenever either extreme layer has rank at least three. If the total valuation spread is $`A`$, the gap is greater than $`1/(20p^{2A})`$. The inverse product over applicable maximal-trace-lattice primes has subexponential cost at a fixed Mahler ceiling.

The proof uses an exact quadratic-fiber spectrum on an opposite Iwahori subgroup and an invertible comparison with a complete induced compact factor. It extends the [extreme-anchor estimate](general-odd-compact-frame-gap.md#6-consequence-for-the-original-rallis-comparison). The [open-orbit continuation](mixed-compact-frame-gap.md) treats both small extreme layers without completeness. Dyadic factors, the original determinant cost and the curve-source norm remain separate obligations.

## 1. A coefficient-spectrum lemma for a finite orbit

Let $`L`$ be compact, $`J`$ an open subgroup of index $`n`$, $`\chi`$ a unitary character of $`J`$, and $`v`$ a unit $`\chi`$-vector in a finite-dimensional unitary $`L`$-representation $`\rho`$. Let $`C`$ be its cyclic span. Choose right-coset representatives $`g_1,\ldots,g_n`$ and form the orbit synthesis map

```math
T:\mathrm{Ind}_J^L\chi\longrightarrow C,\qquad
T\delta_i=\rho(g_i)v,
```

where $`\delta_i`$ are the unit coset basis with compatible character phases. Normalize $`\mathrm{vol}(L)=1`$ and use first-slot-linear inner products. As $`R`$ ranges over unitary $`L`$-representations, all possible nonzero eigenvalues of

```math
\int_L\langle\rho(g)v,v\rangle R(g)\,dg
```

are exactly the nonzero eigenvalues of $`T^*T/n`$. Multiplicities can vary with $`R`$, and absent types give zero:

```math
\{\text{possible positive coefficient eigenvalues}\}
 =\mathrm{spec}^{+}(T^*T/n).
\tag{IA1}
```

Here is a normalization proof allowing multiplicity in $`C`$. Decompose $`C=\bigoplus_\tau E_\tau\otimes M_\tau`$ and Schmidt-decompose the component $`v_\tau`$. If its squared Schmidt coefficients are $`s_{\tau,r}`$, Schur averaging gives

```math
\int_L\rho(g)|v\rangle\langle v|\rho(g)^*\,dg
 =\bigoplus_\tau
 \frac{I_{E_\tau}}{\dim E_\tau}\otimes
 \mathop{\mathrm{Tr}}\nolimits_{E_\tau}
       |v_\tau\rangle\langle v_\tau|.
```

Its nonzero eigenvalues are $`s_{\tau,r}/\dim E_\tau`$. The coefficient convolution on a matching contragredient source has the other partial trace divided by $`\dim E_\tau`$; the nonzero eigenvalues agree by Schmidt decomposition. Arbitrary source copies retain their multiplicity. The averaged rank-one operator is also $`TT^*/n`$, because right-$`J`$ phases disappear and every right coset has measure $`1/n`$. The nonzero eigenvalues of $`TT^*`$ and $`T^*T`$ coincide, proving IA1 without multiplicity-freeness.

## 2. An opposite-Iwahori frame and its exact quadratic spectrum

Let $`p`$ be odd, $`\mathscr D_+`$ an integral nondegenerate quadratic $`p`$-module of level $`p^a`$, $`a\ge1`$, and $`e_+`$ its unit zero vector. Put

```math
\begin{aligned}
 K&=\mathrm{SL}_2(\mathbb Z_p),\qquad I_a=K_0(p^a),
 \\ L&=wK_0(p^b)w^{-1},\qquad J=L\cap I_a,\qquad b\ge1,
 \\ w&=\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
\end{aligned}
```

The upper-right entry of $`L`$ is divisible by $`p^b`$, and its diagonal entries are units. The subgroup $`J`$ additionally has lower-left entry divisible by $`p^a`$. Lower Gauss decomposition gives exactly

```math
L/J=\{\bar n(c)J:c\bmod p^a\},\qquad [L:J]=p^a.
```

The zero vector is a $`J`$-character vector. Its orbit Gram is circulant:

```math
\left\langle\rho_+(\bar n(c))e_+,
                 \rho_+(\bar n(d))e_+\right\rangle
 =|\mathscr D_+|^{-1}
   \sum_{x\in\mathscr D_+}\psi(-(c-d)q_+(x)).
\tag{IA2}
```

The discrete Fourier eigenvalues are $`p^a\Pr[q_+(x)=t]`$, for $`t\in p^{-a}\mathbb Z_p/\mathbb Z_p`$, up to a sign permutation of $`t`$. Every represented fiber has probability at least $`p^{-2a}`$ by [GF4](general-odd-compact-frame-gap.md#2-a-lower-bound-for-every-represented-quadratic-fiber). IA1, including its divisor $`[L:J]=p^a`$, gives for every unitary $`L`$-source

```math
\mathrm{spec}\left(
 \int_L\langle\rho_+(g)e_+,e_+\rangle R(g)\,dg\right)
 \subseteq\{0\}\cup[p^{-2a},\infty).
\tag{IA3}
```

This is independent of $`b`$ and rank. Unrepresented fibers remain zero, so the conclusion is above the actual kernel. If $`\mathscr D_+`$ is trivial, take $`a=0`$, $`J=L`$ and one coset; the positive gap is one.

## 3. An invertible complete factor controls the mixed frame

Let $`\mathscr D_-`$ have level $`p^b`$, $`b\ge1`$, and zero vector $`e_-`$. Assume its actual cyclic $`K`$-module is the whole induced module
$`F_b=\mathrm{Ind}_{I_b}^K\eta_-`$.
Let $`\lambda_->0`$ be the minimum possible positive eigenvalue of its compact coefficient convolution. [QH](quadratic-compact-hecke-spectrum.md#3-an-anti-involution-fixes-the-entire-algebra) makes $`F_b`$ multiplicity-free, but the comparison below only needs the orbit synthesis map

```math
T_-:F_b\longrightarrow C_-,\qquad T_-\delta=e_-
```

to be invertible. By IA1, its squared smallest singular value is $`N_b\lambda_-`$, where
$`N_b=[K:I_b]=p^{b-1}(p+1)`$.

Consider the mixed unit vector

```math
v=e_+\otimes\rho_-(w)e_-
```

and its compact coefficient convolution $`\mathcal G_{\rm mix}(R)`$ on an arbitrary unitary $`K`$-source. Replace its second factor by the distinguished unit vector $`\rho_{F_b}(w)\delta`$, obtaining $`\mathcal G_{\rm base}(R)`$. The map $`I\otimes T_-`$ is equivariant, hence intertwines the orthogonal projections onto $`K`$-invariants in the two tensor representations. Its squared singular values lie between $`N_b\lambda_-`$ and $`\|T_-\|^2`$. Applying these bounds to the compression of the invariant projection gives

```math
N_b\lambda_-\,\mathcal G_{\rm base}
 \le\mathcal G_{\rm mix}
 \le\|T_-\|^2\mathcal G_{\rm base}.
\tag{IA4}
```

In particular the kernels agree exactly. A proper quotient map $`T_-`$ would not justify this kernel equality; completeness is essential.

The coefficient of $`\rho_{F_b}(w)\delta`$ is the conjugated character times $`1_L`$, with $`L=wI_bw^{-1}`$. Since $`\mathrm{vol}_K(L)=1/N_b`$, probability Haar on $`L`$ gives the exact identity

```math
\mathcal G_{\rm base}(R)
 =\frac1{N_b}\int_L
   \langle\rho_+(g)e_+,e_+\rangle
       \eta_-^w(g)R(g)\,dg.
\tag{IA5}
```

The character twist $`\eta_-^wR`$ is still unitary. IA3--IA5 and the equality of kernels imply

```math
\text{positive gap of }\mathcal G_{\rm mix}(R)
 \ \ge\lambda_-p^{-2a}.
\tag{IA6}
```

All phases, multiplicities and zeros are retained. Applying $`w`$ to both factors exchanges the unrotated and Fourier-rotated factors, up to the central scalar on a zero vector. Compact convolution is then unitarily conjugate. Either factor may therefore serve as the complete one.

## 4. A sufficient completeness condition

The [MD8--MD10 compact-cell estimate](mixed-depth-rallis-gap.md#3-an-exact-compact-gram-estimate-for-an-integral-complement) is independent of the noncompact rank-eight anchor. It depends only on the finite module and works in either parity: if necessary, adjoin an odd-prime unimodular line to realize the same finite module in even rank.

If an integral module of level $`p^b`$ has at least three directions in its deepest Jordan layer, then on every unitary source

```math
\mathcal G_-\ge\frac1{12N_b}P_{I_b,\eta_-},\qquad
\ker\mathcal G_-=\ker P_{I_b,\eta_-}.
\tag{IA7}
```

Indeed the right-coset Gauss estimate is

```math
N_b\|\mathcal G_- -N_b^{-1}P_{I_b,\eta_-}\|
 \le p^{-1/2}+p^{-1}\lt1,
```

and $`1-p^{-1/2}-p^{-1}>1/12`$ for $`p\ge3`$. This forces the actual cyclic module to be $`F_b`$: every one of QH's $`2b`$ possible character types must occur, or its source line would contradict IA7. Thus $`\lambda_-\ge1/(12N_b)`$, and IA6 becomes

```math
\text{positive gap of }\mathcal G_{\rm mix}
 \ \ge\frac{p^{-2a}}{12N_b}.
\tag{IA8}
```

The opposite module is unrestricted, including a cyclic module missing some compact types.

## 5. Transfer to an interior rank-eight anchor

Let $`Q`$ have even rank at least ten. Choose an interior Jordan valuation $`j`$ with multiplicity at least eight. Extract eight unimodular lines after the [exact SG scaling](consecutive-depth-rallis-gap.md#2-exact-even-rank-scaling) $`Q\mapsto p^{-j}Q`$. Set

```math
a=j-a_{\min}\ge1,\qquad b=a_{\max}-j\ge1,\qquad
A=a+b=a_{\max}-a_{\min}.
```

The complement has negative, zero and positive Gram layers. Its unimodular zero layers do not change its finite compact module.

For a negative layer of depth $`-h`$, the dual lattice has integral Gram depth $`h`$. By [MD12](mixed-depth-rallis-gap.md#5-anchoring-at-the-largest-jordan-layer), normalized Fourier transform sends the original indicator to the normalized dual indicator, up to a unit phase. Apply this separately to every negative layer. In the resulting compact model, the original complementary vector is

```math
e_{\rm positive}\otimes\rho_{\rm negative}(w)e_{\rm negative},
```

up to a unit phase. No Fourier transform is applied to the positive factor. Its compact Gram is exactly the mixed operator above. The two pieces may have odd rank: individually only their finite compact $`K`$-actions are used. The noncompact MD comparison uses the original even-rank complement.

Suppose either extreme layer has multiplicity at least three. If the positive extreme does, use it as the complete factor and the negative side as the arbitrary factor, interchanging the factors by $`w`$ as in Section 3. If the negative extreme does, use the opposite assignment. Write the resulting depths as $`a_{\rm arb},b_{\rm comp}`$; their sum is $`A`$. IA8 gives compact gap $`p^{-2a_{\rm arb}}/(12N_{b_{\rm comp}})`$.

The [rank-eight comparison](mixed-depth-rallis-gap.md#2-a-rank-eight-comparison-on-any-unitary-representation) applies to arbitrary complementary lattices. It has the same kernel as the compact Gram and scalar gap at least $`5/6`$ times IA8. Since $`N_b\le4p^b/3`$,

```math
\text{positive gap of the original cyclic Rallis factor}
 \ \ge\frac5{96p^{2a_{\rm arb}+b_{\rm comp}}}
 \ >\frac1{20p^{2A}}.
\tag{IA9}
```

The last transfer uses SG scaling and the [SH inverse congruence](scalar-hecke-rallis-form.md#3-congruence-and-the-direction-of-the-gap-comparison). No extra determinant or evaluation-Gram factor appears.

This proof requires an extreme rank of at least three. The separate open-orbit continuation removes that requirement whenever a rank-eight layer is available. Dyadic factors, the original determinant cost and the restricted theta source's period are still uncontrolled.

For maximal trace lattices, the [depth bound](elementary-prime-rallis-gap.md#7-trace-lattice-arithmetic-and-the-unresolved-depth) gives $`A\le1+\lfloor\log_p n\rfloor`$. With the [bad radical](rallis-good-rank-coercivity.md#6-exact-finite-test-and-arithmetic-size-of-the-remaining-support) $`R`$ and $`b`$ applicable primes, the inverse product of IA9 is at most

```math
20^bR^2n^{2b}=\exp(O((\log n)^2))
```

at a fixed Mahler ceiling, using the same commuting-factor setup on the product's positive support. The local result is independent of the real reciprocal signature; the existing compact curve application remains Salem-only. No new global period estimate follows.

## Written-proof review

The coordinating researcher wrote the complete proof. The Mahler and five-flow researchers independently read and passed the entire actual IA1--IA9 proof and reopened MD/SG/SH. They checked both partial traces, the coset normalization, exact circulant probabilities, completeness, the two-sided comparison and its kernel, partial Fourier phases, and every gap and product constant. Their common clarification concerning possibly odd individual compact factors has been incorporated. No new external theorem is imported.

The coordinating and five-flow researchers then read the complete saved proof and both navigation changes; both final saved-file reviews passed. The author checked scoped Markdown, source bytes and all ten local proof targets. No numerical test, formal verification or claim to prove Lehmer's conjecture is made.
