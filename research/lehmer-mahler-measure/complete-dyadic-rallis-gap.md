# The complete large-rank dyadic Rallis gap

Every maximal trace lattice of even rank $`n\ge66`$ has an explicit positive dyadic Rallis gap above its exact kernel. The odd unimodular indicators left by the [dyadic anchor](dyadic-rallis-anchor.md) have a common three-line compact orbit, which completes the [genuine integral comparison](genuine-dyadic-compact-gap.md). Together with the [odd-prime theorem](mixed-compact-frame-gap.md#7-any-odd-rank-eight-anchor-and-the-trace-lattice-range), this bounds the inverse product of the bad finite gaps by $`\exp(O((\log n)^2))`$ at bounded Mahler measure.

The global lower norm estimate below retains its original $`D_E^{-1/2}`$ factor. It concerns the actual cyclic modular source, with every kernel and automorphic multiplicity retained. It does not estimate the curve-source norm or a Cartan period. The local result is independent of real signature; the saved global modular application covers positive reciprocal weights, and the compact-curve application remains Salem-only.

All compact Haar measures are probabilities on the full indicated cover. All Schwartz indicators are normalized to have norm one.

## 1. One or two odd unimodular lines have the same three-line orbit

For an odd unit $`u\in\mathbb Z_2^\times`$, let $`Q(x)=ux^2/2`$, with bilinear form $`B(x,y)=uxy`$ and additive character $`\psi`$ of conductor $`\mathbb Z_2`$. The lattice $`\mathbb Z_2`$ is bilinearly self-dual, so its self-dual Haar volume is one. Define

```math
\begin{aligned}
 f_0&=1_{\mathbb Z_2},
 \\ f_1(x)&=(-1)^x1_{\mathbb Z_2}(x),
 \\ f_2&=1_{1/2+\mathbb Z_2}.
\end{aligned}
```

These are orthonormal: the first two have zero inner product by the nontrivial mod-two character, and the third has disjoint support. For integral $`t`$, the canonical upper lift $`\widetilde n(t)`$ interchanges $`f_0,f_1`$ when $`t`$ is odd and fixes both when it is even. On $`f_2`$ it acts by $`\psi(tu/8)`$, since

```math
Q(z+1/2)=\frac{uz(z+1)}2+\frac u8.
```

Fourier transformation for $`B`$ fixes $`f_0`$ and interchanges $`f_1,f_2`$. The transform of $`f_1`$ is supported on $`ux\in1/2+\mathbb Z_2`$, which is the same coset as $`x\in1/2+\mathbb Z_2`$; the transform of $`f_2`$ is $`(-1)^x`$ on $`\mathbb Z_2`$. The standard lift $`\widetilde w`$ differs only by its scalar Weil index of modulus one. Thus their span is stable under the full compact metaplectic group $`\widetilde K`$: upper lifts and $`\widetilde w`$ generate its base, and the central kernel acts by a scalar.

Label $`f_0,f_1,f_2`$ by $`1,0,\infty`$ in $`\mathbb P^1(\mathbb F_2)`$, respectively. Their underlying permutations are the natural mod-two action: $`n(1)`$ exchanges zero and one, while $`w`$ exchanges zero and infinity. This statement preserves the phases of the actual monomial action.

For two odd unimodular lines, both factors have those same permutations. The orbit of $`f_0^{(u_1)}\otimes f_0^{(u_2)}`$ therefore spans exactly the three orthonormal lines

```math
\mathbb C\bigl(f_i^{(u_1)}\otimes f_i^{(u_2)}\bigr),
\qquad i=0,1,2.
```

For either one or two lines write this actual cyclic module as $`V_0`$, its seed as $`v_{\rm seed}`$, and its orthonormal line basis as $`v_r`$, $`r\in\mathbb P^1(\mathbb F_2)`$. The seed is labelled by the point one. Then

```math
\begin{aligned}
 \dim V_0&=3,
 \\ \mathrm{Stab}_{\widetilde K}(\mathbb Cv_{\rm seed})
  &=\text{the full inverse image of the stabilizer of }1\bmod2.
\end{aligned}\tag{OD1}
```

There is no nine-dimensional auxiliary orbit and no normalization loss. For zero odd lines omit this factor and use [GG9](genuine-dyadic-compact-gap.md#6-two-genuine-or-honest-integral-factors).

## 2. The three-factor orbit is an exact coordinate mask

Take the two integral quadratic-lattice factors of GG8, with normalized zero vectors $`e_+,e_-`$ and levels inflated to $`a,b\ge6`$. Each can be honest or genuine. Their cyclic supports in

```math
F_a^+=\mathrm{Ind}_{\widetilde I_a}^{\widetilde K}\eta_+,
\qquad
F_b^-=\mathrm{Ind}_{\widetilde I_b}^{\widetilde K}\eta_-
```

are $`P_+,P_-`$. Let $`T_+,T_-`$ be the unit-coset synthesis maps and $`N_a=3\cdot2^{a-1}`$, $`N_b=3\cdot2^{b-1}`$. Their squared minimum singular values on the actual supports are $`N_a\lambda_+`$ and $`N_b\lambda_-`$, where

```math
\lambda_+\ge2^{-32768a},\qquad
\lambda_-\ge2^{-32768b}.
```

Choose the distinguished projective residues as zero and infinity, with the auxiliary seed at the third residue one. This agrees with the natural action in Section 1. The target vector is

```math
v=e_+\otimes\rho_-(\widetilde w)e_-\otimes v_{\rm seed}.
```

The first two coordinate lines have joint stabilizer
$`J=\widetilde I_a\cap\widetilde w\widetilde I_b\widetilde w^{-1}`$.
Its base reduction modulo two is the identity, so it also fixes the auxiliary line. Hence [the open-orbit index](dyadic-honest-mixed-frame-gap.md#2-the-open-orbit-and-its-support-compression) is unchanged:

```math
|O|=3\cdot2^{a+b-1},\qquad
\frac{N_aN_b}{|O|}=\frac32.
\tag{OD2}
```

Each orbit vector in $`F_a^+\otimes F_b^-\otimes V_0`$ is a unit coordinate vector up to a phase. Its indices $`(x,y,r)`$ satisfy $`x\bmod2\ne y\bmod2`$, with $`r`$ the unique third residue. Conversely every such triple occurs by primitive-column transitivity. Distinct pairs give orthogonal vectors, so the orbit synthesis $`S`$ from the unit-coset induced module of $`J`$ is an isometry.

Let $`E_x,E_y`$ denote coordinate residue masks in the first two factors. The coordinate projection is exactly

```math
Q=SS^*
 =\sum_{\substack{x,y,r\in\mathbb P^1(\mathbb F_2)
 \\ x,y,r\ {\rm pairwise\ distinct}}}
 E_x\otimes E_y\otimes|v_r\rangle\langle v_r|.
\tag{OD3}
```

The phases disappear only in this line projection. The actual orbit character, including its central sign, remains in the induced source. No probability factor is changed.

## 3. A fixed shallow principal-angle bound

Put $`W=\mathrm{im}(P_+)\otimes\mathrm{im}(P_-)\otimes V_0`$.
By [GG6](genuine-dyadic-compact-gap.md#4-deep-genuine-types-and-their-exact-weights), every constituent above depth six preserves each mod-two coordinate mask. The entire space of depth at most six is the normalized pullback of $`F_6`$ and also preserves those masks. The compression of $`Q`$ to $`W`$ therefore splits into high/high, high/shallow, shallow/high and shallow/shallow blocks.

On high/high blocks the support projection commutes with $`Q`$, so the compression is a projection. On high/shallow blocks, decompose the high factor by its residue $`x`$ and $`V_0`$ by $`r`$. If $`r=x`$ the operator is zero. Otherwise the only permitted $`y`$ is the third residue, leaving $`P_LE_yP_L`$ for a support sum $`L\subseteq F_6`$. The reverse case is identical. On shallow/shallow the compression acts in $`L\otimes M\otimes V_0`$. Thus every nonprojection block has a model of dimension at most $`3\cdot96^2=27648`$.

Use [GG's finite cover](genuine-dyadic-compact-gap.md#6-two-genuine-or-honest-integral-factors)
$`\widetilde G_6=\widetilde K/\widetilde H_6`$, of order $`g=393216`$.
Each $`F_6^\eta`$ is monomial with entries in $`\mu_4`$.
The central character-projector formula makes every entry of $`gP_L`$ an algebraic integer in $`K_0=\mathbb Q(\zeta_g)`$, of degree 131072. Cyclotomic embeddings commute with conjugation, preserve $`P^2=P=P^*`$ and send the monomial representations to unitary ones. The auxiliary factor contributes only coordinate masks, with entries zero and one.

Multiplication by $`g^4`$ clears the denominators of every shallow compression. Each conjugate compression is still positive semidefinite of norm at most one. For a nonzero eigenvalue $`\mu`$, the algebraic integer $`g^4\mu`$ has degree at most $`27648\cdot131072`$, and all corresponding unscaled conjugates have modulus at most one. Its integral norm gives

```math
\mu\ge g^{-4\cdot27648\cdot131072}\ge\kappa_0,
\qquad \kappa_0=2^{-2^{39}},
\tag{OD4}
```

since $`\log_2g<19`$ and $`4\cdot27648\cdot131072\cdot19<2^{39}`$.
Missing support types and exact compression kernels are retained.

Let $`B=T_+\otimes T_-\otimes I_{V_0}`$. Its kernel is $`W^\perp`$, and it is invertible from $`W`$ onto the actual tensor space, with squared minimum singular value at least $`N_aN_b\lambda_+\lambda_-`$. The actual orbit synthesis is $`BS`$. The [support-only singular-value argument](dyadic-honest-mixed-frame-gap.md#5-return-to-the-actual-mixed-coefficient), followed by [IA1's orbit normalization](interior-anchor-rallis-gap.md#1-a-coefficient-spectrum-lemma-for-a-finite-orbit), gives

```math
\mathrm{spec}\left(
 \int_{\widetilde K}\langle\rho(k)v,v\rangle R(k)\,dk\right)
 \subseteq\{0\}\cup
 [\,\kappa_0\,2^{-32768(a+b)},\infty).
\tag{OD5}
```

Indeed the positive squared orbit singular values are divided by $`|O|`$, leaving the extra factor $`3/2`$. It may be discarded in this lower bound. Probability Haar already includes the central kernel. All unitary compact source multiplicities remain. With zero odd lines, GG9 gives the same weaker bound.

## 4. Every dyadic anchor complement has this form

Let an integral bilinear $`\mathbb Z_2`$-lattice have Jordan valuations in $`[0,A]`$. Suppose layer $`j`$ contains an even unimodular quadratic rank-eight summand after scaling the whole form by $`2^{-j}`$. Extract it as $`W_8`$. The [DA comparison](dyadic-rallis-anchor.md#3-any-dyadic-layer-of-rank-at-least-nine) is

```math
\frac12\mathcal G_Z
 \le\mathcal A_{2^{-j}Q}
 \le\frac32\mathcal G_Z,\qquad
\ker\mathcal A_{2^{-j}Q}=\ker\mathcal G_Z,
\tag{OD6}
```

on every indicated ambient unitary source. Here $`\mathcal G_Z`$ is the compact coefficient Gram of the normalized complement indicator. The full quadratic rank is even, so [SG's exact scaling](consecutive-depth-rallis-gap.md#2-exact-even-rank-scaling) transfers the original scalar Rallis operator without changing Haar or indicator normalization.

At the middle scale, DA's elementary extraction leaves at most two odd unimodular lines after splitting its other even unimodular planes. Put those other middle even planes with all layers above $`j`$ in the positive factor. Their quadratic forms are integral on their indicator lattices: an odd line at relative bilinear valuation $`t\ge1`$ has $`Q(x)=2^{t-1}ux^2`$, while the middle even planes are already integral quadratic lattices.

At a lower layer $`t<0`$, replace the indicator lattice $`L`$ by its bilinear dual $`L^\vee`$ inside the same quadratic space. This dual is integral quadratic. For an odd line its Gram valuation becomes $`-t`$ and its quadratic coefficient has valuation $`-t-1\ge0`$; an even plane retains its even type after the same dualization. The self-dual Fourier transform sends the normalized indicator of $`L^\vee`$ to that of $`L`$, up to the unit Weil scalar. Tensor all lower layers into one integral factor and apply $`\widetilde w`$ once to it. That scalar disappears from the coefficient Gram.

The original complement indicator is therefore exactly of the form in OD5, up to tensor order and one unit scalar. If a side is empty, its integral factor is the trivial one-dimensional representation, still an actual quotient of its level-inflated induced module.

An integral quadratic lattice with maximum bilinear Gram valuation $`t\ge0`$ has quadratic-module level dividing $`2^{t+1}`$: the dual exponent is at most $`2^t`$, and $`Q=B/2`$ introduces at most one additional factor of two. The two factors thus admit

```math
a=\max(6,A-j+1),\qquad b=\max(6,j+1),\qquad
a+b\le A+12.
\tag{OD7}
```

Combining OD5--OD7 gives

```math
\mathrm{spec}(\mathcal A_Q)
 \subseteq\{0\}\cup[\delta_2(A),\infty),\qquad
\delta_2(A)=\frac12\kappa_0\,2^{-32768(A+12)}.
\tag{OD8}
```

This is the original normalized scalar Rallis operator on its actual evaluation image. DA's positive comparison retains its exact kernel. SG changes only the specified ambient unitary source. [SH's inverse evaluation congruence](scalar-hecke-rallis-form.md#3-congruence-and-the-direction-of-the-gap-comparison) transfers OD8 to the original cyclic coefficient operator: evaluation is injective and contractive on that source. No global theta injectivity is asserted.

## 5. Maximal trace lattices in even rank at least 66

For a maximal trace lattice of rank $`n=2d`$, the [different-exponent bound](elementary-prime-rallis-gap.md#7-trace-lattice-arithmetic-and-the-unresolved-depth) gives $`A\le1+\lfloor\log_2n\rfloor`$. There are at most $`A+1`$ Jordan layers. If $`n>8(A+1)`$, a layer has rank at least nine and DA extracts the required anchor.

This holds for every even $`n\ge66`$. From 66 through 127 the right side is at most 64. On $`2^r\le n<2^{r+1}`$, $`r\ge7`$, use $`2^r>8(r+2)`$, preserved by induction. Thus every reciprocal signature in these ranks satisfies

```math
\delta_2(A)\ge C_2n^{-32768},\qquad
C_2=\frac12\,2^{-2^{39}}\,2^{-32768\cdot13}.
\tag{OD9}
```

The constant is deliberately coarse and absolute. Together with OG11--OG12, this gives an inverse bad finite-gap product at most $`\exp(O((\log n)^2))`$ for bounded Mahler measure, above the exact joint kernel. Different-prime factors commute on the actual source, so their positive lower bounds multiply on their joint positive subspace. Automorphic multiplicities do not change that bound.

## 6. An explicit global lower norm on the cyclic source

Use the [CS source and compressed identity](cyclic-theta-coefficient-source.md#3-the-exact-compressed-rallis-factorization) in a saved positive reciprocal weight $`k>0`$, with $`n=2d\ge66`$. Its notation $`\mathcal B_C`$ means the original $`E`$-theta lift restricted to the compact cyclic coefficient source; it is not an auxiliary-lattice lift. Let

```math
W_C=(\ker\mathcal B_C)^\perp\subseteq\mathscr S_C.
```

Let $`\mathcal B`$ be RC's bad set, including two if it is bad, and write $`R=\prod_{p\in\mathcal B}p`$, $`b=|\mathcal B|`$. Define

```math
\Delta_n
 =C_2n^{-32768}(5/6)^b R^{-11}n^{-10b}.
\tag{OD10}
```

OG12 and OD9 give at least $`\Delta_n`$ for the positive joint compressed bad gap. If two is absent, inserting its bound only weakens the estimate. If it is present, using $`R,b`$ in place of their odd-prime counterparts also only weakens it. The empty bad set and $`W_C=\{0\}`$ cases cause no exception.

CS7 and [RC8--RC10](rallis-good-rank-coercivity.md#4-the-exact-real-scalar-including-weight-one) give

```math
\begin{aligned}
\|\mathcal B_Cf\|_2^2
 &\ge
 \frac{2^{2-d}\pi}{d+k-2}\,
 D_E^{-1/2}\Delta_n\,\|f\|_{\rm Pet}^2,
 \qquad f\in W_C.
\end{aligned}\tag{OD11}
```

The scalar is exactly $`2j_\infty/4`$, since $`j_\infty=2^{3-d}\pi/(d+k-2)`$ and the good product is at least $`1/4`$. The good product is positive and invertible, so its kernel does not alter $`W_C`$. At a fixed Mahler ceiling, RC's $`R\le n^{10/3}M(P)^6`$ and $`b\le\log_2R`$ imply $`\Delta_n^{-1}=\exp(O((\log n)^2))`$.

OD11 completes the finite-place coercivity estimate on this source. It retains the global determinant and archimedean factors. In particular the [relative curve-source quotient](cyclic-theta-coefficient-source.md#3-the-exact-compressed-rallis-factorization) still needs an estimate for its numerator, and an inverse norm bound obtained from OD11 still has the explicit cost $`D_E^{1/2}`$. The smaller source preserves the chosen theta image and packet values by CS4, but does not supply a curve norm or extend the Salem curve construction to other signatures.

## 7. The bounded-degree scope

Ranks below 66 are outside the local theorem. They are not an additional bounded-degree obstacle to a Mahler gap once all higher degrees are treated: a non-torsion algebraic unit $`\alpha`$ of degree $`n`$ satisfies the elementary bound

```math
\log M(\alpha)>\log(6/5)\,8^{-n}.
\tag{OD12}
```

To prove it, write the conjugates as $`\alpha_i=r_i e^{2\pi i\theta_i}`$. Since their norm has absolute value one, $`M^{-1}\le r_i\le M`$. Divide $`[0,1)^n`$ into $`8^n`$ equal boxes and apply pigeonhole to the $`8^n+1`$ phase vectors with multiples zero through $`8^n`$. Some $`1\le m\le8^n`$ satisfies $`\|m\theta_i\|_{\mathbb R/\mathbb Z}\le1/8`$ for every $`i`$.

If $`m\log M\le\log(6/5)`$, then

```math
|\alpha_i^m-1|
\le|r_i^m-1|+|e^{2\pi im\theta_i}-1|
\le\frac15+\frac\pi4<1.
```

Their product is the absolute value of the nonzero integral norm of $`\alpha^m-1`$, contradicting its being at least one. This proves OD12. In the even reciprocal ranks below 66 one may use the common positive floor $`\log(6/5)8^{-64}`$. This observation does not fill the remaining determinant or high-degree period estimate.

## Written-proof review

The coordinating researcher derived and wrote OD1--OD9 from the separately reviewed DA, DT/DL, GG, DH, IA, SG and SH arguments. The common three-line orbit was identified by the tensor researcher. The tensor and three-flow researchers independently read and passed the complete actual draft, including the odd-indicator phases, coordinate mask, finite-cover norm argument, exact orbit normalization, partial Fourier transfer, rank-66 arithmetic and original-operator kernels. Both reopened the relevant saved dependencies.

The explicit CS7 consequence OD10--OD11 and bounded-degree argument OD12 were separately checked by both independent reviewers before integration. The coordinating and three-flow researchers then independently read the complete saved OD1--OD12 proof and all ten navigation changes; both final saved-file reviews passed. Exact physical hashes and all sixteen local proof targets were checked. No new external theorem, numerical computation, formal verification or proof of a full Mahler gap is claimed.
