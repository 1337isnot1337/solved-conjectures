# A mixed compact gap for two honest dyadic factors

Two honest integral dyadic Weil factors have a rank-independent compact gap for their mixed zero/Fourier vector. For quadratic levels dividing $`2^a`$ and $`2^b`$, inflated to $`a,b\ge6`$, the positive gap is at least $`\kappa2^{-32768(a+b)}`$, where $`\kappa=2^{-2^{36}}`$. Exact kernels and all source multiplicities are retained.

This extends the [honest integral bound](dyadic-integral-compact-gap.md). The [separate cover proof](genuine-dyadic-compact-gap.md#6-two-genuine-or-honest-integral-factors) treats genuine integral factors, and the [odd-indicator continuation](complete-dyadic-rallis-gap.md) completes the general compact Gram in the [dyadic anchor](dyadic-rallis-anchor.md). The determinant and period estimates remain separate.

## 1. Actual cyclic supports

Let $`K=\mathrm{SL}_2(\mathbb Z_2)`$, $`I_a=K_0(2^a)`$, and let $`D_+,D_-`$ satisfy the honest-action and real-quadratic zero-line-character hypotheses of [DT/DL](dyadic-integral-compact-gap.md#1-exact-hypotheses-and-normalization). Choose $`a,b\ge6`$ by increasing their level exponents if necessary. Let $`e_+,e_-`$ be their unit zero vectors, $`\eta_+,\eta_-`$ their characters, and

```math
\begin{aligned}
 F_a^+&=\mathrm{Ind}_{I_a}^K\eta_+,\qquad
 F_b^-=\mathrm{Ind}_{I_b}^K\eta_-,
 \\ N_a&=3\cdot2^{a-1},\qquad N_b=3\cdot2^{b-1}.
\end{aligned}
```

Their actual cyclic quotients $`C_+,C_-`$ are multiplicity-free. Identify each with the sum of its present irreducibles in its induced module through the polar decomposition of its orbit synthesis. Let $`P_+,P_-`$ be the support projections. The synthesis maps $`T_+,T_-`$ send the distinguished unit coset vectors to $`e_+,e_-`$. By the [IA1 normalization](interior-anchor-rallis-gap.md#1-a-coefficient-spectrum-lemma-for-a-finite-orbit), their smallest squared singular values on their supports are $`N_a\lambda_+`$ and $`N_b\lambda_-`$, where DL gives

```math
\lambda_+\ge2^{-32768a},\qquad
\lambda_-\ge2^{-32768b}.
```

Put $`v=e_+\otimes\rho_-(w)e_-`$. With probability Haar and first-slot-linear Hermitian products, we prove for every unitary matching $`K`$-source $`R`$ that

```math
\mathrm{spec}\left(
 \int_K\langle\rho(k)v,v\rangle R(k)\,dk\right)
\subseteq\{0\}\cup
 [\,\kappa2^{-32768(a+b)},\infty),
\qquad \kappa=2^{-2^{36}}.
\tag{DH1}
```

The constant is coarse and explicit. Missing compact types and every source multiplicity remain.

## 2. The open orbit and its support compression

The right cosets of $`I_a`$ are the projective points modulo $`2^a`$. The $`K`$-orbit $`O`$ of $`(0,\infty)`$ in the two projective sets consists exactly of pairs whose reductions modulo two differ. To prove transitivity, choose two primitive columns with odd determinant and rescale one by that determinant's inverse. Hence

```math
|O|=3\cdot2^{a+b-1},\qquad
\frac{N_aN_b}{|O|}=\frac32.
```

The stabilizer is $`J=I_a\cap wI_bw^{-1}`$. The two monomial line characters give a product character of $`J`$. The unit-coset synthesis $`S`$ from its induced module into $`F_a^+\otimes F_b^-`$ is an isometry: distinct cosets give distinct coordinate pairs with unit phases. Thus $`Q_O=SS^*`$ is the coordinate projection onto $`O`$.

Let $`E_x`$ be the coordinate projection to projective residue
$`x\in\mathbb P^1(\mathbb F_2)`$ in either factor. There are three residues, and

```math
Q_O=I-\sum_x E_x\otimes E_x.
\tag{DH2}
```

For $`W=\mathop{\mathrm{im}}(P_+)\otimes\mathop{\mathrm{im}}(P_-)`$, we will show

```math
\mathrm{spec}(P_WQ_OP_W|_W)
\subseteq\{0\}\cup[\kappa,1].
\tag{DH3}
```

This is a bound on the positive spectrum; it is not an injectivity assertion.

## 3. Deep factors preserve every residue mask

Split each cyclic support into its depth-at-most-six subspace $`L`$ and its deeper irreducibles. By [DT3](dyadic-deep-compact-types.md#2-four-deep-types-and-the-dyadic-collision), each deeper type projector commutes with every $`E_x`$. Its lift to higher level by principal-congruence averaging has the same property. The embedding $`F_6\to F_a`$ also intertwines every $`E_x`$, since normalized pullback averages only within finer projective fibers. Thus the whole shallow space and each whole high-type space are invariant under the masks.

The compression in DH3 is therefore block diagonal on high/high, high/shallow, shallow/high and shallow/shallow blocks. No cross terms between these blocks are discarded. A partial shallow support need not commute with a mask.

On high/high blocks both support projections commute with $`Q_O`$. Its compression is a projection, whose only possible positive eigenvalue is one.

On high/shallow blocks, decompose the high space by its residue $`x`$. On that summand the operator is

```math
I\otimes[P_L(I-E_x)P_L].
\tag{DH4}
```

The latter is a fixed shallow operator on a support sum $`L\subseteq F_6^\eta`$. The shallow/high case is the same. The shallow/shallow block is

```math
(P_L\otimes P_M)Q_O(P_L\otimes P_M)
\tag{DH5}
```

on subspaces of $`F_6^\eta\otimes F_6^{\eta'}`$. All remaining positive eigenvalues are consequently controlled by one finite group, independently of $`a,b`$, the ranks and the discriminant cardinalities.

## 4. An effective bound for the finite shallow family

Put $`G_6=\mathrm{SL}_2(\mathbb Z/64)`$. Its order is

```math
g=6\cdot2^{15}=196608.
```

There are six determinant-one matrices over $`\mathbb F_2`$, and lifting one binary digit gives eight choices at each subsequent step. Each $`F_6^\eta`$ is a 96-dimensional signed-permutation representation of $`G_6`$ over $`\mathbb Q`$; $`\eta`$ ranges over the four real quadratic unit characters. Every support projection is a sum of central irreducible projectors

```math
P_\tau=\frac{\dim\tau}{g}
 \sum_{h\in G_6}\chi_\tau(h^{-1})\rho(h).
```

The entries of $`gP_L`$ are algebraic integers in
$`F=\mathbb Q(\zeta_g)`$: finite-order matrices have roots of unity as eigenvalues, so the character values are algebraic integers in this field. Its degree is $`\varphi(g)=65536`$.

Every embedding of $`F`$ permutes the irreducible characters, hence sends $`P_L`$ to another orthogonal support projection in the same rational representation. Equivalently, apply the embedding to the central primitive idempotents of the rational finite group algebra.

Represent DH4 on the full 96-dimensional induced module, and DH5 on the full 9216-dimensional tensor product, keeping their zero eigenvalues. Multiplication by $`g^4`$ makes every matrix entry an algebraic integer: DH4 needs only $`g^2`$, whereas each tensor projection in DH5 needs $`g^2`$. Every conjugate matrix is again the compression of an orthogonal coordinate projection by an orthogonal support projection. It is positive semidefinite with norm at most one.

For any nonzero eigenvalue $`\mu`$, the number $`g^4\mu`$ is a nonzero algebraic integer of degree at most $`9216\cdot65536`$. Every conjugate of $`\mu`$ has modulus at most one, being an eigenvalue of a conjugate matrix. Its integral norm therefore gives

```math
\mu\ge g^{-4\cdot9216\cdot65536}
 \ge2^{-2^{36}}=\kappa.
\tag{DH6}
```

Indeed $`\log_2g<18`$ and
$`4\cdot9216\cdot65536\cdot18=43486543872<2^{36}`$.
This proves DH3 for every support choice at once. It uses an algebraic norm in a fixed finite group; no numerical enumeration or inference that a positive compression has no kernel is needed.

## 5. Return to the actual mixed coefficient

Let $`B=T_+\otimes T_-`$. Its kernel on the full induced tensor product is $`W^\perp`$, and its restriction to $`W`$ has smallest squared singular value at least $`N_aN_b\lambda_+\lambda_-`$. The actual mixed orbit synthesis is $`BS`$.

The positive singular values of $`P_WS`$ have squares equal to the positive eigenvalues of $`P_WQ_OP_W`$. Thus

```math
\sigma_{\min}^{+}(BS)^2
\ge N_aN_b\lambda_+\lambda_-\kappa.
```

The inequality is applied only after removing $`\ker(P_WS)`$; $`B`$ is invertible on $`W`$. IA1 divides these squared orbit singular values by $`|O|`$. Every possible positive mixed coefficient eigenvalue is therefore at least

```math
\frac32\kappa\lambda_+\lambda_-
\ge\kappa2^{-32768(a+b)},
```

proving DH1 with arbitrary unitary source multiplicities retained.

## 6. Scope and written-proof review

The original dyadic complement can have individually genuine Fourier pieces and up to two odd unimodular lines after the rank-eight even extraction. These are outside DH1's two honest integral factors. The [cover continuation](genuine-dyadic-compact-gap.md) supplies the genuine integral comparison, and the [three-line indicator proof](complete-dyadic-rallis-gap.md) completes the original dyadic local gap in maximal-trace even rank at least 66. Global determinant saving, source injectivity and period estimates are not inferred.

The author wrote and reread the complete support, orbit, invariant-block and cyclotomic norm argument. The tensor and three-flow researchers independently read and passed the full actual DH1--DH6 proof, checking DT locality, the finite-group order and denominator, conjugate projections, the support-only singular-value inequality and the exact $`3/2`$ normalization. The mathematical inputs are the separately reviewed DT, DL and IA1 statements.

The coordinating and three-flow researchers also independently read and passed the complete saved proof and both navigation changes. Exact saved-file hashes and all local dependency targets were checked. No numerical computation or formal verification is claimed.
