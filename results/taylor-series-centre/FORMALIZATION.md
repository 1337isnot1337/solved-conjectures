# Lean formalization of the results on Taylor series and the choice of the centre

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3916) with Claude Opus 5.6. Claude found and wrote the proof for Cinna Davis’s project.

The module [TaylorSeriesCentre.lean](../../lean/Conjectures/TaylorSeriesCentre.lean) and its submodules prove both theorems of the [written proof](PROOF.md), all four lemmas and formula (5). There are no hypotheses that stand for unproved results. The proof of Theorem 2 in Lean uses a different construction from the text; see [below](#what-differs-from-the-text). All names below are in the namespace `TaylorSeriesCentre`.

## Definitions

- `disc` is the open unit disc, and `mob w z` is $`\varphi_w(z)=\frac{z-w}{1-\bar wz}`$.
- `centers f` is the set $`W_f`$. It contains the points $`w`$ of the disc for which there are coefficients $`a_n`$ with $`\sum|a_n|\lt\infty`$ and $`f(\varphi_w(z))=\sum a_nz^n`$ in the disc.
- `tc g n` is the Taylor coefficient of `g` at 0 with index `n`, and `taylorNorm g` is the sum of the absolute values of these coefficients, possibly infinite. The theorem `mem_centers_iff` shows for analytic $`f`$ and $`w`$ in the disc that $`w\in W_f`$ exactly if `taylorNorm (fun z => f (mob w z))` is finite.
- `hat F` is $`\hat F(\xi)=\frac1{2\pi}\int F(x)e^{-i\xi x}dx`$, and `chirpNorm c F` is $`\mathcal N_c(F)`$.
- `wave F ζ N` is the wave packet $`g_N`$, `chirpRate ζ w` is $`c_\zeta(w)`$, and `circleNorm g` is the sum of the absolute values of the Fourier coefficients of `g` on the unit circle.
- `point lam j ε` is $`\zeta_\varepsilon`$ for an address `ε : Fin j → Bool`. The letter `true` stands for 1 and `false` for −1. The angles are `lam 0, …, lam (j - 1)`.
- `stage ζ v s ω` is the function $`G[\zeta,v,s,\omega]`$.

## The theorems

**Theorem 1** is `exists_centers_eq_compl_finite`. For every nonempty finite subset $`E`$ of the disc there is an analytic function $`f`$ in the disc with $`W_f=\mathbb D\setminus E`$.

**Theorem 2** is `exists_univalent_centers_null`. There is a function that is analytic, injective and bounded in the disc, with $`0\in W_f`$, such that $`W_f`$ has Lebesgue measure 0.

**Lean excerpt**

```lean
theorem exists_centers_eq_compl_finite (E : Finset ℂ) (hne : E.Nonempty)
    (hE : ∀ w ∈ E, w ∈ disc) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f disc ∧ centers f = disc \ (↑E : Set ℂ)

theorem exists_univalent_centers_null :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f disc ∧ Set.InjOn f disc ∧
      (∃ B : ℝ, ∀ z ∈ disc, ‖f z‖ ≤ B) ∧ 0 ∈ centers f ∧ volume (centers f) = 0
```

Two corollaries state the answers to the two questions of Problem 5.21. In `exists_centers_large_ne_disc` the set $`W_f`$ is dense in the disc, uncountable and of positive area, but it is not the whole disc. In `exists_univalent_centers_ne` the function is univalent, and $`W_f`$ is neither empty nor the whole disc.

## The lemmas

- **Lemma 1** is `circleNorm_wave_tendsto`. Let $`F`$ be a Schwartz function and $`|\zeta|=1`$. Then $`\|g_N\circ\varphi_w\|_A\to\mathcal N_{c_\zeta(w)}(F)`$ uniformly for $`w`$ in a compact subset of the disc. The compact support of $`\hat F`$, which the text assumes, is not needed. The theorem `summable_circleCoeff_wave` shows that the Fourier coefficients of $`g_N\circ\varphi_w`$ are absolutely summable for $`N\ge1`$, so the norms are finite.
- **Lemma 2** is `exists_packet`. For $`\eta\gt0`$, $`B\ge1`$ and $`\varepsilon\gt0`$ there is a Schwartz function $`F`$ such that $`\hat F`$ has compact support, $`\mathcal N_0(F)=1`$, and $`\mathcal N_c(F)\le\varepsilon`$ whenever $`\eta\le|c|\le B`$.
- **Formula (5)** is `centers_comp_mob`. For $`a`$ in the disc $`W_{f\circ\varphi_a}=\varphi_a(W_f)`$.
- **Lemma 3** is `exists_null_set`. If the points $`\zeta_\varepsilon`$ with $`|\varepsilon|=j`$ are different, then there is a subset $`Z`$ of the disc of measure 0 such that for all $`a\in\mathbb D\setminus Z`$ the relation $`\xi_{\varepsilon^1}\xi_{\varepsilon^2}=\xi_{\varepsilon^3}\xi_{\varepsilon^4}`$ implies that the multisets $`\{\varepsilon^1,\varepsilon^2\}`$ and $`\{\varepsilon^3,\varepsilon^4\}`$ are equal. The theorem `point_injective` shows that the points are different if $`\lambda_1,\dots,\lambda_j,\pi`$ are linearly independent over the rational numbers, which is the assumption of the text.
- **Lemma 4** is `liminf_stage_ge`. Let $`a`$ be a point of the disc for which the conclusion of Lemma 3 holds, and let $`s\ge0`$. Let $`v_\varepsilon`$ be Lipschitz functions on $`[0,1]`$ with $`0.99L\le|v_\varepsilon|\le1.01L`$ and $`L\ge0.8\cdot2^{-j/2}`$. Then the following bound holds.

```math
\liminf_{\omega\to0+}\Bigl\|\sum_{|\varepsilon|=j}G[\zeta_\varepsilon,v_\varepsilon,s,\omega]\circ\varphi_a\Bigr\|_A\ge0.55
```

The auxiliary formulas are proved in the form in which the Lean proof needs them. Formula (1) is `wave_eq_tsum`. Formula (6) is `kernel_norm_le`, which follows from the coefficient version `kernel_compare`. The number $`P_\varepsilon`$ of the text is the reciprocal of `pois a ζ` (`pois_eq_inv`). The formulas (2), (3), (4) and (7) are steps inside the proofs of Lemmas 1, 2 and 4 in the text and have no separate Lean statement in that form.

## What differs from the text

The text takes the function for Theorem 2 from the construction of a univalent function whose boundary curve has positive area. The facts about that construction in Section 4.1 of the text are not formalized, and Lean does not prove that they allow the choice in Section 4.4. Lean proves the same statement of Theorem 2 with a simpler function:

```math
f(z)=z+\sum_{j\ge0}h_j(z),\qquad h_j=\sum_{|\varepsilon|=j}G[\zeta_\varepsilon,2^{-j/2}\zeta_\varepsilon,s_j,\omega_j],\qquad\lambda_l=\frac{2\pi}{10^l}\quad(l\ge1).
```

- *Univalence.* The real part of $`h_j'`$ is at least $`-2^{j/2}e^{s_j}\omega_j`$. For small $`\omega_j`$ the sum of these bounds is at least $`-\frac12`$, so $`f`$ is injective.
- *The norm at 0.* The numbers $`\sum_\varepsilon\zeta_\varepsilon\bar\zeta_\varepsilon^{\,n}`$ are products of factors $`2\cos((n-1)\lambda_l)`$. A trigonometric polynomial with mean 1.36 is an upper bound for $`|2\cos\theta|`$. Since $`1.36\lt\sqrt2`$, the norms of the $`h_j`$ have a finite sum if the $`s_j`$ are large.
- *The other centres.* This part follows Sections 4.4 and 4.5 of the text, with Lemmas 3 and 4 and the Borel–Cantelli lemma.

Some proofs of the lemmas are also different. Lemma 1 is proved with Poisson summation and dominated convergence for the Riemann sums. Lemma 3 uses that the zero set of a nonzero polynomial in two real variables has measure 0. Lemma 4 uses logarithmic means over $`n`$ and a pointwise inequality in place of almost periodic means and Hölder’s inequality.

The remarks in Section 5 of the text are not formalized.

## Source files

- [Basic.lean](../../lean/Conjectures/TaylorSeriesCentre/Basic.lean): the definitions, formula (5) and the step from one point to finite sets.
- [Compression.lean](../../lean/Conjectures/TaylorSeriesCentre/Compression.lean) and [Packet.lean](../../lean/Conjectures/TaylorSeriesCentre/Packet.lean): Lemma 2.
- [Lift.lean](../../lean/Conjectures/TaylorSeriesCentre/Lift.lean), [Wavelet.lean](../../lean/Conjectures/TaylorSeriesCentre/Wavelet.lean), [WaveletLimit.lean](../../lean/Conjectures/TaylorSeriesCentre/WaveletLimit.lean) and [Transfer.lean](../../lean/Conjectures/TaylorSeriesCentre/Transfer.lean): Lemma 1.
- [FiniteSets.lean](../../lean/Conjectures/TaylorSeriesCentre/FiniteSets.lean): Theorem 1.
- [Points.lean](../../lean/Conjectures/TaylorSeriesCentre/Points.lean): Lemma 3.
- [Kernel.lean](../../lean/Conjectures/TaylorSeriesCentre/Kernel.lean), [LogSums.lean](../../lean/Conjectures/TaylorSeriesCentre/LogSums.lean), [Moments.lean](../../lean/Conjectures/TaylorSeriesCentre/Moments.lean) and [Stage.lean](../../lean/Conjectures/TaylorSeriesCentre/Stage.lean): Lemma 4.
- [Product.lean](../../lean/Conjectures/TaylorSeriesCentre/Product.lean), [StageChoice.lean](../../lean/Conjectures/TaylorSeriesCentre/StageChoice.lean) and [Univalent.lean](../../lean/Conjectures/TaylorSeriesCentre/Univalent.lean): Theorem 2.
