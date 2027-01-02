# Lean formalization of the simplex minimum for augmented Chow polynomials

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the partial Lean proof in [#4030](https://github.com/1337isnot1337/solved-conjectures/pull/4030) with Claude Opus 5.6. Claude and Cinna Davis wrote the [original proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/augmented-chow-simplex-minimum/PROOF.md).

The Lean proof covers Theorem A, Corollary B and Lemmas 1 to 7 of the [written proof](PROOF.md). It assumes one published theorem, [Karu's relative hard Lefschetz theorem](https://arxiv.org/abs/1710.06468), as the explicit hypothesis `KaruRHL`. So the formalization is partial. The other cited theorems are proved in Lean.

[Main Lean file](../../lean/Conjectures/AugmentedChowSimplexMinimum.lean). All declarations are in the namespace `AugmentedChowSimplexMinimum`. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Main theorems

All statements are for polytopes of every dimension in Euclidean spaces of any dimension. The pairing makes the words in $`c`$ and $`d`$ orthonormal. The polynomial `gpoly k m` is $`g_m^k`$.

**Theorem A** is `theoremA` in [TheoremA.lean](../../lean/Conjectures/AugmentedChowSimplexMinimum/TheoremA.lean). Let $`P`$ be an $`n`$-polytope with a vertex $`V`$. Let $`Q`$ be a polytope whose face lattice is the interval above $`V`$, $`R`$ a pyramid over $`Q`$ and $`D`$ an $`n`$-simplex. Then for every word $`w`$ of degree at most $`n`$, $`k=n-|w|`$ and every $`m`$

```math
\langle g_m^k\,w,\Phi_D\rangle\ \le\ \langle g_m^k\,w,\Phi_R\rangle\ \le\ \langle g_m^k\,w,\Phi_P\rangle .
```

`theoremA_simplex` is the comparison of $`D`$ with $`P`$ alone. `theoremA_polar` is the same inequality for $`w\,(g_m^k)^*`$, where the star reverses words. For $`n\ge1`$ polytopes $`Q`$, $`R`$ and $`D`$ as above exist by `exists_vertexFigure_pyramid` and `exists_simplex`. For $`n=0`$ the vertex figure is empty, which `Polytope` does not allow, and only the comparison of $`D`$ with $`P`$ applies.

**Corollary B** is `corollaryB_left` and `corollaryB_right` in [CorollaryB.lean](../../lean/Conjectures/AugmentedChowSimplexMinimum/CorollaryB.lean). If `γP` and `γD` are the $`\gamma`$-coefficients of the left, or of the right, augmented Chow polynomials of an $`n`$-polytope and of an $`n`$-simplex, then `γD q ≤ γP q` for all `q`.

**Lean excerpt**

```lean
theorem corollaryB_right (hK : KaruRHL) {N : ℕ} (P : Polytope N) {M : ℕ} (D : Polytope M)
    (hD : IsSimplex D P.dim) {γP γD : ℕ → ℝ}
    (hP : IsGamma (P.dim + 1) (rightAugChow P) γP)
    (hγ : IsGamma (P.dim + 1) (rightAugChow D) γD) (q : ℕ) :
    γD q ≤ γP q
```

Further results with the hypothesis `KaruRHL`:

- `gamma_nonneg`: both sequences of $`\gamma`$-coefficients exist and are nonnegative.
- `left_ge_pyramid` and `right_ge_pyramid`: the $`\gamma`$-coefficients of the left polynomial are at least those of the pyramid over any vertex figure. Those of the right polynomial are at least those of the pyramid over any facet.
- `cdIndex_simplex_le`: the simplex minimises every coefficient of the $`\mathbf{cd}`$-index, the theorem of Billera and Ehrenborg.
- `toricG_nonneg`: the toric $`g`$-numbers of a polytope are nonnegative, Karu's earlier theorem.

Results without any hypothesis:

- `simplex_table`: the table of $`\gamma`$-coefficients of the simplices of dimension 2, 3, 4 and 5 in the README, for both polynomials.
- `isGamma_left` and `isGamma_right`: the $`\gamma`$-coefficients of both polynomials exist and are linear functions of the $`\mathbf{cd}`$-index.
- `ehrenborg_lifting` in [Lifting.lean](../../lean/Conjectures/AugmentedChowSimplexMinimum/Lifting.lean): Ehrenborg's lifting theorem. If $`\langle H,\Phi_Q\rangle\ge0`$ for all $`k`$-polytopes $`Q`$, $`u`$ does not end in $`c`$ and $`v`$ does not begin with $`c`$, then $`\langle uHv,\Phi_P\rangle\ge0`$ for all polytopes $`P`$ of dimension $`|u|+k+|v|`$.
- `ehrenborg_lifting_shelling`: statement (b) in the proof of that theorem. For $`v\ne1`$ and a line shelling of $`P`$ the pairings with the semisuspensions of the initial segments are nonnegative and weakly increasing, and the last one is at most the pairing with $`P`$.

## What the definitions model

- `Polytope N` is the convex hull of a nonempty finite set of points in Euclidean space. It need not have full dimension. `Face P` is the set of its exposed subsets with the empty set and $`P`$, ordered by inclusion. `isEulerian_face` proves that this lattice is Eulerian.
- `IsSimplex` is the convex hull of $`n+1`$ affinely independent points. `IsPyramid` adds an apex outside the affine hull of the base.
- `cdIndex P` is defined by Stanley's recursion over the faces. `abIndex_eq_cdx` proves that the substitution $`c=a+b`$, $`d=ab+ba`$ gives the usual $`\mathbf{ab}`$-index, a sum over chains.
- `toricG` is the toric $`g`$-polynomial, by its usual recursion. `pair_gpoly_cdIndex` proves that the pairing of $`g_m^k`$ with the $`\mathbf{cd}`$-index of a $`k`$-polytope is its toric $`g`$-number with index $`m`$.
- `chowH` is the Eulerian Chow function $`H`$. The theorems `chowH_mul_epsBar` and `epsBar_mul_chowH` prove that $`-H`$ is the inverse of the reduced Eulerian kernel. The left and right Kazhdan–Lusztig–Stanley functions are the toric $`g`$-polynomials of the poset and of its dual, `toricG` and `rightG`. With them `leftAugChow` is $`g^{\mathrm{rev}}H`$ and `rightAugChow` is $`Hf^{\mathrm{rev}}`$.
- `IsGamma d p γ` says that $`p=\sum_q\gamma_q\,t^q(1+t)^{d-2q}`$ over $`0\le q\le d/2`$ and that $`\gamma_q=0`$ for larger $`q`$. `IsGamma.unique` proves that $`p`$ determines $`\gamma`$.

## The hypothesis

`KaruRHL` is defined in [Fan.lean](../../lean/Conjectures/AugmentedChowSimplexMinimum/Fan.lean). It is the consequence of Karu's Theorem 1.1 for dimensions of graded vector spaces. Let a fan $`\hat\Sigma`$, rational or not, subdivide a fan $`\Sigma`$, and let there be a piecewise linear function on $`\hat\Sigma`$ that is strictly convex over each cone of $`\Sigma`$. Then there are polynomials $`\lambda_\sigma`$, one for each cone of $`\Sigma`$, with these properties. Their coefficients are nonnegative, symmetric about $`\dim\sigma/2`$ and increasing up to the middle, and for each cone $`\sigma`$ of $`\Sigma`$

```math
\sum_{\tau\in\hat\Sigma,\ \tau\subseteq\sigma}g(\tau)\,(t-1)^{\dim\sigma-\dim\tau}
=\sum_{\tau\le\sigma}\lambda_\tau\,t^{\dim\sigma-\dim\tau}\,g([\tau,\sigma])(1/t).
```

The passage from the decomposition of sheaves to this identity, described in the proof of Lemma 3, is part of the hypothesis. The Lean proof constructs the two fans at a vertex and the convex function (`isSubdivision_away`, `relStrictlyConvex_vgauge`) and deduces Lemma 3, `locH_vertex`.

## The steps of the written proof

| Statement | Lean |
|---|---|
| Lemma 1 | `toricG_eq_gam` |
| Lemma 2 | `lemma_two` |
| Corollary 2 | `pyr_gam`, `ellf_mul_nonneg` |
| Lemma 3 | `locH_vertex` |
| Lemma 4 | `three_two` |
| Lemma 5 | `four_one`, `four_two` |
| Lemma 6 | `CNN_Dcl`, `NN_Dcl_top` |
| Lemma 7 | `pyr_sfx`, `five_two` |
| Reduction in Section 6 | `NN_reduction` |
| Nonnegativity in Section 6 | `NN_cdIndex` |
| Coproduct and pyramid formula | `IsEulerian.coproduct`, `cdx_pyramid` |
| Vertex stars, Corollary 4.4 of Billera and Ehrenborg | `Dcl_eq_star` |

Some arguments differ from the written ones. The first part of Lemma 6 is deduced from its second part, equation (4.2) and the reduction in Section 6, not from Stanley's inequality. Karu's earlier theorem on toric $`g`$-numbers is not assumed: it is proved together with the first inequality of Theorem A, by induction on the dimension. Ehrenborg's theorem is proved by induction on the dimension with Lemma 4.2 of Billera and Ehrenborg, `semi_step`. Corollary B is first proved for the left polynomial. The functionals for its $`\gamma`$-coefficients come from a recursion, `gaug`, in place of Proposition 6.8 of Faustini, Ferroni and Piazza. The right polynomial follows with the polar polytope, `exists_polar` and `rightAugChow_polar`.

## Not covered

- The proof of Karu's relative hard Lefschetz theorem.
- The remark that the $`\mathbf{cd}`$-indices of $`k`$-polytopes span all $`\mathbf{cd}`$-polynomials of degree $`k`$, so that $`g_m^k`$ is the only polynomial with its defining property.
- Proposition 6.8 and equation (11) of Faustini, Ferroni and Piazza in their original form.
- The finite tests of the program `check_simplex.py`, apart from the table for simplices.
- Ehrenborg's Conjecture 6.1 and the counterexample for Gorenstein\* posets, which the remarks only mention.
