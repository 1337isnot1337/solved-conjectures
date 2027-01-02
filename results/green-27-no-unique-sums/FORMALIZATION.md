# Lean formalization of the lower bound for sets without unique sums

**Status: partial.** The main lower bound is proved in Lean only from one explicit hypothesis, `Green27NoUniqueSums.CoordinateConstruction`. That hypothesis is a claim of the written note itself: the output of the probabilistic construction in Sections 2–6 of the [proof](proof.md). It is not a published theorem. We judged a formalization of that construction out of reach for this effort, and no other route to the bound avoids it. It is a long argument with many implicit constants ("a sufficiently large fixed constant", "positive proportions"), and its probabilistic and forest steps would need a much larger development. Every other step is proved: Section 1, the sampling estimates (3)–(5), the parameter identities, and the final deduction of the two displayed bounds. These proofs use no `sorry` and no custom axioms, and their only transitive axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/Green27NoUniqueSums.lean), with submodules in [Main](../../lean/Conjectures/Green27NoUniqueSums/Main.lean), [DetTest](../../lean/Conjectures/Green27NoUniqueSums/DetTest.lean), [Rectangle](../../lean/Conjectures/Green27NoUniqueSums/Rectangle.lean), [Bounds](../../lean/Conjectures/Green27NoUniqueSums/Bounds.lean), [DetCore](../../lean/Conjectures/Green27NoUniqueSums/DetCore.lean), [Basic](../../lean/Conjectures/Green27NoUniqueSums/Basic.lean), [Sampling](../../lean/Conjectures/Green27NoUniqueSums/Sampling.lean) and [Params](../../lean/Conjectures/Green27NoUniqueSums/Params.lean)

## Definitions

* `Admissible A` for a finite set `A` in an additive group: `A` is nonempty, and every unordered pair `s(a, b)` of elements of `A` has a different unordered pair `s(c, d)` of elements of `A` with `c + d = a + b`. Pairs with a repeated element are included, and pairs are Mathlib's `Sym2`.
* `IsMinimalAdmissible A`: admissible, and no proper subset is admissible.
* `m p`: the least cardinality of an admissible subset of `ZMod p` with at least two elements. For an odd prime this minimum is attained (`admissible_univ`, `exists_admissible_card_eq_m`).
* `RowSystem A`: for every unordered pair of elements of `A`, a different unordered pair of elements of `A` with the same sum. The note takes a sum-preserving bijection without fixed points. Every result below holds for an arbitrary row system, so in particular for such a bijection.

## Proved without hypotheses

* `rigidity`: on an inclusion-minimal admissible set, every solution of the row equations with values in an ordered field is constant.
* `prime_le_four_pow`: an inclusion-minimal admissible `A ⊆ ZMod p` with $`n`$ elements has $`p\le 4^{n-1}`$. Consequently `prime_le_four_pow_m` gives $`p\le 4^{m(p)}`$ for odd primes.
* `rectangle_fact`: let `B, D ⊆ A` be disjoint and nonempty with $`\lvert B\rvert+\lvert D\rvert\lt\log_2 p`$. Then some pair `s(b, d)` with `b ∈ B`, `d ∈ D` has a row image that is not of the form `s(c, e)` with `c ∈ B`, `e ∈ D`.
* `determinant_test`: let `A` be inclusion-minimal admissible with `0 ∈ A`. The marks are indexed by a finite type `J`. Each mark is a copy of a label `lab j ∈ A` and lies in one of three lists `lst j`. Suppose each `a ∈ A` equals $`\sum_j f_a(j)\,\mathrm{lab}(j)`$ in `ZMod p` and the coefficient mass of $`f_a`$ in list $`V`$ is at most $`H_V\ge 1`$. Then

```math
\log p\le\sum_{V}\lvert V\rvert\log(7H_V).
```

The note states this with $`6H_V`$. Its argument bounds the coefficient mass of each scaled row by $`4`$ in each list, which gives squared Euclidean norm at most $`3\cdot 4^2=48`$ and not $`36`$. We therefore prove the test with $`7\gt\sqrt{48}`$. This changes only an absolute constant.
* The sampling estimates of Section 3. A bipartite multigraph has edges `E`, endpoints in `X` and `Y`, and colors. The two sides are sampled independently with probabilities $`P`$ and $`Q`$; two copies of the same objects are still tested independently. Set $`M=PQ\lvert E\rvert`$.
  * `expect_cntY`: the expected number of sampled edges, counted with multiplicity, is $`M`$.
  * `variance_bound` and `variance_ratio_bound`: estimate (3), $`\mathop{\mathrm{Var}}Y/M^2\le d/M+D_1/(P\lvert E\rvert)+D_2/(Q\lvert E\rvert)`$.
  * `color_moment_bound`: estimate (4), $`\mathbb E\sum_c Y_c^2\le M(d'+QD_1'+PD_2'+PQF)`$.
  * `colors_reached`: estimate (5). If the right side of (3) is at most $`1/16`$, then with probability at least $`1/2`$ at least $`M/(16(d'+QD_1'+PD_2'+PQF))`$ colors are reached.
* `budget_identities`: $`U=\sqrt n\,r`$, $`G=n/r`$ and $`UG=n^{3/2}`$. `params_nine` proves the identities (9), $`1/(aq)=\sqrt{m/q}=ma`$, and also $`ma^2=1/q`$, $`maq=\sqrt{mq}`$ and $`q^{-2}\le ma`$ when $`mq^3\ge1`$. `schedule_ratio`, `schedule_first_term` and `schedule_T_term` prove the three identities used in Section 5.3.

The Hadamard inequality comes from the shared module [DiscriminantsAndCapacity.Determinant](../../lean/Conjectures/DiscriminantsAndCapacity/Determinant.lean). The common determinant step is `prime_sq_le`: an integer matrix whose only rational kernel vector is zero, but which has a nonzero kernel vector modulo `p`, has a nonsingular square row submatrix with determinant divisible by `p`.

## Proved from the hypothesis

The hypothesis `CoordinateConstruction` gives absolute constants $`C\gt0`$ and $`N_0`$ with the following property. Let `A ⊆ ZMod p` be inclusion-minimal admissible with `0 ∈ A`, $`n=\lvert A\rvert\ge N_0`$ and $`\log p\ge\sqrt n`$. Then there are marks in three lists, integer forms correct in `ZMod p` and heights within the budgets of Section 1:

```math
\begin{array}{ll}
\lvert S\rvert\le C\,r\log L, & \log(2H_S)\le C L^6,
\\ \lvert T\rvert\le C\sqrt U, & \log(2H_T)\le C L,
\\ \lvert W\rvert\le C\sqrt n\,(\log L)^2, & \log(2H_W)\le C(\log L)^2,
\end{array}
```

where $`L=\log n`$, $`r=\sqrt n/L^6`$ and $`U=n/L^6`$. The normalisations $`0\in A`$ and $`\log p\ge\sqrt n`$ are the ones the note makes at the start of Section 1.

* `log_le_of_coordinateConstruction` (the Theorem): there are absolute constants $`K\gt0`$ and $`N_1`$ such that every inclusion-minimal admissible `A ⊆ ZMod p` with $`n\ge N_1`$ elements satisfies $`\log p\le K\sqrt n\,(\log\log n)^4`$.
* `m_lower_bound_of_coordinateConstruction` (the README bound): there are $`c\gt0`$ and $`P_0`$ such that every prime $`p\ge P_0`$ satisfies

```math
m(p)\ge \frac{c(\log p)^2}{(\log\log\log p)^8}.
```

**Lean excerpt**

```lean
theorem m_lower_bound_of_coordinateConstruction (hC : CoordinateConstruction) :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p →
      c * Real.log p ^ 2 / Real.log (Real.log (Real.log p)) ^ 8 ≤ m p
```

## Not covered

* The construction of Sections 2–6: blocks and concentration (equation (1)), the four index types and the steps (6) and (7), group growth (equation (2)), and the exceptional phases (equation (8)). It enters only through `CoordinateConstruction`.
* The finite checks in the two scripts. The forest, cycling, signed-path and classification checks concern steps inside the construction.
* The cited results of He, Hou and Yang, Bedert, Cao and Yuan, Li and Watson. The proof does not use them as formal inputs; they appear only as context for the claim.
