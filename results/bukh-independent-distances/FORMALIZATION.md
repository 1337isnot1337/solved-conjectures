# Lean formalization of the three-dimensional finite construction

The target is [Bukh's question, p. 21 before Theorem 22](https://arxiv.org/pdf/math/0703856#page=21): whether $`k`$ forbidden distances that are algebraically independent over the rationals give a chromatic number bounded in terms of the dimension alone. The Lean development formalizes the [self-contained finite construction](finite.md) and answers the question negatively in $`\mathbb R^3`$ and in every higher dimension. All submodules live under [`lean/Conjectures/BukhIndependentDistances/`](../../lean/Conjectures/BukhIndependentDistances/); the entry file is [`lean/Conjectures/BukhIndependentDistances.lean`](../../lean/Conjectures/BukhIndependentDistances.lean).

## Statements

The distance graph `BukhIndependentDistances.distGraph n D` on `EuclideanSpace ℝ (Fin n)` joins two distinct points when their distance lies in the set `D`. Colourings use Mathlib's `SimpleGraph.Colorable`, and finite point sets use `SimpleGraph.induce`.

* `BukhIndependentDistances.exists_finite_not_colorable`: for every $`q`$ there are $`k`$ positive reals, algebraically independent over $`\mathbb Q`$, and a finite set of points of $`\mathbb R^3`$ whose distance graph is not $`q`$-colourable.
* `BukhIndependentDistances.bukh_question_false_finite`: no constant bounds the colouring number of these finite distance graphs in $`\mathbb R^3`$ for all $`k`$.
* `BukhIndependentDistances.bukh_question_false`: the same for the distance graph of the whole space $`\mathbb R^3`$.
* `BukhIndependentDistances.bukh_question_false_dim`: the same for $`\mathbb R^n`$ whenever $`n\ge3`$, by zero padding.

**Lean excerpt**

```lean
theorem exists_finite_not_colorable (q : ℕ) :
    ∃ (k : ℕ) (D : Fin k → ℝ), (∀ i, 0 < D i) ∧ AlgebraicIndependent ℚ D ∧
      ∃ P : Finset (EuclideanSpace ℝ (Fin 3)),
        ¬ ((distGraph 3 (Set.range D)).induce (P : Set (EuclideanSpace ℝ (Fin 3)))).Colorable q

theorem bukh_question_false_dim (n : ℕ) (hn : 3 ≤ n) :
    ¬ ∃ C : ℕ, ∀ (k : ℕ) (D : Fin k → ℝ), (∀ i, 0 < D i) → AlgebraicIndependent ℚ D →
      (distGraph n (Set.range D)).Colorable C
```

## What is formalized

Every step of [finite.md](finite.md) is proved in Lean; no external theorem enters as a hypothesis.

* `Fourier`: the Fourier test of Section 1 (`fourier_test`), via a discrete Fourier transform on a finite cyclic group and the centred colour vectors.
* `Scale`: the scale lemma of Section 3 (`scale_lemma`, at most two exceptional scales, by resonance, adjugates and $`\det B\mid L`$) and the cancellation estimate (`cancel_mean`).
* `Pairing` and `Averages`: the pairing bound $`Q\ge-f(\alpha)-g(\beta)`$ (`Setup.Q_bound`) and the sums of the costs over all scales (`Setup.sum_f_le`, `Setup.sum_g_le`).
* `Signs`: sign vectors with coordinate sum one, the involution $`s\mapsto2e_i-s`$, the random shift and the lattice obstruction (`Setup.lattice_obstruction`).
* `Field` and `Construct`: integer matrices realizing multiplication by $`C\zeta_u`$ and $`C\,\mathrm i c_t\zeta_u`$ in a rational basis of the number field (`field_lattice`), and the explicit parameters $`\epsilon=(100q)^{-2}`$, $`|U|=2(100q)^4`$, $`m=2(100q)^2`$, $`K=(100q)^4`$, $`J=100q+1`$, together with a scale base $`L`$ and an odd $`N`$ chosen large enough, satisfying every hypothesis (`construct`). Here $`K`$ is the resonance threshold of the scale lemma, and `construct` checks the cancellation condition $`1/|U|+1/(2K)\le\epsilon^2`$ for it.
* `Indep`: algebraically independent reals in prescribed open intervals (`exists_algIndep`), by countability of the algebraic closure.
* `Geometry` and `Main`: the linear map to $`\mathbb C\times\mathbb R=\mathbb R^3`$ and the step length $`|T(v+g)-T(v)|^2=2t_ir_i^2=D_i^2`$ (`Setup.dist_T_shift`), then the final theorems.

The final error budget is checked in Lean in the form

```math
 \left(\left(2\epsilon+\sqrt{2/m+\epsilon}\right)J+4\right)\cdot4q\le J,
```

not in the form $`(k/b)(\epsilon+\sqrt{2\epsilon}+4/J)\lt1/(2q)`$ displayed in Section 4 of [finite.md](finite.md). The Lean form arises from the way `Setup.sum_f_le` and `Setup.sum_g_le` bound the total cost over the $`J`$ scales, and it is what `Setup.lattice_obstruction` consumes. Both forms serve the same purpose, and the difference affects only the internal proof route: the four final theorems carry no hypotheses.

## What is not formalized

The planar argument, the transfer theorem, the exact exponential rate $`m^{-k}`$, and the four- and three-dimensional sign arguments with linear bounds are not covered. They depend on external rigidity or density theorems. The planar case $`n=2`$ of the question is therefore not part of this formalization. The Lean statements give unboundedness, not the quantitative colour counts of the other notes. The formalization therefore covers only part of the headline result of the [landing page](README.md), which treats every dimension $`d\ge2`$ and the exact rate; the appropriate catalogue status is partial Lean verification.

## Checks

`lake build Conjectures.BukhIndependentDistances` succeeds under the pinned toolchain, and every submodule compiles with `-DwarningAsError=true`. The development uses no `sorry`, custom axioms or native computation. Each of the four final theorems depends only on `propext`, `Classical.choice` and `Quot.sound`.
