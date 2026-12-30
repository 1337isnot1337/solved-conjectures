import Conjectures.SymmetricProjections.Planar
import Conjectures.SymmetricProjections.Smooth
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Bodies with completely symmetric projections

A convex body has a complete symmetry if it is preserved up to translations by a group of linear
isometries for which balls are the only invariant centred ellipsoids (`CompleteSymmetry`).
Myroshnychenko, Ryabogin and Saroglou asked in Question 1.1 of arXiv:2609.27192 whether a convex
body in `ℝ^n` is a ball if all its projections to `j`-dimensional subspaces have a complete symmetry,
where `2 ≤ j ≤ n - 1`.

* `theorem_1`: the answer is yes if `j ≥ 3`.
* `planar_counterexample`: the answer is no if `j = 2`, for every `n ≥ 3`.
* `question_1_1`: for `2 ≤ j < n` the implication is true for all convex bodies if and only if
  `3 ≤ j`.
* `question_4_6`: for `n ≥ 3` the hypothesis for the projections of all dimensions from 2 to `n - 1`
  forces a ball if and only if `4 ≤ n`.

The proofs do not assume any theorem that is not proved here or in Mathlib.
-/

open Set
open scoped RealInnerProductSpace

namespace SymmetricProjections

/-- **Theorem 1.** Let `3 ≤ j ≤ n - 1` and let `K ⊂ ℝ^n` be a convex body. If the projection of `K`
to every `j`-dimensional subspace has a complete symmetry, then `K` is a Euclidean ball. Here `K` is
a nonempty compact convex set, and the radius may be 0. -/
theorem theorem_1 {n j : ℕ} (hj : 3 ≤ j) (hjn : j < n) (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h : ∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ P = j →
      CompleteSymmetry (proj P (K : Set (EuclideanSpace ℝ (Fin n))))) :
    ∃ (b : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 ≤ r ∧
      (K : Set (EuclideanSpace ℝ (Fin n))) = Metric.closedBall b r :=
  body_ball hj (by rwa [finrank_euclideanSpace_fin]) K h

/-- Theorem 1 for bodies with nonempty interior: the radius is positive. -/
theorem theorem_1_of_interior {n j : ℕ} (hj : 3 ≤ j) (hjn : j < n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (h : ∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ P = j →
      CompleteSymmetry (proj P (K : Set (EuclideanSpace ℝ (Fin n))))) :
    ∃ (b : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧
      (K : Set (EuclideanSpace ℝ (Fin n))) = Metric.closedBall b r := by
  obtain ⟨b, r, hr, hb⟩ := theorem_1 hj hjn K h
  refine ⟨b, r, hr.lt_of_ne ?_, hb⟩
  rintro rfl
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [hb, Metric.closedBall_zero, interior_singleton] at hK
  exact not_nonempty_empty hK

/-- **The counterexample for `j = 2`.** Let `n ≥ 3` and `0 < ε ≤ 1/12`. There is a convex body in
`ℝ^n` with nonempty interior whose support function on the unit sphere is `1 + ε x₀ x₁ x₂`. It is not
a ball, and each of its projections to planes is a translate of a completely symmetric set. -/
theorem planar_counterexample {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 12) :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty ∧
      (∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → supp (K : Set (EuclideanSpace ℝ (Fin n))) x =
        1 + ε * (x ⟨0, by omega⟩ * x ⟨1, by omega⟩ * x ⟨2, by omega⟩)) ∧
      (¬ ∃ (b : EuclideanSpace ℝ (Fin n)) (r : ℝ),
        (K : Set (EuclideanSpace ℝ (Fin n))) = Metric.closedBall b r) ∧
      ∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ P = 2 →
        ∃ s : P, CompletelySymmetric
          ((fun x => x + s) '' proj P (K : Set (EuclideanSpace ℝ (Fin n)))) := by
  have he := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.comp (Fin.castLE hn)
    (Fin.castLE_injective hn)
  obtain ⟨K, h1, h2, h3, h4⟩ := planar_example he hε hε'
  refine ⟨K, h1, fun x hx => ?_, h3, h4⟩
  rw [h2 x hx]
  simp only [Function.comp_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
    map_one, one_mul]
  rfl

/-- **The answer to Question 1.1.** Let `2 ≤ j ≤ n - 1`. The statement that every convex body in
`ℝ^n` whose projections to all `j`-dimensional subspaces have a complete symmetry is a Euclidean
ball is true if and only if `3 ≤ j`. -/
theorem question_1_1 {n j : ℕ} (hj : 2 ≤ j) (hjn : j < n) :
    (∀ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty →
      (∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ P = j →
        CompleteSymmetry (proj P (K : Set (EuclideanSpace ℝ (Fin n))))) →
      ∃ (b : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧
        (K : Set (EuclideanSpace ℝ (Fin n))) = Metric.closedBall b r) ↔ 3 ≤ j := by
  refine ⟨fun h => ?_, fun h3 K hK h => theorem_1_of_interior h3 hjn K hK h⟩
  by_contra! hj3
  obtain rfl : j = 2 := by omega
  obtain ⟨K, h1, -, h2, h4⟩ := planar_counterexample (n := n) (by omega) (ε := 1 / 12)
    (by norm_num) le_rfl
  obtain ⟨b, r, -, hb⟩ := h K h1 fun P hP => (h4 P hP).elim fun s hs => hs.completeSymmetry
  exact h2 ⟨b, r, hb⟩

/-- **The answer to Question 4.6 of the 2016 paper.** Let `n ≥ 3`. The statement that every convex
body in `ℝ^n` whose projections to all subspaces of dimension 2 to `n - 1` are translates of
completely symmetric sets is a Euclidean ball is true if and only if `4 ≤ n`. -/
theorem question_4_6 {n : ℕ} (hn : 3 ≤ n) :
    (∀ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty →
      (∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)), 2 ≤ Module.finrank ℝ P →
        Module.finrank ℝ P < n → ∃ s : P, CompletelySymmetric
          ((fun x => x + s) '' proj P (K : Set (EuclideanSpace ℝ (Fin n))))) →
      ∃ (b : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧
        (K : Set (EuclideanSpace ℝ (Fin n))) = Metric.closedBall b r) ↔ 4 ≤ n := by
  constructor
  · intro h
    by_contra! hn4
    obtain rfl : n = 3 := by omega
    obtain ⟨K, h1, -, h2, h4⟩ := planar_counterexample (n := 3) le_rfl (ε := 1 / 12)
      (by norm_num) le_rfl
    obtain ⟨b, r, -, hb⟩ := h K h1 fun P hP hP' => h4 P (by omega)
    exact h2 ⟨b, r, hb⟩
  · intro hn4 K hK h
    refine theorem_1_of_interior (j := n - 1) (by omega) (by omega) K hK fun P hP => ?_
    obtain ⟨s, hs⟩ := h P (by omega) (by omega)
    exact hs.completeSymmetry

section Extra

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The full orthogonal group of a nonzero space is complete. -/
theorem complete_top [Nontrivial F] : Complete (⊤ : Subgroup (F ≃ₗᵢ[ℝ] F)) := by
  refine Irreducible.complete fun W hW => ?_
  by_cases hb : W = ⊥
  · exact Or.inl hb
  refine Or.inr (eq_top_iff.2 fun y _ => ?_)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have h1 : ‖(‖y‖ / ‖x‖) • x‖ = ‖y‖ := by
    rw [norm_smul, norm_div, norm_norm, norm_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx0)]
  have h2 := hW (ℝ ∙ ((‖y‖ / ‖x‖) • x - y))ᗮ.reflection trivial _ (W.smul_mem (‖y‖ / ‖x‖) hx)
  rwa [Submodule.reflection_sub h1] at h2

/-- The trivial group is not complete in a space of dimension at least 2. -/
theorem not_complete_bot (h : 2 ≤ Module.finrank ℝ F) :
    ¬ Complete (⊥ : Subgroup (F ≃ₗᵢ[ℝ] F)) := by
  intro hc
  have : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨x, hx⟩ := exists_ne (0 : F)
  have h1 := finrank_span_singleton (K := ℝ) hx
  rcases hc.irreducible (Submodule.span ℝ {x}) (fun φ hφ y hy => by
    rw [Subgroup.mem_bot.1 hφ]; exact hy) with h2 | h2
  · rw [h2, finrank_bot] at h1; omega
  · rw [h2, finrank_top] at h1; omega

/-- The orthogonal projection of a closed ball to a subspace is a closed ball. -/
theorem proj_closedBall (W : Submodule ℝ F) (b : F) (r : ℝ) :
    proj W (Metric.closedBall b r) = Metric.closedBall (W.orthogonalProjectionOnto b) r := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_closedBall_iff_norm] at hy ⊢
    rw [← map_sub]
    exact (W.norm_orthogonalProjectionOnto_apply_le _).trans hy
  · intro hz
    rw [mem_closedBall_iff_norm] at hz
    refine ⟨b + ((z - W.orthogonalProjectionOnto b : W) : F), ?_, ?_⟩
    · rw [mem_closedBall_iff_norm, add_sub_cancel_left]; exact hz
    · rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]; abel

/-- Every projection of a closed ball to a nonzero subspace has a complete symmetry. -/
theorem completeSymmetry_proj_closedBall (W : Submodule ℝ F) (hW : 0 < Module.finrank ℝ W)
    (b : F) (r : ℝ) : CompleteSymmetry (proj W (Metric.closedBall b r)) := by
  have : Nontrivial W := Module.nontrivial_of_finrank_pos hW
  refine ⟨⊤, complete_top, fun φ _ => ?_⟩
  rw [proj_closedBall]
  set c := W.orthogonalProjectionOnto b
  refine ⟨c - φ c, ?_⟩
  rw [← image_image (g := fun x => x + (c - φ c)) (f := φ), φ.image_closedBall]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_closedBall_iff_norm] at hy ⊢
    rwa [show y + (c - φ c) - c = y - φ c by abel]
  · intro hx
    refine ⟨x - (c - φ c), ?_, by simp⟩
    rw [mem_closedBall_iff_norm] at hx ⊢
    rwa [show x - (c - φ c) - φ c = x - c by abel]

/-- Theorem 1 with its converse: for `3 ≤ j < n` a convex body in `ℝ^n` is a Euclidean ball if and
only if its projections to all `j`-dimensional subspaces have a complete symmetry. -/
theorem theorem_1_iff {n j : ℕ} (hj : 3 ≤ j) (hjn : j < n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    (∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ P = j →
      CompleteSymmetry (proj P (K : Set (EuclideanSpace ℝ (Fin n))))) ↔
    ∃ (b : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 ≤ r ∧
      (K : Set (EuclideanSpace ℝ (Fin n))) = Metric.closedBall b r := by
  refine ⟨theorem_1 hj hjn K, ?_⟩
  rintro ⟨b, r, -, hb⟩ P hP
  rw [hb]
  exact completeSymmetry_proj_closedBall P (by omega) b r

end Extra

end SymmetricProjections
