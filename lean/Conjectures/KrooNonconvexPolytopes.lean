import Conjectures.KrooNonconvexPolytopes.Example
import Conjectures.KrooNonconvexPolytopes.Existence
import Conjectures.KrooNonconvexPolytopes.Reentrant

/-!
# Exceptional zero sets of polytopes that are not convex

Let `K = -K` be a star-like polytope in `ℝ ^ d` that is not convex, and let `Z(K)` be the set of
boundary points at which every uniform limit of sums `h_n + h_{n+1}` of homogeneous polynomials
vanishes. A. Kroó asked whether `Z(K)` is the union of the inner facets of `K` (*Homogeneous
polynomial approximation on convex and star like domains*, Dolomites Research Notes on
Approximation 16 (2023), Section 5, Problem 6).

* `exists_innerFacet_point_notMem_zeroSet` (Theorem 1) and `kroo_problem_six`: the answer is no in
  every dimension `d ≥ 2`.
* `zeroSet_mem_nhdsWithin` (Theorem 2): `Z(K)` contains a neighbourhood in the boundary of every
  point near which the gauge is the minimum of two different linear functionals with value `1` at
  the point.
* `log_abs_eval_zero_le` and `mean_log_eq_integral` (Lemma 4), `quad_zero_lt_one` (Lemma 3).
* `exists_reentrant_point`: points as in Theorem 2 exist on every star-like polytope that is not
  convex. This file deduces that `Z(K)` is never contained in a finite union of affine subspaces of
  dimension at most `d - 2` (`zeroSet_not_subset_codim_two`).
* `planar_example`: the neighbourhood in Theorem 2 cannot be replaced by the union of the adjacent
  facets.

The proof follows `results/kroo-nonconvex-polytopes/PROOF.md`.
-/

open Set Filter Topology MeasureTheory

namespace KrooNonconvexPolytopes

/-- On every star-like polytope that is not convex, `Z(K)` contains a neighbourhood of some
boundary point in the boundary. -/
theorem exists_zeroSet_mem_nhdsWithin {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsStarLike K)
    (hP : IsPolytope K) (hconv : ¬ Convex ℝ K) :
    ∃ v ∈ frontier K, zeroSet K ∈ 𝓝[frontier K] v := by
  obtain ⟨v, hv, l₁, l₂, hne, h1, h2, h⟩ := exists_reentrant_point hK hP hconv
  exact ⟨v, hv, zeroSet_mem_nhdsWithin hK hv l₁ l₂ hne h1 h2 h⟩

/-- An affine subspace of codimension at least two lies in a proper linear subspace. -/
lemma exists_submodule_ge {d : ℕ} (W : AffineSubspace ℝ (Fin d → ℝ))
    (hW : Module.finrank ℝ W.direction + 2 ≤ d) :
    ∃ V : Submodule ℝ (Fin d → ℝ), V ≠ ⊤ ∧ ∀ x ∈ W, x ∈ V := by
  rcases (W : Set (Fin d → ℝ)).eq_empty_or_nonempty with h | ⟨a, ha⟩
  · refine ⟨⊥, fun htop ↦ ?_, fun x hx ↦ ?_⟩
    · have := congrArg (fun V : Submodule ℝ (Fin d → ℝ) ↦ Module.finrank ℝ V) htop
      simp at this
      omega
    · have : x ∈ (W : Set (Fin d → ℝ)) := hx
      rw [h] at this
      exact absurd this (notMem_empty x)
  · refine ⟨W.direction ⊔ Submodule.span ℝ {a}, fun htop ↦ ?_, fun x hx ↦ ?_⟩
    · have h1 := Submodule.finrank_add_le_finrank_add_finrank W.direction (Submodule.span ℝ {a})
      have h2 : Module.finrank ℝ (Submodule.span ℝ {a}) ≤ 1 := by
        simpa using finrank_span_le_card (R := ℝ) ({a} : Set (Fin d → ℝ))
      rw [htop, finrank_top, Module.finrank_fin_fun] at h1
      omega
    · rw [← sub_add_cancel x a]
      exact Submodule.add_mem_sup (AffineSubspace.vsub_mem_direction hx ha)
        (Submodule.mem_span_singleton_self a)

/-- For a star-like polytope `K` that is not convex, `Z(K)` is not contained in a finite union of
affine subspaces of dimension at most `d - 2`. In particular it is not the union of the inner
faces of dimension `d - 2`. -/
theorem zeroSet_not_subset_codim_two {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsStarLike K)
    (hP : IsPolytope K) (hconv : ¬ Convex ℝ K) {ι : Type*} [Finite ι]
    (W : ι → AffineSubspace ℝ (Fin d → ℝ))
    (hW : ∀ i, Module.finrank ℝ (W i).direction + 2 ≤ d) :
    ¬ zeroSet K ⊆ ⋃ i, (W i : Set (Fin d → ℝ)) := by
  intro hsub
  obtain ⟨v, hv, hZ⟩ := exists_zeroSet_mem_nhdsWithin hK hP hconv
  have hne : K.Nonempty := ⟨v, hK.isCompact.isClosed.frontier_subset hv⟩
  have hgv := (hK.mem_frontier_iff hne).1 hv
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [gauge_zero] at hgv
    exact zero_ne_one hgv
  choose V hV hWV using fun i ↦ exists_submodule_ge (W i) (hW i)
  have hae : ∀ᵐ x : Fin d → ℝ, ∀ i, x ∉ V i := by
    have : Countable ι := Finite.to_countable
    rw [ae_all_iff]
    exact fun i ↦ compl_mem_ae_iff.2 (Measure.addHaar_submodule volume _ (hV i))
  have hpc := hK.continuous_gauge hne
  have hcont : ContinuousAt (fun x ↦ (gauge K x)⁻¹ • x) v :=
    (hpc.continuousAt.inv₀ (by rw [hgv]; exact one_ne_zero)).smul continuousAt_id
  have h1 : ∀ᶠ x in 𝓝 v, (gauge K x)⁻¹ • x ∈ zeroSet K := by
    rw [mem_nhdsWithin_iff_eventually] at hZ
    have h2 := hcont.eventually (by simpa [hgv] using hZ)
    filter_upwards [h2, isOpen_ne.mem_nhds hv0] with x hx hx0
    exact hx (hK.inv_smul_mem_frontier hne hx0)
  obtain ⟨x, hxV, hx⟩ := (Measure.dense_of_ae hae).inter_nhds_nonempty h1
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hx)
  have hx0 : x ≠ 0 := by rintro rfl; exact hxV i (V i).zero_mem
  exact hxV i (((V i).smul_mem_iff (inv_ne_zero (hK.gauge_pos hne hx0).ne')).1 (hWV i _ hi))

/-! ## The octagon -/

/-- If near the boundary point `v` the set `K` is described by `min l₁ l₂ ≤ 1`, the gauge is
`min l₁ l₂` near `v`. -/
lemma gauge_eventually_eq_min {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsStarLike K)
    {v : Fin d → ℝ} (hv : v ∈ frontier K) (l₁ l₂ : (Fin d → ℝ) →L[ℝ] ℝ) (h1 : l₁ v = 1)
    (h2 : l₂ v = 1) (h : ∀ᶠ y in 𝓝 v, y ∈ K ↔ min (l₁ y) (l₂ y) ≤ 1) :
    ∀ᶠ x in 𝓝 v, gauge K x = min (l₁ x) (l₂ x) := by
  have hne : K.Nonempty := ⟨v, hK.isCompact.isClosed.frontier_subset hv⟩
  have hgv := (hK.mem_frontier_iff hne).1 hv
  have hpc := hK.continuous_gauge hne
  have hμc : Continuous fun x ↦ min (l₁ x) (l₂ x) := l₁.continuous.min l₂.continuous
  have hμv : min (l₁ v) (l₂ v) = 1 := by rw [h1, h2, min_self]
  have hscale : ∀ p : (Fin d → ℝ) → ℝ, Continuous p → p v = 1 →
      (∀ᶠ x in 𝓝 v, 0 < p x) ∧
      ∀ᶠ x in 𝓝 v, ((p x)⁻¹ • x ∈ K ↔ min (l₁ ((p x)⁻¹ • x)) (l₂ ((p x)⁻¹ • x)) ≤ 1) := by
    intro p hp hpv
    refine ⟨continuousAt_const.eventually_lt hp.continuousAt (by rw [hpv]; exact one_pos), ?_⟩
    have hc : ContinuousAt (fun x ↦ (p x)⁻¹ • x) v :=
      (hp.continuousAt.inv₀ (by rw [hpv]; exact one_ne_zero)).smul continuousAt_id
    refine hc.eventually (p := fun y ↦ y ∈ K ↔ min (l₁ y) (l₂ y) ≤ 1) ?_
    simp only [hpv, inv_one, one_smul]
    exact h
  obtain ⟨hp0, hpK⟩ := hscale _ hpc hgv
  obtain ⟨hμ0, hμK⟩ := hscale _ hμc hμv
  have hmin : ∀ (c : ℝ) (x : Fin d → ℝ), 0 < c →
      min (l₁ (c⁻¹ • x)) (l₂ (c⁻¹ • x)) = c⁻¹ * min (l₁ x) (l₂ x) := by
    intro c x hc
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_min_of_nonneg _ _ (inv_pos.2 hc).le]
  filter_upwards [hp0, hpK, hμ0, hμK] with x hp0 hpK hμ0 hμK
  rw [hmin _ _ hp0, ← hK.gauge_le_one_iff hne, gauge_smul_nonneg (inv_pos.2 hp0).le,
    inv_mul_cancel₀ hp0.ne'] at hpK
  rw [hmin _ _ hμ0, ← hK.gauge_le_one_iff hne, gauge_smul_nonneg (inv_pos.2 hμ0).le,
    inv_mul_cancel₀ hμ0.ne'] at hμK
  apply le_antisymm
  · have := hμK.2 le_rfl
    rwa [inv_mul_le_one₀ hμ0] at this
  · have := hpK.1 le_rfl
    rwa [inv_mul_le_one₀ hp0] at this

/-- In the plane the dented box is an octagon with the reentrant vertices `(1, ± 1)`. Both satisfy
the hypothesis of Theorem 2 and lie on the facet `{1} × [-1, 1]`, but this facet is not contained
in `Z(K)`. So the neighbourhood in Theorem 2 cannot be replaced by the union of the adjacent
facets. -/
theorem planar_example (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (![1, σ] ∈ frontier (dentBox 0) ∧ ∃ l₁ l₂ : (Fin 2 → ℝ) →L[ℝ] ℝ, l₁ ≠ l₂ ∧
      l₁ ![1, σ] = 1 ∧ l₂ ![1, σ] = 1 ∧
      ∀ᶠ x in 𝓝 ![1, σ], gauge (dentBox 0) x = min (l₁ x) (l₂ x)) ∧
    ![1, σ] ∈ dentFacet 0 ∧ IsInteriorFacet (dentBox 0) (dentFacet 0) ∧
    ¬ dentFacet 0 ⊆ zeroSet (dentBox 0) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hnorm : ∀ x : Fin 2 → ℝ, ‖(Fin.tail x : Fin 1 → ℝ)‖ = |x 1| := by
    intro x
    refine le_antisymm ?_ (norm_le_pi_norm (Fin.tail x : Fin 1 → ℝ) 0)
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro i
    rw [Subsingleton.elim i 0]
    exact le_rfl
  have hslope : slope 0 = 1 / 4 := by norm_num [slope]
  have hv : (![1, σ] : Fin 2 → ℝ) ∈ frontier (dentBox 0) := by
    refine mem_frontier_dentBox ?_ ?_
    · rw [hnorm]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, hσa]; norm_num
    · rw [hnorm]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, hσa, Matrix.cons_val_zero]
      rw [profile_of_le le_rfl, abs_one]
  refine ⟨⟨hv, ContinuousLinearMap.proj 0, (4 / 3 : ℝ) • ContinuousLinearMap.proj 0 -
    (σ / 3) • ContinuousLinearMap.proj 1, ?_, ?_, ?_, ?_⟩, ?_, isInteriorFacet_dentFacet 0, ?_⟩
  · intro h
    have := congrArg (fun l : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ l ![1, 0]) h
    norm_num at this
  · simp
  · simp only [sub_apply, smul_apply, ContinuousLinearMap.proj_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    linarith
  · refine gauge_eventually_eq_min (isStarLike_dentBox 0) hv _ _ (by simp) ?_ ?_
    · simp only [sub_apply, smul_apply, ContinuousLinearMap.proj_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
      linarith
    · have h0 : ∀ᶠ y : Fin 2 → ℝ in 𝓝 ![1, σ], 0 < y 0 :=
        continuousAt_const.eventually_lt (continuous_apply 0).continuousAt (by simp)
      have h1 : ∀ᶠ y : Fin 2 → ℝ in 𝓝 ![1, σ], 0 < σ * y 1 :=
        continuousAt_const.eventually_lt
          (continuous_const.mul (continuous_apply 1)).continuousAt (by simp [hσ2])
      have h2 : ∀ᶠ y : Fin 2 → ℝ in 𝓝 ![1, σ], σ * y 1 < 3 / 2 :=
        (continuous_const.mul (continuous_apply 1)).continuousAt.eventually_lt
          continuousAt_const (by norm_num [hσ2])
      filter_upwards [h0, h1, h2] with y h0 h1 h2
      have hy : ‖(Fin.tail y : Fin 1 → ℝ)‖ = σ * y 1 := by
        rw [hnorm, ← abs_of_pos h1, abs_mul, hσa, one_mul]
      change (‖(Fin.tail y : Fin 1 → ℝ)‖ ≤ 3 / 2 ∧
        |y 0| ≤ profile 0 ‖(Fin.tail y : Fin 1 → ℝ)‖) ↔ _
      rw [hy, abs_of_pos h0, profile, hslope, min_le_iff]
      simp only [sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      constructor
      · rintro ⟨-, h⟩
        rcases max_choice (σ * y 1 - 1) 0 with hm | hm <;> rw [hm] at h
        · right; linarith
        · left; linarith
      · rintro (h | h)
        · exact ⟨h2.le, by linarith [le_max_right (σ * y 1 - 1) 0]⟩
        · exact ⟨h2.le, by linarith [le_max_left (σ * y 1 - 1) 0]⟩
  · refine ⟨by simp, ?_⟩
    rw [hnorm]
    simp [hσa]
  · intro h
    exact centre_notMem_zeroSet 0 (h (intrinsicInterior_subset (centre_mem_intrinsicInterior 0)))

end KrooNonconvexPolytopes
