import Conjectures.CroftRotation.Counterexample
import Conjectures.CroftRotation.Examples

/-!
# Croft's question on rotating a body inside a convex set

A copy of a set `S` in `ℝ^d` is `ρ(S) + w` with `ρ ∈ SO(d)`. Let `K` be a convex body that contains
a translate of `ρ(S)` for every `ρ`. Croft asked whether any two copies of `S` in `K` can be moved
into each other by a continuous rigid motion inside `K`.

* `croft_counterexample`: for every `d ≥ 3` there are a body of revolution `S`, as close to the unit
  ball as desired, and such a `K`, for which a copy of `S` with axis direction `e₁` never leaves
  this axis direction.
* `rotationProperty_ballHull`: for every `d ≥ 2` the answer is positive for every `K` if `S` is the
  convex hull of a nonempty compact family of closed balls with collinear centres.
* `ballHull_iff`: a description of these hulls by their support functions.
* `rotationProperty_segment`, `rotationProperty_two_balls`, `rotationProperty_ellipsoid`,
  `exists_rotationProperty`: examples.

The definitions are in `Conjectures.CroftRotation.Defs`. This file adds the direct consequences for
the rotation property. All statements are proved without unproved hypotheses.
-/

namespace CroftRotation

variable {d : ℕ}

/-- For every `d ≥ 3` there are bodies of revolution arbitrarily close to the unit ball without the
rotation property. By `rotationProperty_ballHull` they are not hulls of compact families of balls
with collinear centres. -/
theorem exists_not_rotationProperty (hd : 3 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∃ S : Set (Space d), IsConvexBody S ∧
      (∀ ρ : SO d, act ρ (EuclideanSpace.single ⟨0, by omega⟩ 1) =
        EuclideanSpace.single ⟨0, by omega⟩ 1 → act ρ '' S = S) ∧
      Metric.closedBall 0 (1 - η) ⊆ S ∧ S ⊆ Metric.closedBall 0 (1 + η) ∧ ¬ RotationProperty S ∧
      ∀ 𝓑 : Set (Space d × ℝ), IsCompact 𝓑 → 𝓑.Nonempty → (∀ b ∈ 𝓑, 0 ≤ b.2) →
        Collinear ℝ (Prod.fst '' 𝓑) → S ≠ ballHull 𝓑 := by
  obtain ⟨e₁, S, K, rfl, hS, hK, hrev, h1, h2, hKak, -, ⟨w₀, hw₀⟩, ⟨ρ, w₁, hρ, hw₁⟩, hno⟩ :=
    croft_counterexample hd hη
  have hnot : ¬ RotationProperty S := fun h =>
    hno w₀ ρ w₁ hρ (h K hK hKak 1 w₀ ρ w₁ hw₀ hw₁)
  refine ⟨S, hS, hrev, h1, h2, hnot, fun 𝓑 hB hne hr hl h => hnot ?_⟩
  rw [h]
  exact rotationProperty_ballHull (by omega) hB hne hr hl

/-- A ball has the rotation property, so this property is not stable under small perturbations of
the body. -/
theorem rotationProperty_closedBall (hd : 2 ≤ d) (x : Space d) {r : ℝ} (hr : 0 ≤ r) :
    RotationProperty (Metric.closedBall x r) := by
  have h := rotationProperty_two_balls hd x x hr hr
  rwa [Set.union_self, (convex_closedBall x r).convexHull_eq] at h

section Extra

variable {d : ℕ}

/-- The definition of `RotationProperty` asks for `K` with nonempty interior. For `d ≥ 2` this is no
restriction: a set with the rotation property can also be rotated inside every compact convex `K`
that contains it in every orientation, as in the source, where a body is a nonempty compact set. -/
theorem RotationProperty.canRotate_of_isCompact (hd : 2 ≤ d) {S K : Set (Space d)}
    (hS : RotationProperty S) (hK : IsCompact K) (hKc : Convex ℝ K) (hKak : IsKakeya S K)
    {ρ₀ ρ₁ : SO d} {w₀ w₁ : Space d} (h₀ : copy S ρ₀ w₀ ⊆ K) (h₁ : copy S ρ₁ w₁ ⊆ K) :
    CanRotate S K ρ₀ w₀ ρ₁ w₁ := by
  by_cases hi : (interior K).Nonempty
  · exact hS K ⟨hK, hKc, hi⟩ hKak ρ₀ w₀ ρ₁ w₁ h₀ h₁
  -- a path of rotations from `ρ₀` to `ρ₁`
  obtain ⟨γ, hγ, g0, g1⟩ : ∃ γ : unitInterval → SO d, Continuous γ ∧ γ 0 = ρ₀ ∧ γ 1 = ρ₁ := by
    obtain ⟨σ, s1, s2, s3, -⟩ := stabilizer_path (ρ₀⁻¹ * ρ₁) ⊥ fun x hx => by
      rw [(Submodule.mem_bot ℝ).1 hx, map_zero]
    exact ⟨fun t => ρ₀ * σ t, continuous_const.mul s1, by simp only [s2, mul_one],
      by simp only [s3, mul_inv_cancel_left]⟩
  -- `S` has at most one point
  have hsub : S.Subsingleton := by
    intro x hx y hy
    by_contra hne
    have hn : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne)
    have hspan : vectorSpan ℝ K = ⊤ := by
      rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
      intro n hnK
      by_contra hn0
      have hn1 : ‖n‖ ≠ 0 := norm_ne_zero_iff.2 hn0
      obtain ⟨ρ, hρ⟩ := exists_rotation hd (u := ‖x - y‖⁻¹ • (x - y)) (v := ‖n‖⁻¹ • n)
        (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
        (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn1])
      obtain ⟨w, hw⟩ := hKak ρ
      have hm := vsub_mem_vectorSpan ℝ (hw (Set.mem_image_of_mem _ hx))
        (hw (Set.mem_image_of_mem _ hy))
      have hm' : act ρ (x - y) ∈ vectorSpan ℝ K := by
        simpa [vsub_eq_sub, map_sub] using hm
      have h2 := (Submodule.mem_orthogonal _ _).1 hnK _ (Submodule.smul_mem _ ‖x - y‖⁻¹ hm')
      rw [← map_smul, hρ, real_inner_smul_left, real_inner_self_eq_norm_sq] at h2
      exact mul_ne_zero (inv_ne_zero hn1) (pow_ne_zero 2 hn1) h2
    refine hi (hKc.interior_nonempty_iff_affineSpan_eq_top.2 ?_)
    obtain ⟨w, hw⟩ := hKak 1
    exact (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
      ⟨_, hw (Set.mem_image_of_mem _ hx)⟩).2 hspan
  rcases hsub.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
  · refine ⟨γ, fun t => (1 - (t : ℝ)) • w₀ + (t : ℝ) • w₁, hγ, by fun_prop, g0, by simp, g1,
      by simp, fun t => by simp [copy]⟩
  · have m₀ : act ρ₀ x + w₀ ∈ K := h₀ (Set.mem_image_of_mem _ rfl)
    have m₁ : act ρ₁ x + w₁ ∈ K := h₁ (Set.mem_image_of_mem _ rfl)
    have hp : Continuous fun t : unitInterval =>
        (1 - (t : ℝ)) • (act ρ₀ x + w₀) + (t : ℝ) • (act ρ₁ x + w₁) := by fun_prop
    refine ⟨γ, fun t => (1 - (t : ℝ)) • (act ρ₀ x + w₀) + (t : ℝ) • (act ρ₁ x + w₁) - act (γ t) x,
      hγ, hp.sub (continuous_act.comp (hγ.prodMk continuous_const)), g0, ?_, g1, ?_, fun t => ?_⟩
    · simp only [g0, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero,
        add_sub_cancel_left]
    · simp only [g1, Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add,
        add_sub_cancel_left]
    · rintro _ ⟨_, rfl, rfl⟩
      simp only [add_sub_cancel]
      exact hKc m₀ m₁ (by linarith [t.2.2]) t.2.1 (by ring)

end Extra

end CroftRotation
