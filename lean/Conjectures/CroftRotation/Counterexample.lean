import Conjectures.CroftRotation.Wedge
import Conjectures.CroftRotation.Rotations
import Mathlib.Topology.Order.ProjIcc

/-!
# The counterexample in every dimension from three
-/

namespace CroftRotation

open InnerProductGeometry

variable {d : ℕ}

lemma angle_act (ρ : SO d) (x y : Space d) : angle (act ρ x) (act ρ y) = angle x y :=
  (actₗᵢ ρ).angle_map x y

lemma act_mem_body {ε : ℝ} (ρ : SO d) {v y : Space d} (hy : y ∈ body ε v) :
    act ρ y ∈ body ε (act ρ v) := by
  intro u hu
  have h := hy (act ρ⁻¹ u) (by rw [norm_act, hu])
  rwa [← inner_act ρ, act_act_inv, ← angle_act ρ, act_act_inv] at h

lemma act_image_body (ε : ℝ) (ρ : SO d) (v : Space d) : act ρ '' body ε v = body ε (act ρ v) := by
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun y hy => act_mem_body ρ hy) fun y hy => ?_
  refine ⟨act ρ⁻¹ y, ?_, act_act_inv ρ y⟩
  have := act_mem_body ρ⁻¹ hy
  rwa [act_inv_act] at this

lemma copy_body_subset {ε : ℝ} {ρ : SO d} {v w : Space d} {K : Set (Space d)} :
    copy (body ε v) ρ w ⊆ K ↔ ∀ y ∈ body ε (act ρ v), y + w ∈ K := by
  rw [← act_image_body, copy, Set.image_subset_iff, Set.forall_mem_image]
  rfl

/-- **Croft's question has a negative answer in every dimension `d ≥ 3`.** There are a body of
revolution `S` about the first coordinate axis, as close to the unit ball as desired, and a convex
body `K` that contains a translate of every rotated copy of `S`, such that a copy of `S` with axis
direction `e₁` keeps this axis direction during every continuous motion inside `K`. Copies in `K`
with rotation `1` and copies in `K` with another axis direction exist, and no copy of the first
kind can be rotated into one of the second kind. -/
theorem croft_counterexample (hd : 3 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∃ (e₁ : Space d) (S K : Set (Space d)),
      e₁ = EuclideanSpace.single ⟨0, by omega⟩ 1 ∧ IsConvexBody S ∧ IsConvexBody K ∧
      (∀ ρ : SO d, act ρ e₁ = e₁ → act ρ '' S = S) ∧
      Metric.closedBall 0 (1 - η) ⊆ S ∧ S ⊆ Metric.closedBall 0 (1 + η) ∧
      IsKakeya S K ∧
      (∀ (γ : unitInterval → SO d) (δ : unitInterval → Space d), Continuous γ → Continuous δ →
        act (γ 0) e₁ = e₁ → (∀ t, copy S (γ t) (δ t) ⊆ K) → ∀ t, act (γ t) e₁ = e₁) ∧
      (∃ w₀, copy S 1 w₀ ⊆ K) ∧ (∃ ρ w₁, act ρ e₁ ≠ e₁ ∧ copy S ρ w₁ ⊆ K) ∧
      (∀ w₀ ρ w₁, act ρ e₁ ≠ e₁ → ¬ CanRotate S K 1 w₀ ρ w₁) := by
  obtain ⟨ε, hε, hε', hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4000 ∧ 40 * ε ≤ η :=
    ⟨min (1 / 4000) (η / 40), lt_min (by norm_num) (by linarith), min_le_left _ _, by
      linarith [min_le_right (1 / 4000) (η / 40)]⟩
  set e₁ : Space d := EuclideanSpace.single ⟨0, by omega⟩ 1 with he₁
  set e₂ : Space d := EuclideanSpace.single ⟨1, by omega⟩ 1 with he₂
  set e₃ : Space d := EuclideanSpace.single ⟨2, by omega⟩ 1 with he₃
  have F : Frame e₁ e₂ e₃ := by
    constructor <;> simp [he₁, he₂, he₃, EuclideanSpace.inner_single_left]
  have e0 : e₁ ≠ 0 := by rw [← norm_ne_zero_iff, F.n1]; norm_num
  have hball := ball_subset_body hε.le e₁
  have hSint : (interior (body ε e₁)).Nonempty :=
    ⟨0, interior_mono hball (by
      rw [interior_closedBall _ (by linarith)]; exact Metric.mem_ball_self (by linarith))⟩
  have hS : IsConvexBody (body ε e₁) :=
    ⟨Metric.isCompact_of_isClosed_isBounded (isClosed_body _ _)
      (Metric.isBounded_closedBall.subset fun y hy =>
        mem_closedBall_zero_iff.2 (norm_le_of_mem_body hε.le hy)), convex_body _ _, hSint⟩
  have hKak : IsKakeya (body ε e₁) (container ε e₁ e₂ e₃) := fun ρ =>
    let ⟨w, hw⟩ := exists_translate F hε hε' (act ρ e₁)
    ⟨w, copy_body_subset.2 hw⟩
  obtain ⟨w₀, hw₀⟩ := hKak 1
  have hKint : (interior (container ε e₁ e₂ e₃)).Nonempty := by
    obtain ⟨x, hx⟩ := hSint
    rw [copy_body_subset, act_one] at hw₀
    refine ⟨x + w₀, interior_mono (s := (Homeomorph.addRight w₀) '' body ε e₁) ?_ ?_⟩
    · rintro _ ⟨y, hy, rfl⟩; exact hw₀ y hy
    · rw [← Homeomorph.image_interior]; exact ⟨x, hx, rfl⟩
  have hK : IsConvexBody (container ε e₁ e₂ e₃) :=
    ⟨Metric.isCompact_of_isClosed_isBounded (isClosed_container _ _ _ _)
      (Metric.isBounded_closedBall.subset fun y hy => mem_closedBall_zero_iff.2 hy.1),
      convex_container _ _ _ _, hKint⟩
  have hfix : ∀ (γ : unitInterval → SO d) (δ : unitInterval → Space d), Continuous γ →
      Continuous δ → act (γ 0) e₁ = e₁ →
      (∀ t, copy (body ε e₁) (γ t) (δ t) ⊆ container ε e₁ e₂ e₃) →
      ∀ t, act (γ t) e₁ = e₁ := by
    intro γ δ hγ hδ h0 h t
    have := axis_fixed F hε hε'
      (v := fun s => act (γ (Set.projIcc 0 1 zero_le_one s)) e₁)
      (w := fun s => δ (Set.projIcc 0 1 zero_le_one s))
      (continuous_act.comp ((hγ.comp continuous_projIcc).prodMk continuous_const))
      (hδ.comp continuous_projIcc) (fun s => by rw [norm_act, F.n1])
      (by simpa using h0) (fun s => copy_body_subset.1 (h _)) t.2.1
    simpa using this
  refine ⟨e₁, body ε e₁, container ε e₁ e₂ e₃, rfl, hS, hK, fun ρ hρ => by
    rw [act_image_body, hρ], (Metric.closedBall_subset_closedBall (by linarith)).trans hball,
    fun y hy => mem_closedBall_zero_iff.2 ((norm_le_of_mem_body hε.le hy).trans (by linarith)),
    hKak, hfix, ⟨w₀, hw₀⟩, ?_, ?_⟩
  · obtain ⟨ρ, hρ⟩ : ∃ ρ : SO d, act ρ e₁ ≠ e₁ := by
      have hn : e₁ + e₂ ≠ 0 := fun h => by
        have := congrArg (inner ℝ e₁) h
        rw [inner_add_right, real_inner_self_eq_norm_sq, F.n1, F.o12, inner_zero_right] at this
        norm_num at this
      refine ⟨rot e₁ e₂, fun h => ?_⟩
      rw [act_rot_left F.n1 F.n2 hn] at h
      have := F.o12
      rw [h, real_inner_self_eq_norm_sq, F.n1] at this
      norm_num at this
    exact ⟨ρ, (hKak ρ).choose, hρ, (hKak ρ).choose_spec⟩
  · rintro w₀ ρ w₁ hρ ⟨γ, δ, hγ, hδ, h0, -, h1, -, h⟩
    exact hρ (h1 ▸ hfix γ δ hγ hδ (by rw [h0, act_one]) h 1)

end CroftRotation
