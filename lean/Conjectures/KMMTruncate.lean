import Conjectures.KMMCutoff
import Conjectures.KMMProjection
import Conjectures.KMMScale

/-!
# The truncated operators

The truncations are bounded self-adjoint operators with spectrum in the same
two sets, have the original spectral projection, and converge to the operator
on its domain.
-/

namespace KMM

open Complex ContinuousLinearMap Filter Set
open scoped InnerProductSpace LinearPMap Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {m : ℝ} {R P F : H →L[ℂ] H} {S₀ S₁ : Set ℝ} {d : ℝ}

/-- A bounded self-adjoint operator commuting with a projection, whose two
parts have no spectrum outside `S₁` and `S₀`, has that spectral projection. -/
theorem part_eq_of_bounds {K : H →L[ℂ] H} (hK : IsSelfAdjoint K) (hP : IsStarProjection P)
    (hc : ∀ x, P (K x) = K (P x)) (h₀ : IsClosed S₀) (h₁ : IsClosed S₁) (hd : 0 < d)
    (gap : ∀ s ∈ S₀, ∀ t ∈ S₁, d ≤ |s-t|) {s₀ s₁ : ℝ} (hs₀ : s₀ ∈ S₀) (hs₁ : s₁ ∈ S₁)
    (b₁ : ∀ z ∉ S₁, ∃ c > 0, ∀ x, P x = x → c*‖x‖ ≤ ‖K x-z • x‖)
    (b₀ : ∀ z ∉ S₀, ∃ c > 0, ∀ x, P x = 0 → c*‖x‖ ≤ ‖K x-z • x‖) :
    Gap K S₀ S₁ d ∧ part K S₁ = P := by
  have hq := hP.one_sub
  have hc' (x : H) : (1-P) (K x) = K ((1-P) x) := by
    simp only [sub_apply, one_at, hc, map_sub]
  -- combine lower bounds on the two ranges
  have join {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) (hBc : ∀ x, P (B x) = B (P x)) {z : ℝ}
      (h1 : ∃ c > 0, ∀ x, P x = x → c*‖x‖ ≤ ‖B x-z • x‖)
      (h0 : ∃ c > 0, ∀ x, P x = 0 → c*‖x‖ ≤ ‖B x-z • x‖) : z ∉ spectrum ℝ B := by
    obtain ⟨a, ha, h1⟩ := h1
    obtain ⟨b, hb, h0⟩ := h0
    refine not_mem_of_bound hB (c := (a⁻¹+b⁻¹)⁻¹) (by positivity) fun x =>
      join_bound hP ha hb ?_ ?_
    · rw [map_sub, hBc, map_smul_of_tower]
      exact h1 _ (proj_idem hP x)
    · have e : B x-z • x-P (B x-z • x) = B (x-P x)-z • (x-P x) := by
        rw [map_sub P, hBc, map_smul_of_tower P, map_sub, smul_sub]; abel
      rw [e]
      exact h0 _ (by rw [map_sub, proj_idem hP, sub_self])
  have cover : spectrum ℝ K ⊆ S₀ ∪ S₁ := fun z hz => by
    by_contra hn
    rw [mem_union, not_or] at hn
    exact join hK hc (b₁ z hn.2) (b₀ z hn.1) hz
  have hG : Gap K S₀ S₁ d := ⟨hK, h₀, h₁, cover, gap⟩
  refine ⟨hG, ?_⟩
  have disj {s : ℝ} (hs : s ∈ S₀) : s ∉ S₁ := fun h => by
    have := gap s hs s h
    rw [sub_self, abs_zero] at this; linarith
  let f := glue S₁ (fun _ => 1) (fun _ => 0)
  have hf : ContinuousOn f (S₀ ∪ S₁) :=
    ((continuousOn_const (c := (0:ℝ))).congr fun _ h => glue_not_mem (disj h)).union_of_isClosed
      ((continuousOn_const (c := (1:ℝ))).congr fun _ h => glue_mem h) h₀ h₁
  -- on each range compare with an operator whose spectrum is in one set
  have compare {T : H →L[ℂ] H} (hT : IsStarProjection T) (hTc : ∀ x, T (K x) = K (T x)) {t v : ℝ}
      {S : Set ℝ} (hSS : S ⊆ S₀ ∪ S₁) (ht : t ∈ S) (hfS : ∀ s ∈ S, f s = v)
      (hb : ∀ z ∉ S, ∃ c > 0, ∀ x, T x = x → c*‖x‖ ≤ ‖K x-z • x‖) : cfc f K*T = v • T := by
    let K' := K*T+t • (1-T)
    have hKT : IsSelfAdjoint (K*T) := by
      rw [isSelfAdjoint_iff, star_mul, hT.isSelfAdjoint.star_eq, hK.star_eq]
      ext x; exact hTc x
    have hK' : IsSelfAdjoint K' :=
      hKT.add ((IsSelfAdjoint.all t).smul hT.one_sub.isSelfAdjoint)
    have K1 {x : H} (hx : T x = x) : K' x = K x := by
      simp [K', hx]
    have K0 {x : H} (hx : T x = 0) : K' x = t • x := by
      simp [K', hx]
    have hK's : spectrum ℝ K' ⊆ S := fun z hz => by
      by_contra hn
      obtain ⟨a, ha, h1⟩ := hb z hn
      have hzt : 0 < |t-z| := abs_pos.mpr (sub_ne_zero.mpr fun h => hn (h ▸ ht))
      have t1 (x : H) : T (T x) = T x := proj_idem hT x
      have t0 (x : H) : T (x-T x) = 0 := by rw [map_sub, t1, sub_self]
      refine not_mem_of_bound hK' (c := (a⁻¹+|t-z|⁻¹)⁻¹) (by positivity) (fun x => ?_) hz
      have e : K' x = K (T x)+t • (x-T x) := by
        conv_lhs => rw [← add_sub_cancel (T x) x]
        rw [map_add, K1 (t1 x), K0 (t0 x)]
      have u1 : T (K' x-z • x) = K (T x)-z • T x := by
        rw [map_sub, e, map_add, hTc, t1, map_smul_of_tower, t0, smul_zero, add_zero,
          map_smul_of_tower]
      refine join_bound hT ha hzt ?_ (le_of_eq ?_)
      · rw [u1]; exact h1 _ (t1 x)
      · rw [u1, e, ← Real.norm_eq_abs, ← norm_smul, sub_smul, smul_sub z]
        congr 1; abel
    have tw : K*T = T*K' := by
      ext x
      change K (T x) = T (K' x)
      have t0 : T (x-T x) = 0 := by rw [map_sub, proj_idem hT, sub_self]
      conv_rhs => rw [← add_sub_cancel (T x) x]
      rw [map_add, K1 (proj_idem hT x), K0 t0, map_add, hTc, proj_idem hT, map_smul_of_tower,
        t0, smul_zero, add_zero]
    rw [cfc_intertwine hK hK' tw (hf.mono (union_subset cover (hK's.trans hSS))),
      cfc_congr (g := fun _ => v) fun s hs => hfS s (hK's hs), cfc_const v K' hK',
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  have e1 := compare hP hc subset_union_right hs₁ (fun s hs => glue_mem hs) b₁
  have e0 := compare hq hc' subset_union_left hs₀ (fun s hs => glue_not_mem (disj hs))
    fun z hz => by
      obtain ⟨c, hc0, h⟩ := b₀ z hz
      refine ⟨c, hc0, fun x hx => h x ?_⟩
      rwa [sub_apply, one_at, sub_eq_self] at hx
  rw [zero_smul, mul_sub, mul_one, e1, one_smul, sub_eq_zero] at e0
  exact e0

end KMM
