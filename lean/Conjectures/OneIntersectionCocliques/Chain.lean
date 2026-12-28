import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A ratio bound along a chain of subspaces

A symmetric operator that acts on each step of an increasing chain of subspaces as a scalar,
modulo the previous step, is diagonalised by the successive orthogonal complements. This gives the
ratio bound for a quadratic form and places every vector attaining it in an early step.
-/

namespace OneIntersectionCocliques

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `T` is symmetric, `U 0` is spanned by `e`, and `T` acts on `U 0` as `l 0` and on `U (j+1)` as
`l (j+1)` modulo `U j`. If `l 1, …, l k ≥ -μ`, then `⟪T v, v⟫ + μ ‖v‖² ≥ (l 0 + μ) ⟪e, v⟫² / ‖e‖²`
on `U k`. If moreover `l j > -μ` for `3 ≤ j ≤ k`, equality forces `v ∈ U 2`. -/
theorem chain_ratio (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (U : ℕ → Submodule ℝ E)
    (l : ℕ → ℝ) (μ : ℝ) (k : ℕ) (e : E) (he : e ≠ 0) (hU0 : U 0 = Submodule.span ℝ {e})
    (hmono : ∀ j < k, U j ≤ U (j + 1))
    (h0 : ∀ v ∈ U 0, T v = l 0 • v)
    (hs : ∀ j < k, ∀ v ∈ U (j + 1), T v - l (j + 1) • v ∈ U j)
    (hl : ∀ j, 1 ≤ j → j ≤ k → -μ ≤ l j) (hl3 : ∀ j, 3 ≤ j → j ≤ k → -μ < l j) (hk : 2 ≤ k) :
    ∀ j ≤ k, ∀ v ∈ U j,
      (l 0 + μ) * ⟪e, v⟫_ℝ ^ 2 / ⟪e, e⟫_ℝ ≤ ⟪T v, v⟫_ℝ + μ * ⟪v, v⟫_ℝ ∧
      (⟪T v, v⟫_ℝ + μ * ⟪v, v⟫_ℝ = (l 0 + μ) * ⟪e, v⟫_ℝ ^ 2 / ⟪e, e⟫_ℝ → v ∈ U 2) := by
  have hee : ⟪e, e⟫_ℝ ≠ 0 := by simpa using he
  have h02 : U 0 ≤ U 2 := (hmono 0 (by omega)).trans (hmono 1 (by omega))
  have he0 : ∀ j ≤ k, e ∈ U j := by
    intro j
    induction j with
    | zero => intro _; rw [hU0]; exact Submodule.mem_span_singleton_self e
    | succ j ih => intro hj; exact hmono j (by omega) (ih (by omega))
  have hinv : ∀ j ≤ k, ∀ v ∈ U j, T v ∈ U j := by
    intro j hj v hv
    cases j with
    | zero => rw [h0 v hv]; exact Submodule.smul_mem _ _ hv
    | succ j =>
      have h1 := hmono j (by omega) (hs j (by omega) v hv)
      have := Submodule.add_mem _ h1 (Submodule.smul_mem _ (l (j + 1)) hv)
      simpa using this
  intro j
  induction j with
  | zero =>
    intro _ v hv
    refine ⟨?_, fun _ => h02 hv⟩
    rw [h0 v hv]
    rw [hU0] at hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    apply le_of_eq
    field_simp
  | succ j ih =>
    intro hj v hv
    obtain ⟨u, hu, w, hw, rfl⟩ := (U j).exists_add_mem_mem_orthogonal v
    have hw1 : w ∈ U (j + 1) := by
      have := Submodule.sub_mem _ hv (hmono j (by omega) hu)
      simpa using this
    have hTw : T w = l (j + 1) • w := by
      have h1 := hs j (by omega) w hw1
      have h2 : T w - l (j + 1) • w ∈ (U j)ᗮ := by
        apply Submodule.sub_mem _ _ (Submodule.smul_mem _ _ hw)
        rw [Submodule.mem_orthogonal]
        intro z hz
        rw [← hT z w]
        exact (Submodule.mem_orthogonal _ _).1 hw _ (hinv j (by omega) z hz)
      have h3 := (Submodule.mem_orthogonal _ _).1 h2 _ h1
      exact sub_eq_zero.1 (inner_self_eq_zero.1 h3)
    have huw : ⟪u, w⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).1 hw u hu
    have hwu : ⟪w, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact huw
    have hTu : ⟪T u, w⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).1 hw _ (hinv j (by omega) u hu)
    have hew : ⟪e, w⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).1 hw e (he0 j (by omega))
    have hww : 0 ≤ ⟪w, w⟫_ℝ := real_inner_self_nonneg
    obtain ⟨i1, i2⟩ := ih (by omega) u hu
    have expand : ⟪T (u + w), u + w⟫_ℝ + μ * ⟪u + w, u + w⟫_ℝ =
        (⟪T u, u⟫_ℝ + μ * ⟪u, u⟫_ℝ) + (l (j + 1) + μ) * ⟪w, w⟫_ℝ := by
      simp only [map_add, inner_add_left, inner_add_right, hTw, inner_smul_left, huw, hwu, hTu,
        RCLike.conj_to_real]
      ring
    have hpos := hl (j + 1) (by omega) hj
    rw [expand, inner_add_right, hew, add_zero]
    refine ⟨by nlinarith [mul_nonneg (by linarith : 0 ≤ l (j + 1) + μ) hww], fun heq => ?_⟩
    have hz : 0 ≤ (l (j + 1) + μ) * ⟪w, w⟫_ℝ := mul_nonneg (by linarith) hww
    by_cases h3 : 3 ≤ j + 1
    · have hp := hl3 (j + 1) h3 hj
      have hw0 : (l (j + 1) + μ) * ⟪w, w⟫_ℝ = 0 := by linarith
      have : w = 0 := by
        rcases mul_eq_zero.1 hw0 with h | h
        · linarith
        · exact inner_self_eq_zero.1 h
      rw [this, add_zero]
      exact i2 (by linarith)
    · have : j + 1 = 1 ∨ j + 1 = 2 := by omega
      rcases this with h | h
      · rw [h] at hv; exact hmono 1 (by omega) hv
      · rwa [h] at hv

end OneIntersectionCocliques
