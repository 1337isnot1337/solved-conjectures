import Conjectures.ABSSProbUnion

/-! Passing from a set of distant events to all events loses at most the sum of the local risks. -/

namespace ABSS.Flow
open Finset
open scoped Classical
noncomputable section

variable {Ω E : Type} [Fintype Ω] {p : Ω → ℝ}
  {bad : E → Ω → Prop} {cost : E → ℝ} {S T : Finset E}

def avoid (bad : E → Ω → Prop) (S : Finset E) (ω : Ω) := ∀ i ∈ S, ¬ bad i ω

theorem loss [DecidableEq E] (nn : ∀ ω, 0 ≤ p ω) (N : Finset E)
    (omitNear : ∀ i ∈ S, i ∉ N → i ∈ T)
    (risk : ∀ i ∈ S ∩ N, chance p (fun ω => bad i ω ∧ avoid bad T ω) ≤
      2*cost i*chance p (avoid bad T))
    (budget : ∑ i ∈ S ∩ N, cost i ≤ 1/4) :
    chance p (avoid bad T) ≤ 2*chance p (avoid bad S) := by
  let f (i : E) (ω : Ω) := bad i ω ∧ avoid bad T ω
  have sub (ω : Ω) (a : avoid bad T ω) :
      avoid bad S ω ∨ ∃ i ∈ S ∩ N, f i ω := by
    by_cases h : avoid bad S ω
    · exact Or.inl h
    rw [avoid] at h
    push Not at h
    obtain ⟨i,hi,b⟩ := h
    have hit : i ∈ N := by
      by_contra ne
      exact a _ (omitNear _ hi ne) b
    exact Or.inr ⟨i,mem_inter.mpr ⟨hi,hit⟩,b,a⟩
  have bound := (chance_exists nn (S ∩ N) f).trans (sum_le_sum risk)
  rw [← sum_mul,← mul_sum] at bound
  have total := (chance_mono nn sub).trans
    (chance_or nn (avoid bad S) (fun ω => ∃ i ∈ S ∩ N, f i ω))
  linarith [mul_le_mul_of_nonneg_right budget (chance_nonneg nn (avoid bad T))]

end
end ABSS.Flow
