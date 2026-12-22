import Conjectures.MooreFactorEntry
import Mathlib.NumberTheory.Niven

/-! Rationality of the first weight would force radius five. -/

namespace MooreGap.Factor
open Real Roots
noncomputable section

theorem irrational {k : ℕ} (hk : 4 ≤ k) (ne : k ≠ 5) :
    ¬ ∀ i : Fin k, ∃ q : ℚ, weight i = (q:ℝ) := by
  intro rat
  have pos : 0 < k := by omega
  obtain ⟨v,hv⟩ := rat (⟨0,pos⟩ : Fin k)
  let r := 2 / ((k:ℚ)+1)
  have cos_rat : ∃ q : ℚ, cos (r * π) = q := by
    refine ⟨1-((k:ℚ)+1)*v,?_⟩
    unfold r
    push_cast
    rw [first_weight pos,hv]
  have kr : 4 ≤ (k:ℚ) := by exact_mod_cast hk
  have rpos : 0 < r := by unfold r; positivity
  have rsmall : r < 1/2 := (div_lt_iff₀ (by positivity : 0 < (k:ℚ)+1)).mpr (by linarith)
  have only : r = 1/3 := by
    rcases niven_angle_div_pi_eq cos_rat ⟨rpos.le, by linarith⟩ with h|h|h|h|h
    · exact (rpos.ne' h).elim
    · exact h
    · exact (rsmall.ne h).elim
    · linarith
    · rw [Set.mem_singleton_iff] at h
      linarith
  have eq := (div_eq_iff (by positivity : (k:ℚ)+1 ≠ 0)).mp only
  have five : (k:ℚ) = 5 := by linarith only [eq]
  exact ne (by exact_mod_cast five)

end
end MooreGap.Factor
