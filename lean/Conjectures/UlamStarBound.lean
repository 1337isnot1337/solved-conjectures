import Conjectures.UlamCharge

namespace Ulam
open Finset Function Real
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] [Nonempty V] {A : System V} {s : ℕ}

theorem StarBound.lower (h : StarBound A s) (t : Triple A) :
    sqrt ((A.card:ℝ) / Fintype.card V) / 2 ≤ s := by
  have n : (0:ℝ) < Fintype.card V := by exact_mod_cast (Fintype.card_pos (α:=V))
  have a : (A.card:ℝ) ≤ 4*(Fintype.card V:ℝ)*s^2 := by exact_mod_cast h.size t
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),sqrt_le_iff,div_le_iff₀ n]
  exact ⟨by positivity,a.trans_eq (by ring)⟩

theorem Triple.star (t : Triple A) :
    ∃ (x : V) (M : System V), M ⊆ link A x ∧ Matching M ∧
      sqrt ((A.card:ℝ) / Fintype.card V) / 2 ≤ M.card := by
  obtain ⟨x,M,sub,dis,bound⟩ := largest_star A
  exact ⟨x,M,sub,dis,bound.lower t⟩

end
end Ulam
