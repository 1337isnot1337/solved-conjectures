import Conjectures.MooreGapBasic
import Mathlib.Tactic.FinCases

/-! The signed bipartition vector and the two possible parity matrices. -/

namespace MooreGap.Bi
open Finset Matrix EvenWalk
noncomputable section

def tag (a : Fin 2) : ℝ := if a = 0 then 1 else -1

theorem tag_opposite (a b : Fin 2) (h : a ≠ b) : tag b = -tag a := by
  fin_cases a <;> fin_cases b <;> first | exact (h rfl).elim | norm_num [tag]

theorem tag_entry (a b : Fin 2) (m : ℕ) :
    2 * (if Even m ↔ a = b then (1:ℝ) else 0) =
      1 + ((if Even m then (1:ℝ) else -1) * tag a) * tag b := by
  by_cases e : Even m <;> fin_cases a <;> fin_cases b <;> norm_num [tag,e]

variable {V : Type} {G : SimpleGraph V} (c : G.Coloring (Fin 2))

def signs (u : V) : ℝ := tag (c u)

theorem signs_ne [Nonempty V] : signs c ≠ 0 := by
  intro eq
  obtain ⟨u⟩ := ‹Nonempty V›
  have nz : signs c u ≠ 0 := by unfold signs tag; split <;> norm_num
  exact nz (congrFun eq u)

theorem row_J (m : ℕ) (u : V) :
    (2:ℝ) • J c m u = 1 + ((if Even m then (1:ℝ) else -1) * signs c u) • signs c := by
  funext v
  exact tag_entry (c u) (c v) m

theorem kill [Fintype V] (m : ℕ) {x : V → ℝ}
    (wx : (1 : V → ℝ) ⬝ᵥ x = 0) (sx : signs c ⬝ᵥ x = 0) : J c m *ᵥ x = 0 := by
  funext u
  change J c m u ⬝ᵥ x = 0
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  change (2:ℝ) • (J c m u ⬝ᵥ x) = 2 * 0
  rw [← smul_dotProduct,row_J,add_dotProduct,smul_dotProduct,wx,sx,smul_zero,add_zero,mul_zero]

end
end MooreGap.Bi
