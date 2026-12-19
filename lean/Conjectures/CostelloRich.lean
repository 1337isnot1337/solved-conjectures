import Conjectures.CostelloPositive

namespace Costello
open Finset
noncomputable section

open Filter
open scoped Topology
variable {I : Type} [Fintype I] [DecidableEq I] {n m : ℕ} {a : I → ℤ}

def Converges (a : I → ℤ) := ∃ L, Tendsto (multiplicity a) atTop (𝓝 L)

theorem empty_limit (h : ¬ ∃ (n : ℕ) (x : I → Fin n), x ∈ solutions a n) :
    Converges a := by
  refine ⟨0,tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)⟩
  have he : solutions a n = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => h ⟨n,x,hx⟩
  simp [multiplicity,total,he]

theorem fraction (a : I → ℤ) (n : ℕ) :
    normal a (least a) n / normal a (total a) n = multiplicity a n := by
  exact div_div_div_cancel_right₀ (denom_pos a n).ne' _ _

/-- Arbitrary numbers of variables, including zero coefficients, provided
at least three coefficients are nonzero. -/
theorem rich_limit (ha : Rich a) : Converges a := by
  by_cases h : ∃ (n : ℕ) (x : I → Fin n), x ∈ solutions a n
  · obtain ⟨n,x,hx⟩ := h
    obtain ⟨A,hA⟩ := least_limit ha
    obtain ⟨B,hB⟩ := total_limit ha
    have hb := positive_limit ha hx hB
    exact ⟨A/B,(hA.div hB hb.ne').congr' (Eventually.of_forall (fraction a))⟩
  · exact empty_limit h

end
end Costello
