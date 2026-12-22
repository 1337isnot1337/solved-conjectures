import Conjectures.ABSSFlowEvents
import Conjectures.ABSSFlowPairs

/-! Summing the marginal bounds over incident ordered block pairs leaves room for the local lemma. -/

namespace ABSS.Flow
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {b K : ℝ}
  {X I : V → Finset V} {R L : V → V → Prop}

def charge (X I : V → Finset V) (R L : V → V → Prop) (b K : ℝ) (e : V × V) :=
  (16*K/b)^2 * ((pairs R (X e.1) (X e.2):ℝ) * pairs L (I e.1) (I e.2))

omit [Fintype V] [DecidableEq V] in
theorem charge_sym (X I : V → Finset V) (b K : ℝ)
    (rs : ∀ ⦃x y⦄, R x y → R y x) (ls : ∀ ⦃i j⦄, L i j → L j i) (x y : V) :
    charge X I R L b K (x,y) = charge X I R L b K (y,x) := by
  simp only [charge]
  rw [pairs_symm rs (X x),pairs_symm ls (I x)]

omit [DecidableEq V] in
theorem charge_row (pb : 0 < b) (small : ∀ z, ∑ t, (pairs R (X z) (X t):ℝ)*pairs L (I z) (I t) ≤
      b^2/(100000*K^2)) (z : V) :
    ∑ t, charge X I R L b K (z,t) ≤ 1/16 := by
  simp only [charge,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (small z) (sq_nonneg _)).trans ?_
  by_cases zero : K = 0
  · simp [zero]
  have eq : (16*K/b)^2 * (b^2/(100000*K^2)) = 256/100000 := by
    field_simp
    ring
  rw [eq]
  norm_num

end
end ABSS.Flow
