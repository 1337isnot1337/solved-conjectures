import Conjectures.RohrbachCertify
import Conjectures.RohrbachSharp
import Conjectures.RohrbachAsymptotic
import Mathlib.Analysis.Real.Pi.Bounds

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


/-- The integer certificate gives the strict bounds on both limits.
The last inequality also rules out the proposed value π/8. -/
theorem numeric (h : Recovery C) (hC : Limit C) :
    C < 5/2 ∧ 35999939169432 / 89293673918089 ≤ 1/C ∧
    40316/100000 < 1/C ∧ Real.pi/8 < 1/C := by
  have hb := h.upper Witness.certified.grids (by norm_num)
  rw [Witness.sum_height] at hb
  norm_num at hb
  have hp : 0 < C := lt_of_lt_of_le zero_lt_one hC.one_le
  have hl : 35999939169432 / 89293673918089 ≤ 1/C :=
    (le_div_iff₀ hp).mpr (by linarith)
  have hd : 40316/100000 < 1/C := lt_of_lt_of_le (by norm_num) hl
  exact ⟨by linarith,hl,hd,lt_trans (by linarith [Real.pi_lt_d2]) hd⟩

end
end Rohrbach
