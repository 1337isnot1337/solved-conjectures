import Conjectures.MooreSeriesBasic

/-! The correction terms have different averages under the counting
and path spectral measures. -/

namespace MooreGap.Series
open Roots Finset

theorem sum_B : ∑ i : Fin 5, B (alpha i) = 0 := by
  have eq (i : Fin 5) : B (alpha i) = -(5/27)*(weight i * p 2 (alpha i)) := by
    rw [weight_eq]
    norm_num [W,B,p,P]
    ring
  simp only [eq,← mul_sum,moment (by decide : 2 < 5)]
  norm_num

theorem weighted_B : ∑ i : Fin 5, weight i * B (alpha i) = 5/324 := by
  have eq (i : Fin 5) : weight i * B (alpha i) =
      5/324*(weight i*p 4 (alpha i) - 2*(weight i*p 2 (alpha i)) + weight i) := by
    norm_num [B,p,P]
    ring
  simp only [eq,← mul_sum,sum_add_distrib,sum_sub_distrib,
    moment (by decide : 4 < 5),moment (by decide : 2 < 5),mass (by decide : 0 < 5)]
  norm_num

theorem sum_A : ∑ i : Fin 5, A (alpha i) = 0 := by
  have eq := Equiv.sum_comp Fin.revPerm (fun i : Fin 5 => A (alpha i))
  change ∑ i : Fin 5, A (alpha i.rev) = _ at eq
  simp only [A_rev,sum_neg_distrib] at eq
  linarith

theorem weighted_A : ∑ i : Fin 5, weight i * A (alpha i) = 0 := by
  have eq := Equiv.sum_comp Fin.revPerm (fun i : Fin 5 => weight i * A (alpha i))
  change ∑ i : Fin 5, weight i.rev * A (alpha i.rev) = _ at eq
  simp only [A_rev,← weight_rev,mul_neg,sum_neg_distrib] at eq
  linarith

end MooreGap.Series
