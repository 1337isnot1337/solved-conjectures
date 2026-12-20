import Conjectures.FourierShiftRank

/-! The rank bound for all shifts moving a law by at most one half
in total variation. The second form uses the support estimate of Lemma 9. -/

namespace FourierDim.Info
open Finset Real Module
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] {p : G → ℝ}

theorem shift_rank_all (hp : Law p) :
    (finrank (ZMod 2) (Submodule.span (ZMod 2)
      {d | tv p (fun x => p (x+d)) ≤ 1/2}):ℝ) ≤
      2 * log ((univ.filter fun x => 0 < p x).card:ℝ) / log 2 := by
  let S := univ.filter fun d => tv p (fun x => p (x+d)) ≤ 1/2
  have e : (S : Set G) = {d | tv p (fun x => p (x+d)) ≤ 1/2} := by
    ext d
    simp [S]
  rw [← e]
  exact shift_rank hp S fun _ h => (mem_filter.mp h).2

theorem shift_rank_size (hp : Law p) {n b : ℕ}
    (size : (univ.filter fun x => 0 < p x).card ≤ n^b) :
    (finrank (ZMod 2) (Submodule.span (ZMod 2)
      {d | tv p (fun x => p (x+d)) ≤ 1/2}):ℝ) ≤ 2 * ((b:ℝ) * log n) / log 2 := by
  refine (shift_rank_all hp).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (log_nonneg (by norm_num)))
  have e := log_le_log (Nat.cast_pos.mpr (law_support_pos hp)) (Nat.cast_le.mpr size)
  rwa [Nat.cast_pow,log_pow] at e

end
end FourierDim.Info
