import Conjectures.UlamConcentratedDefs

/-! The concentration threshold leaves a factor N⁴ for paying the cost
of the independent choices and the discarded edges. -/

namespace Ulam.Embed
open Finset Filter
open scoped Classical
noncomputable section

open Function Real PCF
variable {V : Type} [DecidableEq V] {Q R : System V}
  {H U e f : Finset V} {l : Finset V → Finset V} {N : ℝ}

theorem threshold_loss {s h : ℝ} (hn : 100 ≤ N) (hs : 0 ≤ s)
    (support : s ≤ N^336) (lo : N^980 ≤ h) :
    s^2*(3*N^2*h⁻¹) ≤ 1/2 := by
  have pn : 0 < N := by linarith
  have ph : 0 < h := lt_of_lt_of_le (by positivity) lo
  rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ ph]
  calc
    _ ≤ (N^336)^2*(3*N^2) := by gcongr
    _ ≤ 1/2*N^675 := by
      linarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ N^674 by positivity),
        show 0 ≤ N^674 by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ (by linarith : 1 ≤ N) (by decide : 675 ≤ 980)).trans lo)
      (by norm_num)

theorem threshold_count {h q r v : ℝ} (hn : 100 ≤ N) (hp : 0 < h) (vp : 0 < v)
    (hi : h ≤ 2*N^980) (vn : v = N^1000)
    (qsize : N^662 ≤ q) (rsize : N^1658 ≤ r) :
    N^336 ≤ q*(r*(h⁻¹/2*(v⁻¹/2)/2)) := by
  have pn : 0 < N := by linarith
  have pq : 0 < q := lt_of_lt_of_le (by positivity) qsize
  have pr : 0 < r := lt_of_lt_of_le (by positivity) rsize
  rw [show q*(r*(h⁻¹/2*(v⁻¹/2)/2)) = q*r/(8*h*v) by field_simp; norm_num,
    le_div_iff₀ (by positivity),vn]
  calc
    _ ≤ N^336*(8*(2*N^980)*N^1000) := by gcongr
    _ = 16*N^2316 := by ring
    _ ≤ N^2317 := by
      linarith only [mul_le_mul_of_nonneg_right
        (show 16 ≤ N by linarith) (show 0 ≤ N^2316 by positivity)]
    _ ≤ N^2320 := pow_le_pow_right₀ (by linarith) (by decide)
    _ = N^662*N^1658 := by rw [← pow_add]
    _ ≤ _ := mul_le_mul qsize rsize (by positivity) (by positivity)

end
end Ulam.Embed
