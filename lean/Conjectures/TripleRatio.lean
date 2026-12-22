import Conjectures.TripleOuter

open Finset

namespace PackingBoundedCodegree
open scoped Classical
noncomputable section



open Real

variable {M D d C n : ℝ}

theorem switching_room (base : 1 ≤ D) (small : 0 < d) (m : 0 < M)
    (large : 8*M ≤ C) (h : D+1+C*D*d/log (D+2) ≤ n) : 2*M*d+2 < n := by
  have hp := zero_lt_one.trans_le base
  have hl : 0 < log (D+2) := log_pos (by linarith)
  have cap : log (D+2) ≤ 2*D := by
    linarith only [base,log_le_sub_one_of_pos (show 0 < D+2 by positivity)]
  have room : 4*M*d ≤ C*D*d/log (D+2) := by
    rw [le_div_iff₀ hl]
    calc
      _ ≤ 4*M*d*(2*D) := mul_le_mul_of_nonneg_left cap (by positivity)
      _ = 8*M*D*d := by ring
      _ ≤ _ := by gcongr
  linarith only [base,h,room,mul_pos m small]

theorem dense_relax (base : 1 ≤ D) (small : 0 < d) (large : 2*10^13 ≤ C)
    (h : D+1+C*D*d/log (D+2) ≤ n) : D+1+D*d/log (D+2) ≤ n := by
  have hp := zero_lt_one.trans_le base
  have hl : 0 < log (D+2) := log_pos (by linarith)
  apply le_trans _ h
  have z : D ≤ C*D := le_mul_of_one_le_left hp.le (by linarith)
  gcongr

theorem large_rate (base : 2 ≤ D) (small : 0 < d) (large : 2*10^13 ≤ C)
    (h : D+1+C*D*d/log (D+2) ≤ n) : d ≤ ((10:ℝ)^13)⁻¹*log D/D*n := by
  have hp : 0 < D := by linarith
  have hl : 0 < log (D+2) := log_pos (by linarith)
  have hn : 0 ≤ n := by
    have hc : 0 ≤ C := by linarith
    exact le_trans (by positivity) h
  have cap : log (D+2) ≤ 2*log D := by
    have l := log_le_log (show 0 < D+2 by positivity) (show D+2 ≤ D^2 by nlinarith)
    simpa only [log_pow,Nat.cast_ofNat] using l
  have room : 2*10^13*D*d ≤ 2*log D*n := by
    calc
      _ ≤ C*D*d := by gcongr
      _ ≤ n*log (D+2) := (div_le_iff₀ hl).mp (by linarith only [h,base])
      _ ≤ n*(2*log D) := mul_le_mul_of_nonneg_left cap hn
      _ = _ := mul_comm _ _
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [room]
end
end PackingBoundedCodegree
