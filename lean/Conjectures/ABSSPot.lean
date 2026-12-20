import Conjectures.ABSSScale

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

open Real

def pot (K w : ℝ) := w * (1 - log w / log K)

theorem pot_bounds {K w : ℝ} (k : 1 < K) (low : w = 0 ∨ 1 ≤ w) (high : w ≤ K) :
    0 ≤ pot K w ∧ pot K w ≤ w := by
  rcases low with eq|h
  · simp [pot,eq]
  have p := log_pos k
  have a := (div_le_one p).mpr (log_le_log (zero_lt_one.trans_le h) high)
  have b := div_nonneg (log_nonneg h) p.le
  exact ⟨mul_nonneg (zero_le_one.trans h) (sub_nonneg.mpr a),
    mul_le_of_le_one_right (zero_le_one.trans h) (sub_le_self _ b)⟩

theorem pot_cut {K s : ℝ} (k : 1 < K) : pot K s ≤ pot K (if s ≤ K then s else 0) := by
  split
  · exact le_rfl
  next h =>
    have t := lt_of_not_ge h
    have p := log_pos k
    have a := (one_le_div p).mpr (log_le_log (zero_lt_one.trans k) t.le)
    rw [pot,pot,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos ((zero_lt_one.trans k).trans t).le
      (sub_nonpos.mpr a)

theorem pot_mul {K w x : ℝ} (k : 1 < K) (nw : 0 ≤ w) (nx : 0 ≤ x) (hx : x ≤ 1) :
    (1+x)*pot K w - 2*x*w/log K ≤ pot K (w*(1+x)) := by
  rcases nw.eq_or_lt with eq|p
  · simp [← eq,pot]
  have pk := log_pos k
  have ps : 0 < 1+x := by linarith
  have a : log (1+x) ≤ x := by linarith [log_le_sub_one_of_pos ps]
  have b : (1+x)*log (1+x) ≤ 2*x :=
    (mul_le_mul_of_nonneg_left a ps.le).trans
      (mul_le_mul_of_nonneg_right (by linarith) nx)
  rw [pot,pot,log_mul p.ne' ps.ne']
  field_simp
  linarith only [b]

end
end ABSS
