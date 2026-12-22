import Conjectures.YanPengSecondDefs
import Conjectures.YanPengSecondProduct

/-! The shifted threshold accommodates both the link criterion with
slack and the value of the clique after deleting an edge. -/

namespace YanPengSparsePerfection

open Finset

variable {r q t : ℕ}

theorem dval_slack (hr : 3 ≤ r) (ht : r*r+2 ≤ t) :
    dval r (t-2) ≤ dval r (t-1) - 1/(t:ℝ)^2 := by
  have pos : 0 < r*r := Nat.mul_pos (by omega) (by omega)
  have pq : 0 < t-1 := by omega
  have gap := dval_gap (q:=t-2) hr (by omega)
  rw [show t-2+1 = t-1 by omega] at gap
  rw [le_sub_iff_add_le]
  refine le_trans (add_le_add_right ?_ _) gap
  exact one_div_le_one_div_of_le (by positivity : (0:ℝ) < ((t-1:ℕ):ℝ)^2)
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.sub_le _ _)) 2)

theorem deleted_threshold (hr : 3 ≤ r) (hq : r*r+1 ≤ q) (hfac : r.factorial ≤ q)
    {e : Finset (Fin q)} (he : e.card = r) :
    dval r (q-1) ≤ lagrangian r (deleted r e) := by
  have pos : 0 < q := by omega
  have gap := dval_gap (q:=q-1) hr (by omega)
  rw [Nat.sub_add_cancel pos] at gap
  have one : (1:ℝ) ≤ q := by exact_mod_cast pos
  have cap : (r.factorial:ℝ)/(q:ℝ)^r ≤ 1/(q:ℝ)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    calc
      _ ≤ (q:ℝ)*q^2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hfac) (by positivity)
      _ = (q:ℝ)^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ one hr
  apply le_trans _ (deleted_lower he pos)
  rw [le_sub_iff_add_le]
  exact (add_le_add_right cap _).trans gap

end YanPengSparsePerfection
