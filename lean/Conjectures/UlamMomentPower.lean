import Conjectures.UlamManyProfile

namespace Ulam.Moment
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n r K : ℕ} {U V W β D : ℝ}

open Many
variable {a L M ρ η C : ℝ}

theorem copies_price (pl : 1 ≤ L) (pm : 0 < M) (ml : M ≤ L)
    (pr : 0 < ρ) (hr : ρ ≤ 12) (hc : 0 ≤ C) (he : 0 < η) (he' : η ≤ 1)
    (pu : 0 ≤ U) (upper : U ≤ C/(ρ*M))
    (count : (r:ℝ) ≤ 2*η*ρ*L/(1+log (L/M))) :
    log ((2+(r:ℝ)*U)^r) ≤ 24*η*(3+2*C)*L := by
  have l : 0 < L := by linarith
  have div : 1 ≤ L/M := (one_le_div pm).mpr ml
  have w : 1 ≤ 1+log (L/M) := le_add_of_nonneg_right (log_nonneg div)
  have pw : 0 < 1+log (L/M) := by linarith
  have cr : (r:ℝ) ≤ 2*ρ*L := count.trans
    ((div_le_self (by positivity) w).trans (by linarith only [mul_le_mul_of_nonneg_right he' (show 0 ≤ ρ*L by positivity)]))
  have cost : 2+(r:ℝ)*U ≤ (2+2*C)*(L/M) := by
    calc
      _ ≤ 2+(2*ρ*L)*(C/(ρ*M)) :=
        add_le_add le_rfl (mul_le_mul cr upper pu (by positivity))
      _ = 2+2*C*(L/M) := by field_simp
      _ ≤ _ := by linarith
  have price : log (2+(r:ℝ)*U) ≤ (3+2*C)*(1+log (L/M)) := by
    refine (log_le_log (by positivity) cost).trans ?_
    rw [log_mul (by positivity) (by positivity)]
    nlinarith [log_le_sub_one_of_pos (by positivity : 0 < 2+2*C),log_nonneg div]
  rw [log_pow]
  calc
    _ ≤ (r:ℝ)*((3+2*C)*(1+log (L/M))) :=
      mul_le_mul_of_nonneg_left price (by positivity)
    _ = (r:ℝ)*(1+log (L/M))*(3+2*C) := by ring
    _ ≤ 2*η*ρ*L*(3+2*C) := mul_le_mul_of_nonneg_right
      ((le_div_iff₀ pw).mp count) (by positivity)
    _ ≤ 2*η*12*L*(3+2*C) := by gcongr
    _ = _ := by ring

end
end Ulam.Moment
