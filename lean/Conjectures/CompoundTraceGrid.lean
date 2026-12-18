import Conjectures.CompoundTraceSeparate

namespace CompoundTrace
open Finset
noncomputable section

variable {n b t N : ℕ} {s y r : ℝ}

def ratio (t : ℕ) : ℝ := 1 + 1 / t
def steps (n b t : ℕ) := height n b * 2 * t
abbrev Grid (n b t : ℕ) := Fin (2 * steps n b t + 1)

def point (n b t : ℕ) (i : Grid n b t) := ratio t ^ i.val / ratio t ^ steps n b t

theorem ratio_one (t : ℕ) : 1 ≤ ratio t := le_add_of_nonneg_right (by positivity)
theorem ratio_pos (t : ℕ) : 0 < ratio t := zero_lt_one.trans_le (ratio_one _)

theorem point_pos (i : Grid n b t) : 0 < point n b t i :=
  div_pos (pow_pos (ratio_pos _) _) (pow_pos (ratio_pos _) _)

theorem ratio_power (ht : 0 < t) : 2 ≤ ratio t ^ t := by
  refine le_trans ?_ (one_add_mul_le_pow (a:=1 / (t : ℝ)) ((show (-2:ℝ) ≤ 0 by norm_num).trans (by positivity)) t)
  rw [one_div,mul_inv_cancel₀ (by positivity : (t:ℝ) ≠ 0)]
  norm_num

theorem spread (n b : ℕ) (ht : 0 < t) :
    budget n b ^ 2 ≤ ratio t ^ steps n b t := by
  rw [steps,mul_comm (height n b * 2),pow_mul,budget,← pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (ratio_power ht) _

theorem first_above (hr : 1 ≤ r) (h1 : 1 ≤ y) (hN : y ≤ r ^ N) :
    ∃ i ≤ N, y ≤ r ^ i ∧ r ^ i ≤ r * y := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image ((range (N+1)).filter (fun i => y ≤ r ^ i)) id
    ⟨N,mem_filter.mpr ⟨mem_range.mpr (by omega),hN⟩⟩
  obtain ⟨hi,hy⟩ := mem_filter.mp hi
  refine ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),hy,?_⟩
  cases i with
  | zero => rw [pow_zero]; exact one_le_mul_of_one_le_of_one_le hr h1
  | succ i =>
    have hlt : r ^ i < y := by
      by_contra! h
      have hh : i+1 ≤ i :=
        hmin i (mem_filter.mpr ⟨mem_range.mpr (lt_trans (Nat.lt_succ_self i) (mem_range.mp hi)),h⟩)
      omega
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hlt.le (zero_le_one.trans hr)

theorem grid_close (ht : 0 < t) (hl : (budget n b ^ 2)⁻¹ ≤ s) (hu : s ≤ budget n b ^ 2) :
    ∃ i : Grid n b t, s ≤ point n b t i ∧ point n b t i ≤ ratio t * s := by
  have h := spread n b ht
  have hp := pow_pos (ratio_pos t) (steps n b t)
  have h1 : 1 ≤ s * ratio t ^ steps n b t := by
    rw [← div_le_iff₀ hp,one_div]
    exact ((inv_le_inv₀ hp (pow_pos (budget_pos _ _) _)).mpr h).trans hl
  have hN : s * ratio t ^ steps n b t ≤ ratio t ^ (2 * steps n b t) := by
    rw [mul_comm 2,pow_mul,sq]
    exact mul_le_mul_of_nonneg_right (hu.trans h) hp.le
  obtain ⟨i,hi,ha,hb⟩ := first_above (ratio_one t) h1 hN
  rw [← mul_assoc] at hb
  exact ⟨⟨i,Nat.lt_succ_of_le hi⟩,(le_div_iff₀ hp).mpr ha,(div_le_iff₀ hp).mpr hb⟩

end
end CompoundTrace
