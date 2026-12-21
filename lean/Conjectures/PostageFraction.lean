import Conjectures.PostageModuli
import Conjectures.PostageDecode

namespace Postage
open Finset
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {W : I → J → ℤ} {U : J → I → ℤ} {d p : ℕ}

variable {M : Moduli I} {D c : ℕ}

namespace Moduli
variable (M)

def frac (z : I → ℤ) (i : I) := (z i:ℝ) / (M.m i:ℝ)

omit [Fintype I] in
theorem real_pos (i : I) : 0 < (M.m i:ℝ) := Nat.cast_pos.mpr (M.pos _)

theorem real_vol : 0 < (M.volume:ℝ) := Nat.cast_pos.mpr M.vol_pos

omit [Fintype I] in
theorem cancel (z : I → ℤ) (i : I) :
    (M.m i:ℝ)*M.frac z i = re z i := mul_div_cancel₀ _ (M.real_pos i).ne'

omit [Fintype I] in
theorem frac_add (x y : I → ℤ) : M.frac (x+y) = M.frac x + M.frac y := by
  ext i
  simp [frac,add_div]

omit [Fintype I] in
theorem frac_sub (x y : I → ℤ) : M.frac (x-y) = M.frac x - M.frac y := by
  ext i
  simp [frac,sub_div]

theorem packed [DecidableEq I] (x : I → ℤ) :
    (M.pack x:ℝ) / M.volume = ∑ i, M.frac x i := by
  simp only [pack,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  rw [div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← div_eq_mul_inv,frac,div_eq_div_iff M.real_vol.ne' (M.real_pos i).ne',← M.join i,Nat.cast_mul]
  ring

theorem approx {z : I → ℤ}
    (hm : ∀ i, p ≤ M.m i ∧ M.m i ≤ p+D) (hb : ∀ i, |re z i| ≤ (c:ℝ)*p) :
    |(p:ℝ)*(∑ i, M.frac z i) - ∑ i, re z i| ≤ (Fintype.card I:ℝ) * (D * (c:ℝ)) := by
  rw [mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  obtain ⟨hl,hu⟩ := hm i
  have hl' : (p:ℝ) ≤ M.m i := by exact_mod_cast hl
  have hu' : (M.m i:ℝ) ≤ p+(D:ℝ) := by exact_mod_cast hu
  have hx : |M.frac z i| ≤ (c:ℝ) := by
    rw [frac,abs_div,abs_of_pos (M.real_pos i),div_le_iff₀ (M.real_pos i)]
    exact (hb i).trans (mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg c))
  rw [← M.cancel z i,← sub_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr hl')]
  exact mul_le_mul (by linarith) hx (abs_nonneg _) (Nat.cast_nonneg _)
end Moduli

end
end Postage
