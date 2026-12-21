import Conjectures.MooreNormEstimate

namespace MooreGap.Norm
open Real Filter
noncomputable section

def scale (d : ℕ) : ℝ := (d:ℝ)^(1/10:ℝ)

theorem powers (d : ℕ) : scale d ^ 5 = √(d:ℝ) ∧ scale d ^ 8 = (d:ℝ)^(4/5:ℝ) ∧
    scale d ^ 10 = d := by
  unfold scale
  rw [← rpow_mul_natCast (Nat.cast_nonneg _),← rpow_mul_natCast (Nat.cast_nonneg _),
    ← rpow_mul_natCast (Nat.cast_nonneg _),sqrt_eq_rpow]
  norm_num

theorem threshold {q : ℝ} (hq : 1 ≤ q) :
    ∃ t : ℕ, 1 ≤ t ∧ q^2 ≤ t ∧ (t:ℝ) ≤ 2*q^2 := by
  have ge := one_le_pow₀ hq (n:=2)
  have le := Nat.le_ceil (q^2)
  have hi := Nat.ceil_lt_add_one (sq_nonneg q)
  exact ⟨_,by exact_mod_cast ge.trans le,le,by linarith⟩

theorem large {a : ℝ} (ha : 0 < a) :
    ∀ᶠ d : ℕ in atTop, 4 ≤ d ∧ 1 ≤ scale d ∧ 1 ≤ a * scale d ^ 5 := by
  have up : Tendsto scale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4,up.eventually_ge_atTop 1,
    up.eventually_ge_atTop (1/a)] with d hd hq h
  refine ⟨hd,hq,?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ ha).mp (h.trans (le_self_pow₀ hq (by decide : 5 ≠ 0)))

theorem near {d n : ℕ} {a : ℝ} (hd : 4 ≤ d) (hq : 1 ≤ scale d)
    (ha : 0 < a) (la : a ≤ 1/100)
    (small : (Walk.M d 3:ℝ) - n ≤ a^2*scale d^8) :
    Walk.M d 3 < n + (d-2) := by
  have b : a^2*scale d^8 ≤ (1/100:ℝ)^2*scale d^10 := by gcongr; norm_num
  rw [(powers d).2.2] at b
  have gap : (Walk.M d 3:ℝ) < ((n + (d-2):ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_ofNat]
    linarith [show (4:ℝ) ≤ d by exact_mod_cast hd]
  exact_mod_cast gap

end
end MooreGap.Norm
