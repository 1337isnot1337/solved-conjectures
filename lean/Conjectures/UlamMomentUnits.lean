import Conjectures.UlamMomentDecay

namespace Ulam.Moment
open Finset Function Real Filter Ulam.Many
open scoped Classical
noncomputable section

variable {n m r k K : ℕ} {A : Link n} {R : Fin K → Fin n → Link n}

structure Units (k n m r : ℕ) : Prop extends Slack k n where
  km : 4 ≤ k
  positive : 0 < m
  base : (n:ℝ)^(1/4:ℝ) ≤ B n m
  root : (n:ℝ)^(1/4:ℝ) ≤ s m
  align : (log n)^(-(2*(k:ℝ))) ≤ μ k n m
  order : (r:ℝ) ≤ 20*log n

theorem eventually_units (hk : 4 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ {m r : ℕ}, 0 < m → Window k n m →
      (r:ℝ) ≤ 20*log n → Units k n m r := by
  filter_upwards [eventually_slack hk, window_power hk] with n h win
  intro m r hm w hr
  obtain ⟨l,r'⟩ := coarse hk h.big (win w).1
  exact ⟨h,hk,hm,l,r',(w.alignment hk h.big h.log_ge hm).1,hr⟩

theorem Units.np (h : Units k n m r) : 0 < (n:ℝ) := zero_lt_one.trans h.big

theorem Units.lp (h : Units k n m r) : 0 < log n := log_pos h.big

theorem Units.bp (h : Units k n m r) : 0 < B n m :=
  (Real.rpow_pos_of_pos h.np _).trans_le h.base

theorem Units.sp (h : Units k n m r) : 0 < s m := s_pos h.positive

theorem Units.mp (h : Units k n m r) : 0 < μ k n m :=
  (Real.rpow_pos_of_pos h.lp _).trans_le h.align

theorem Units.fit (h : Units k n m r) : 8*r^2 ≤ n := by
  have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg r) h.order 2)
    (by norm_num : (0:ℝ) ≤ 8)
  rw [mul_pow,← mul_assoc] at u
  exact_mod_cast u.trans h.length

theorem Units.inv_mu (h : Units k n m r) :
    (μ k n m)⁻¹ ≤ (log n)^(2*k) := by
  have z := one_div_le_one_div_of_le (rpow_pos_of_pos h.lp _) h.align
  rw [one_div,one_div,rpow_neg h.lp.le,inv_inv,
    show 2*(k:ℝ) = ((2*k:ℕ):ℝ) by push_cast; rfl,rpow_natCast] at z
  exact z

end
end Ulam.Moment
