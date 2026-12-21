import Conjectures.GrinshpanRecursion

namespace Grinshpan
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

/-- The alternating sum for the Koebe column telescopes to the sharp
factorial weight, and it vanishes through the truncation degree. -/
theorem explicit (hk : 0 < k) (hp : k ≤ P) (n : ℕ) :
    coeff n (remainder koebe inverse P k) = if P < n then weight n P k else 0 := by
  induction P,hp using Nat.le_induction with
  | base =>
    rw [real_leading hk,map_sub,coeff_X_pow]
    rcases lt_trichotomy k n with h|h|h
    · rw [ite_eq_right (Ne.symm h.ne),ite_eq_left h,sub_zero,first_weight h,
        ← product_eq hk le_rfl h.le,inverse_leading,one_mul]
    · subst n
      rw [power_diag koebe_zero,koebe_one,one_pow,ite_eq_left rfl,sub_self,ite_eq_right (lt_irrefl _)]
    rw [ite_eq_right h.ne,ite_eq_right (not_lt_of_ge h.le),power_zero koebe_zero h,sub_zero]
  | succ P hp ih =>
    have h := congrArg (coeff n) (adjacent hp)
    rw [map_add,coeff_C_mul,ih] at h
    rcases lt_trichotomy (P+1) n with hl|hl|hl
    · rw [ite_eq_left (by omega : P < n),product_eq hk (by omega) hl.le] at h
      rw [ite_eq_left hl]
      have he := split_weight hp (show P < n by omega)
      rw [segment_eq hl] at he
      exact add_right_cancel (h.trans he.symm)
    · subst n
      rw [ite_eq_left (Nat.lt_succ_self P),end_weight hp,product_eq hk (by omega) le_rfl] at h
      rw [ite_eq_right (lt_irrefl _)]
      exact add_right_cancel (h.trans (zero_add _).symm)
    rw [ite_eq_right (by omega : ¬P < n),power_zero koebe_zero hl,mul_zero,add_zero] at h
    rw [ite_eq_right (not_lt_of_ge hl.le)]
    exact h

theorem bound (h : Major (remainder f g P k) (remainder koebe inverse P k))
    (hk : 0 < k) (hp : k ≤ P) (hn : P < n) :
    ‖coeff n (remainder f g P k)‖ ≤ weight n P k := by
  have he := h n
  rwa [explicit hk hp,ite_eq_left hn] at he

theorem low (h : Major (remainder f g P k) (remainder koebe inverse P k))
    (hk : 0 < k) (hp : k ≤ P) (hn : n ≤ P) :
    coeff n (remainder f g P k) = 0 := by
  have he := h n
  rw [explicit hk hp,ite_eq_right (not_lt_of_ge hn)] at he
  exact norm_le_zero_iff.mp he

end
end Grinshpan
