import Conjectures.UlamOddLossAvoid
import Conjectures.UlamOddAlignAsymptotic
import Conjectures.UlamOddRule

namespace Ulam.Odd.Low
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {d n m : ℕ} {A B : System (Fin n)} {W C : Finset (Fin n)} {t : ℝ}

structure Limits (d n : ℕ) (t : ℝ) : Prop where
  hd : 2 ≤ d
  pos : 0 < n
  ge : 1 ≤ t
  base : 1 ≤ log n
  left : 16*(arity d:ℝ)^2 ≤ log n
  right : 8*(arity d:ℝ) ≤ log n
  size : 4*(rules (arity d):ℝ)*arity d ≤ log n
  growth : (log n)^(2*d+9) < t

theorem limits (hd : 2 ≤ d) :
    ∀ᶠ n : ℕ in atTop, ∀ {t : ℝ}, Middle d n t → Limits d n t := by
  have ls : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have above (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ≤ log n := ls.eventually (eventually_ge_atTop x)
  filter_upwards [Align.split_scale hd (2*d+9) (le_refl 1),above 1,
    above (16*(arity d:ℝ)^2),above (8*(arity d:ℝ)),above (4*(rules (arity d):ℝ)*arity d)]
    with n sc hl ha hb hc
  intro t ht
  have s := sc ht (le_refl 1) (one_le_pow₀ hl)
  have big := lt_of_lt_of_le (by norm_num : (1:ℝ)<100) s.big
  exact ⟨hd,by exact_mod_cast s.npos,s.tge,hl,ha,hb,hc,
    s.labels.trans_lt ((lt_self_pow₀ big (by norm_num : 1 < 10000)).trans_le s.low)⟩

variable (h : Limits d n t)
include h

theorem Limits.pt : 0 < t := zero_lt_one.trans_le h.ge
theorem Limits.pl : 0 < log n := zero_lt_one.trans_le h.base

theorem Limits.height_le : (Align.height n t:ℝ) ≤ 2*t*log n := by
  have b := one_le_mul_of_one_le_of_one_le h.ge h.base
  have w : (Align.height n t:ℝ) < t*log n + 1 := Nat.ceil_lt_add_one (zero_le_one.trans b)
  linarith only [w,b]

theorem Limits.petals_le : (petals d n:ℝ) ≤ 2*(log n)^(2*d+8) := by
  have b : 1 ≤ (log n)^(2*d+8) := one_le_pow₀ h.base
  have w : (petals d n:ℝ) < (log n)^(2*d+8) + 1 := Nat.ceil_lt_add_one (zero_le_one.trans b)
  linarith only [w,b]

end
end Ulam.Odd.Low
