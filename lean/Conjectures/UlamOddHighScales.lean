import Conjectures.UlamOddAlignAsymptotic
import Conjectures.UlamOddRule

/-! Use a single polylogarithmic threshold for both the sizes of the retained families and the errors due to discarded vertices. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real
variable {n m d r j k i h b : ℕ} {A B J : System (Fin n)}
  {S T I U : Finset (Fin n)} {x : Fin n} {t z C N : ℝ}

open Align

def width (d : ℕ) := d*(d+3)

structure Level (d n : ℕ) (t : ℝ) : Prop where
  hd : 2 ≤ d
  pos : 0 < n
  ht : 1 ≤ t
  log : 1 < Real.log n
  ar : (arity d:ℝ) ≤ Real.log n
  base : 8*(arity d:ℝ)^2 ≤ Real.log n
  growth : ((rules (arity d):ℝ)+4)*((arity d:ℝ)*2)^(d+2) ≤ Real.log n
  branch : (rules (2*d):ℝ)*((arity d:ℝ)*2)^d ≤ Real.log n
  loss : 8*(arity d:ℝ)^(d+2)*(2:ℝ)^(d+3) ≤ Real.log n
  low : (Real.log n)^(d+5) < t
  high : (Real.log n)^(d+5)*t < (n:ℝ)

theorem levels (hd : 2 ≤ d) : ∀ᶠ n : ℕ in atTop, ∀ {t : ℝ}, Middle d n t → Level d n t := by
  have ls : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have above (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ≤ log n := ls.eventually (eventually_ge_atTop x)
  have w : d+5 ≤ width d := by
    unfold width
    nlinarith
  filter_upwards [split_scale hd (width d) (le_refl 1),ls.eventually (eventually_gt_atTop 1),
    above (arity d),above (8*(arity d:ℝ)^2),
    above (((rules (arity d):ℝ)+4)*((arity d:ℝ)*2)^(d+2)),
    above ((rules (2*d):ℝ)*((arity d:ℝ)*2)^d),above (8*(arity d:ℝ)^(d+2)*(2:ℝ)^(d+3))]
    with n scale hl ha hb hc he hf
  intro t mid
  have s := scale mid (le_refl 1) (one_le_pow₀ hl.le)
  have q := (pow_le_pow_right₀ hl.le w).trans s.labels
  have large := lt_of_lt_of_le (by norm_num : (1:ℝ)<100) s.big
  refine ⟨hd,by exact_mod_cast s.npos,s.tge,hl,ha,hb,hc,he,hf,?_,?_⟩
  · exact q.trans_lt ((lt_self_pow₀ large (by norm_num : 1 < 10000)).trans_le s.low)
  rw [mul_comm]
  refine lt_of_lt_of_le ?_ s.short
  exact (mul_le_mul_of_nonneg_right (le_self_pow₀ s.tge (by omega : d+2 ≠ 0))
    (pow_nonneg (zero_le_one.trans hl.le) _)).trans_lt
    (mul_lt_mul_of_pos_left (q.trans_lt (lt_self_pow₀ large (by norm_num : 1 < 9999)))
      (pow_pos s.tpos _))

variable (s : Level d n t)
include s

theorem Level.pt : 0 < t := zero_lt_one.trans_le s.ht
theorem Level.pl : 0 < Real.log n := zero_lt_one.trans s.log
theorem Level.ph : 0 < (height n t:ℝ) := by
  exact (mul_pos s.pt s.pl).trans_le (Nat.le_ceil _)

theorem Level.upper : (height n t:ℝ) ≤ 2*t*Real.log n := by
  have l := one_le_mul_of_one_le_of_one_le s.ht s.log.le
  have b : (height n t:ℝ) < t*Real.log n + 1 := Nat.ceil_lt_add_one (zero_le_one.trans l)
  linarith only [b,l]

theorem Level.limit {u : ℝ} {i : ℕ} (small : u ≤ Real.log n) (few : i ≤ d+4) :
    u*(Real.log n)^i ≤ (Real.log n)^(d+5) := by
  refine (mul_le_mul_of_nonneg_right small (pow_nonneg s.pl.le _)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ s.log.le (by omega)

end
end Ulam.Odd.High
