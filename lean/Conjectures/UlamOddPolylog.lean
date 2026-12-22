import Conjectures.UlamOddFinishDefs
import Conjectures.UlamOddLossDefs
import Conjectures.UlamOddAlignAsymptotic
import Conjectures.UlamOddRule

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}
open Duo

namespace Low
variable [DecidableEq V] {C T U : Finset V} {G M : System V} {p i j : ℕ} {u : Equiv.Perm V}

open Align

structure Window (d n : ℕ) (t : ℝ) : Prop where
  hd : 2 ≤ d
  pn : 0 < n
  pt : 1 ≤ t
  large : 16 ≤ log n
  ar : (arity d:ℝ) ≤ log n
  rule : (rules (arity d):ℝ) ≤ log n
  wide : (log n)^(budget d+10) ≤ t
  short : t * (log n)^(2*budget d+10) < n

theorem windows (hd : 2 ≤ d) :
    ∀ᶠ n : ℕ in atTop, ∀ {t : ℝ}, Middle d n t → Window d n t := by
  have ls : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have above (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ≤ log n := ls.eventually (eventually_ge_atTop x)
  filter_upwards [split_scale hd (2*budget d+10) (le_refl 1),above 16,above (arity d),
    above (rules (arity d))] with n scale large ar rule
  intro t mid
  have hl : 1 ≤ log n := by linarith only [large]
  have s := scale mid (le_refl 1) (one_le_pow₀ hl)
  have big : 1 < (n:ℝ)^(alpha d/1000:ℝ) := lt_of_lt_of_le (by norm_num) s.big
  refine ⟨hd,by exact_mod_cast s.npos,s.tge,large,ar,rule,?_,?_⟩
  · exact (pow_le_pow_right₀ hl (by omega : budget d+10 ≤ 2*budget d+10)).trans
      (s.labels.trans ((le_self_pow₀ s.ge (by decide : (10000:ℕ) ≠ 0)).trans s.low))
  refine lt_of_lt_of_le ?_ s.short
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (le_self_pow₀ s.tge (by omega : d+2 ≠ 0)) (pow_nonneg (zero_le_one.trans hl) _))
  exact mul_lt_mul_of_pos_left (s.labels.trans_lt
    (lt_self_pow₀ big (by decide : (1:ℕ) < 9999))) (pow_pos s.tpos _)

theorem bud (d : ℕ) : 6*d+14 ≤ budget d := by unfold budget; nlinarith

variable {t : ℝ} (s : Window d n t)
include s

theorem Window.ge : 1 ≤ log n := by linarith only [s.large]
theorem Window.pl : 0 < log n := zero_lt_one.trans_le s.ge
theorem Window.positive : 0 < t := zero_lt_one.trans_le s.pt
theorem Window.dim : (d:ℝ)+1 ≤ log n := by
  have : (d:ℝ)+1 ≤ arity d := by exact_mod_cast (show d+1 ≤ arity d by unfold arity; omega)
  exact this.trans s.ar

theorem Window.pbig : 2*arity d ≤ petals d n := by
  have v : (2:ℝ)*arity d ≤ (log n)^(2*d+8) := by
    apply le_trans _ (pow_le_pow_right₀ s.ge (show 2 ≤ 2*d+8 by omega))
    rw [sq]
    exact mul_le_mul (by linarith only [s.large]) s.ar (by positivity) s.pl.le
  exact_mod_cast v.trans (Nat.le_ceil _)

theorem Window.rate : (arity d:ℝ)*petals d n ≤ (log n)^(2*d+10) := by
  have l := one_le_pow₀ s.ge (n := 2*d+8)
  have z : (petals d n:ℝ) < (log n)^(2*d+8) + 1 := Nat.ceil_lt_add_one (zero_le_one.trans l)
  have b : (petals d n:ℝ) ≤ (log n)^(2*d+9) := by
    rw [pow_succ]
    nlinarith only [l,z,s.large]
  rw [pow_succ']
  exact mul_le_mul s.ar b (by positivity) s.pl.le

end Low

end
end Ulam.Odd
