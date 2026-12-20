import Conjectures.UlamOddPivot
import Mathlib.Data.Nat.Choose.Bounds

/-! The integer part of the transition edge count is feasible and retains at least half the transition mass. -/

namespace Ulam.Odd
open Finset Filter
open scoped Classical
noncomputable section

open Real

variable {n d : ℕ}

private theorem lower_binomial (hd : 2 ≤ d)
    (pn : 2*arity d ≤ n) (big : 2^(arity d)*(arity d).factorial ≤ n) :
    (n:ℝ)^(d+2) ≤ n.choose (arity d) := by
  let r := arity d
  have n1 : 1 ≤ (n:ℝ) := by
    exact_mod_cast (show 1 ≤ n by unfold arity at pn; omega)
  have hn : (n:ℝ)/2 ≤ ((n+1-r : ℕ):ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show n ≤ (n+1-r)*2 by unfold r; omega)
  have hr : (2:ℝ)^r * (r.factorial:ℝ) ≤ (n:ℝ) := by exact_mod_cast big
  calc
    _ ≤ ((n:ℝ)/2)^r / r.factorial := by
      rw [div_pow,div_div,le_div_iff₀ (by positivity)]
      refine (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (n:ℝ)^(d+2))).trans ?_
      rw [← pow_succ]
      exact pow_le_pow_right₀ n1 (by unfold r arity; omega)
    _ ≤ _ := (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn r)
      (by positivity)).trans (Nat.pow_le_choose _ _)

theorem root_one (hn : 1 < (n:ℝ)) (hl : 1 ≤ log n) (d : ℕ) : 1 ≤ root d n :=
  one_le_rpow (one_le_mul_of_one_le_of_one_le hn.le hl) (by positivity)

theorem targets (hd : 2 ≤ d) :
    ∀ᶠ n : ℕ in atTop, 1 < (n:ℝ) ∧ 1 ≤ log n ∧
      ∃ m : ℕ, 0 < m ∧ m ≤ n.choose (arity d) ∧ pivot d n / 2 ≤ m ∧ (m:ℝ) ≤ pivot d n := by
  have t : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_ge_atTop 1),eventually_ge_atTop 2,
    eventually_ge_atTop (2*arity d),eventually_ge_atTop (2^(arity d)*(arity d).factorial)]
    with n hl hn pn big
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 < (n:ℝ) := by linarith
  have x1 := root_one h1 hl d
  have lo : 2 ≤ pivot d n := by
    refine le_trans (h2.trans (le_self_pow₀ h1.le (by omega : d ≠ 0))) ?_
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ x1)
  have hi : pivot d n ≤ (n.choose (arity d):ℝ) := by
    have cmp : root d n ^ (d+1) ≤ (n:ℝ)^2 := by
      refine (pow_le_pow_right₀ x1 (by unfold arity; omega : d+1 ≤ arity d)).trans ?_
      rw [root_pow h1,sq]
      exact mul_le_mul_of_nonneg_left (log_le_self (by positivity)) (by positivity)
    refine le_trans ?_ (lower_binomial hd pn big)
    rw [pivot,pow_add (n:ℝ)]
    exact mul_le_mul_of_nonneg_left cmp (by positivity)
  let m := ⌊pivot d n⌋₊
  have top : (m:ℝ) ≤ pivot d n := Nat.floor_le (by linarith)
  have bot : pivot d n/2 ≤ m := by
    have close : pivot d n < (m:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  exact ⟨h1,hl,m,by exact_mod_cast (show 0 < (m:ℝ) by linarith),
    by exact_mod_cast top.trans hi,bot,top⟩

end
end Ulam.Odd
