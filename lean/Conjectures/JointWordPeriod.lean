import Conjectures.JointWordUnitFamily
import Mathlib.Dynamics.PeriodicPts.Defs

/-! The period at a specified label transfers from a root to each
positive power. Right switches away from its orbit preserve this period. -/

namespace FerayNonpower.Joint

open Finset Equiv Equiv.Perm Function FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {N d D n : ℕ} (W : Perm (Fin (N+1))) (x : Fin (N+1))

theorem label_period : cycleLength W x = minimalPeriod W x := by
  have hp : 0 < cycleLength W x :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,SameCycle.refl W x⟩⟩
  have hr : IsPeriodicPt W (cycleLength W x) x := by
    change (⇑W)^[cycleLength W x] x = x
    rw [Perm.iterate_eq_pow,cycle_return]
  refine le_antisymm (le_of_not_gt fun h => ?_) (hr.minimalPeriod_le hp)
  have he : (W ^ minimalPeriod W x) x = (W ^ 0) x := by
    rw [Perm.coe_pow,iterate_minimalPeriod]
    rfl
  exact (hr.minimalPeriod_pos hp).ne' (arc_injective W x (mem_range.mpr h) (mem_range.mpr hp) he)

theorem length_power (hd : 0 < d) :
    cycleLength (W ^ d) x = cycleLength W x / Nat.gcd (cycleLength W x) d := by
  rw [label_period,label_period,Perm.coe_pow,minimalPeriod_iterate_eq_div_gcd hd.ne']

theorem short_power (hd : 0 < d) (hh : cycleLength (W ^ d) x ≤ D) :
    cycleLength W x ≤ d * D := by
  rw [length_power W x hd] at hh
  have he := Nat.mul_le_mul hh (Nat.le_of_dvd hd (Nat.gcd_dvd_right (cycleLength W x) d))
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),Nat.mul_comm D] at he
  exact he

theorem length_within {y : Fin (N+1)} (hy : W.SameCycle x y) :
    cycleLength W y = cycleLength W x := by
  unfold cycleLength
  exact congrArg Finset.card (filter_congr fun _ _ => ⟨hy.trans,hy.symm.trans⟩)

theorem length_local (Q : Perm (Fin (N+1))) (ha : ∀ y, W.SameCycle x y → Q y = W y) :
    cycleLength Q x = cycleLength W x := by
  have he (k : ℕ) : (Q ^ k) x = (W ^ k) x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',pow_succ' W,Perm.mul_apply,Perm.mul_apply,ih]
      exact ha _ (sameCycle_pow_right.mpr (SameCycle.refl W x))
  unfold cycleLength
  apply congrArg Finset.card
  apply filter_congr
  intro y _
  constructor
  · intro hy
    obtain ⟨k,hk⟩ := hy.exists_nat_pow_eq
    rw [← hk,he]
    exact sameCycle_pow_right.mpr (SameCycle.refl W x)
  · intro hy
    obtain ⟨k,hk⟩ := hy.exists_nat_pow_eq
    rw [← hk,← he]
    exact sameCycle_pow_right.mpr (SameCycle.refl Q x)

theorem length_untouched [NeZero n] (w : Fin n → Bool) (u v : Fin n → Fin (N+1))
    (hu : ∀ k, D < cycleLength W (u k)) (hv : ∀ k, D < cycleLength W (v k))
    (hx : cycleLength W x ≤ D) :
    cycleLength (W * switches w true u v n) x = cycleLength W x := by
  apply length_local
  intro y hy
  have hm := (length_within W x hy).le.trans hx
  rw [Perm.mul_apply,switches_fixed w true (cycleLength W) u v y le_rfl
    (fun k _ => ⟨(hm.trans_lt (hu k)).ne,(hm.trans_lt (hv k)).ne⟩)]

end
end FerayNonpower.Joint
