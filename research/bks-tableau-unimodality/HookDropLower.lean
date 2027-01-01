import HookDropParts

/-! # The restricted-partition estimate for hooks -/

namespace HookAudit.Drops
open Finset

theorem parity (j : ℕ) : parts 2 2 j = if j%2 = 0 then 1 else 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [next 2 1 j]
    by_cases two : 2 ≤ j
    · rw [ite_eq_left ⟨le_rfl,two⟩,ih (j-2) (by omega)]
      simp [parts,start,show j ≠ 0 by omega]
      split_ifs <;> omega
    rw [ite_eq_right (by omega)]
    simp [parts,start]
    split_ifs <;> omega

private theorem three {j : ℕ} (h : 2 ≤ j) : 1 ≤ parts 2 3 j := by
  by_cases even : j%2 = 0
  · have := grow (show 2 ≤ 3 by decide) 2 j
    rwa [parity,ite_eq_left even] at this
  have p := grow (show 2 ≤ 3 by decide) 2 (j-3)
  rw [parity,ite_eq_left (by omega)] at p
  rw [next 2 2 j,ite_eq_left (by omega)]
  exact p.trans (le_add_of_nonneg_left (nonnegative _ _ _))

private theorem large {v j : ℕ} (hv : 3 ≤ v) (hj : v-2 ≤ j) :
    parts 2 v (v-2) ≤ parts 2 v j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases small : j < v
    · rcases (show j = v-2 ∨ j = v-2+1 by omega) with rfl|rfl
      · exact le_rfl
      rw [stable (show v-2 ≤ v-1 by omega) (by omega : v-1 ≤ v)]
      have := lift_max (show 0 < v-2 by omega) (v-1)
      rwa [show v-1+1 = v by omega] at this
    have t := pad (by decide : 0 < 2) (by omega : 2 ≤ v) (j-2)
    rw [show j-2+2 = j by omega] at t
    exact (ih (j-2) (by omega) (by omega)).trans t

/-- One sum covers every single-factor subtraction up to degree u+v−1. -/
theorem hook_estimate {v k : ℕ} (hv : 3 ≤ v) (hk : 2*v-2 ≤ k) :
    ∑ j ∈ range (v-1), parts 2 v j ≤ parts 2 v k := by
  induction v,hv using Nat.le_induction with
  | base =>
    have h : parts 2 3 1 = 0 := by
      rw [stable (by decide : 1 ≤ 2) (by decide : 2 ≤ 3),parity]
      decide
    rw [show 3-1 = 1+1 by rfl,sum_range_succ,h,add_zero,sum_range_one,constant]
    exact three (by omega)
  | succ v hv ih =>
    have e : (∑ j ∈ range (v-1), parts 2 (v+1) j) =
        ∑ j ∈ range (v-1), parts 2 v j := by
      refine sum_congr rfl fun j hj => ?_
      exact stable (by have := mem_range.mp hj; omega) (Nat.le_succ _) _
    rw [show v+1-1 = v-1+1 by omega,sum_range_succ,e,next _ v k,ite_eq_left (by omega)]
    exact add_le_add (ih (by omega)) (large (by omega) (by omega))

end HookAudit.Drops
