import HookAudit

/-!
# Restricted partition coefficients

parts b v counts partitions using parts from b through v. We
need b = 1 and b = 2. All recurrences are exact over the integers.
-/

namespace HookAudit.Drops
open Finset

def extend (r : ℕ) (a : Seq) (j : ℕ) : ℤ :=
  if _h : 0 < r ∧ r ≤ j then a j + extend r a (j-r) else a j
termination_by j
decreasing_by omega

def parts (b : ℕ) : ℕ → Seq
  | 0 => start
  | v+1 => if b ≤ v+1 then extend (v+1) (parts b v) else parts b v

variable {b v j k : ℕ} {a : Seq}

theorem reduce {r : ℕ} (h : 0 < r) (a : Seq) : diff r (extend r a) = a := by
  funext j
  rw [diff,extend]
  split_ifs <;> omega

theorem next (b v j : ℕ) :
    parts b (v+1) j = parts b v j +
      if b ≤ v+1 ∧ v+1 ≤ j then parts b (v+1) (j-(v+1)) else 0 := by
  by_cases h : b ≤ v+1
  · rw [parts,ite_eq_left h]
    have p := congrFun (reduce (Nat.succ_pos v) (parts b v)) j
    unfold diff at p
    by_cases hj : v+1 ≤ j <;> simp [h,hj] at p ⊢ <;> omega
  simp [parts,h]

theorem nonnegative (b v j : ℕ) : 0 ≤ parts b v j := by
  induction v generalizing j with
  | zero => simp [parts,start]; split <;> omega
  | succ v ih =>
    induction j using Nat.strong_induction_on with
    | h j rec =>
      rw [next]
      have p := ih j
      split
      · have := rec (j-(v+1)) (by omega)
        omega
      omega

theorem grow {u : ℕ} (h : v ≤ u) (b j : ℕ) : parts b v j ≤ parts b u j := by
  induction u, h using Nat.le_induction with
  | base => exact le_rfl
  | succ u _ ih =>
    rw [next]
    split
    · have := nonnegative b (u+1) (j-(u+1))
      omega
    omega

theorem stable {u : ℕ} (h : j ≤ v) (l : v ≤ u) (b : ℕ) :
    parts b u j = parts b v j := by
  induction u, l using Nat.le_induction with
  | base => rfl
  | succ u _ ih =>
    rw [next,ite_eq_right (by omega),add_zero,ih]

theorem constant (b v : ℕ) : parts b v 0 = 1 := by
  rw [stable le_rfl (Nat.zero_le v),parts]
  rfl

private theorem step (b : ℕ) (pos : 0 < b) (j : ℕ) :
    parts b b j ≤ parts b b (j+b) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [next _ _ (j+(r+1)),ite_eq_left ⟨le_rfl,by omega⟩,Nat.add_sub_cancel]
  exact le_add_of_nonneg_left (nonnegative _ _ _)

theorem pad (pos : 0 < b) (h : b ≤ v) (j : ℕ) :
    parts b v j ≤ parts b v (j+b) := by
  induction v, h using Nat.le_induction generalizing j with
  | base => exact step b pos j
  | succ v _ ih =>
    induction j using Nat.strong_induction_on with
    | h j rec =>
      have t := ih j
      rw [next _ _ j,next _ _ (j+b)]
      split_ifs with a c
      · have e := rec (j-(v+1)) (by omega)
        rw [show j-(v+1)+b = j+b-(v+1) by omega] at e
        omega
      · omega
      · have := nonnegative b (v+1) (j+b-(v+1))
        omega
      omega

theorem ones (h : 1 ≤ v) (l : j ≤ k) : parts 1 v j ≤ parts 1 v k := by
  induction k, l using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (pad (by decide) h k)

/-- Increasing one largest part by one. -/
theorem lift_max (lo : 0 < j) (v : ℕ) : parts 2 v j ≤ parts 2 (v+1) (j+1) := by
  induction v with
  | zero => exact (by simp [parts,start,lo.ne'])
  | succ v ih =>
    rw [next _ v j,next _ (v+1) (j+1)]
    split_ifs
    · rw [show j+1-(v+1+1) = j-(v+1) by omega]
      exact add_le_add ih (grow (Nat.le_succ _) _ _)
    · omega
    · have := nonnegative 2 (v+1+1) (j+1-(v+1+1))
      omega
    omega

end HookAudit.Drops
