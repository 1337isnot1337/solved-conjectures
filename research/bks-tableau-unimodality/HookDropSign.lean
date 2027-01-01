import HookDropWindow

/-! # The exact signs for the two exceptional lists -/

namespace HookAudit.Drops

/-- A specified exceptional comparison is down by one, all others are nonnegative. -/
def Sign (z : ℤ) (p : Prop) := (p → z = -1) ∧ (¬p → 0 ≤ z)

variable {u v k : ℕ}

theorem hook_sign (hv : 2 ≤ v) (hle : v ≤ u)
    (lo : u+v-2 ≤ k) (hi : k ≤ u+v-1) :
    Sign (hookDiff u v k) ((u+v+1)%2 = 1 ∧ k = u+v-1 ∧ v = 2) := by
  by_cases small : v = 2
  · subst v
    have e : hookDiff u 2 k = (if k%2 = 0 then 1 else 0) -
        (if u+1 ≤ k then 1 else 0) := by
      change diff (u+1+1) (diff (u+1) (parts 2 2)) k = _
      rw [diff,ite_eq_right (by omega),sub_zero,diff,parity,parity]
      split_ifs <;> omega
    rw [e,Sign]
    split_ifs <;> omega
  exact ⟨fun h => (small h.2.2).elim,fun _ => hook_nonneg (by omega) hle lo hi⟩

theorem pair_sign (hv : 2 ≤ v) (hle : v ≤ u)
    (lo : u+v-3 ≤ k) (hi : k ≤ u+v-2) :
    Sign (pairDiff u v k) ((u+v)%2 = 0 ∧ k = u+v-3 ∧ v = 2) := by
  by_cases small : v = 2
  · subst v
    have e : pairDiff u 2 k = (if k%2 = 0 then 1 else 0) -
        (if (k-(u-1))%2 = 0 then 1 else 0) := by
      change diff (u+2) (diff (u-1) (parts 2 2)) k = _
      rw [diff,ite_eq_right (by omega),sub_zero,diff,ite_eq_left (by omega),parity,parity]
    rw [e,Sign]
    split_ifs <;> omega
  exact ⟨fun h => (small h.2.2).elim,fun _ => pair_nonneg (by omega) hle lo hi⟩

end HookAudit.Drops
