import HookDropParts

/-! # The restricted-partition estimate for a single interior cell -/

namespace HookAudit.Drops
open Finset

theorem unique {l : List ℕ} {x y : Seq} (pos : ∀ i ∈ l, 0 < i)
    (e : factors l x = factors l y) : x = y := by
  funext k
  apply Int.modEq_zero_iff.mp
  exact cancel_all (m := 0) (K := k) pos (by rw [e]; exact fun _ _ => Int.ModEq.rfl) k le_rfl

private theorem no_one {a : ℕ} (h : 1 ≤ a) : diff 1 (parts 1 a) = parts 2 a := by
  induction a,h using Nat.le_induction with
  | base => exact reduce (by decide : 0 < 1) start
  | succ a ha ih =>
    apply unique (l := [a+1]) (by simp)
    change diff (a+1) (diff 1 (parts 1 (a+1))) = diff (a+1) (parts 2 (a+1))
    have ep : parts 2 (a+1) = extend (a+1) (parts 2 a) := by rw [parts,ite_eq_left (by omega)]
    rw [diff_comm,parts,ite_eq_left (by omega),reduce (Nat.succ_pos a),ih,
      ep,reduce (Nat.succ_pos a)]

/-- Remove one largest part, then pad with ones. -/
private theorem assemble {a k : ℕ} (high : 2*a ≤ k) :
    ∑ j ∈ range (a+1), parts 1 a j ≤ parts 1 a k + 1 := by
  induction a with
  | zero =>
    have := nonnegative 1 0 k
    rw [sum_range_one,constant]
    omega
  | succ a ih =>
    have e : (∑ j ∈ range (a+1), parts 1 (a+1) j) =
        ∑ j ∈ range (a+1), parts 1 a j := by
      refine sum_congr rfl fun j hj => ?_
      exact stable (by have := mem_range.mp hj; omega) (Nat.le_succ _) _
    have p := ones (by omega : 1 ≤ a+1) (show a+1 ≤ k-(a+1) by omega)
    rw [sum_range_succ,e,next _ a k,ite_eq_left (by omega)]
    specialize ih (by omega)
    omega

/-- Bound the partitions of a+1 with largest part from 2 to i,
using the cumulative counts after adjoining ones. -/
private theorem strip {a i : ℕ} (low : 1 ≤ i) (high : i ≤ a) :
    parts 2 i (a+1) + parts 1 a (a-i) ≤ parts 1 a (a-1) := by
  induction i,low using Nat.le_induction with
  | base => simp [show parts 2 1 = start by rfl,start]
  | succ i hi ih =>
    specialize ih (by omega)
    have p := grow high 2 (a-i)
    have e := congrFun (no_one (by omega : 1 ≤ a)) (a-i)
    rw [diff,ite_eq_left (by omega),show a-i-1 = a-(i+1) by omega] at e
    rw [next _ i (a+1),ite_eq_left (by omega),show a+1-(i+1) = a-i by omega]
    omega

private theorem double {a : ℕ} (h : 1 ≤ a) :
    parts 1 a (a+1) + 1 ≤ 2 * parts 1 a a := by
  have e := congrFun (no_one h) (a+1)
  rw [diff,ite_eq_left (by omega),Nat.add_sub_cancel] at e
  have t := strip h le_rfl
  rw [Nat.sub_self,constant] at t
  have := ones h (Nat.sub_le a 1)
  omega

theorem extended {v : ℕ} (hv : 0 < v) {f : Seq} (pos : ∀ j, 0 ≤ f j) (k : ℕ) :
    f k ≤ extend v f k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have := congrFun (reduce hv f) k
    rw [diff] at this
    split at this
    · have p := (pos (k-v)).trans (ih (k-v) (by omega))
      omega
    omega

theorem pair_estimate {a k s : ℕ} (ha : 1 ≤ a) (hk : 2*a+1 ≤ k)
    (hs : s = a ∨ (s = a+1 ∧ 2*a+2 ≤ k)) :
    (∑ j ∈ range a, parts 1 a j) + parts 1 a s ≤ extend (a+2) (parts 1 a) k := by
  have e := congrFun (reduce (show 0 < a+2 by omega) (parts 1 a)) k
  rw [diff,ite_eq_left (by omega)] at e
  have t := extended (show 0 < a+2 by omega) (nonnegative 1 a) (k-(a+2))
  have r := assemble (show 2*a ≤ k by omega)
  rw [sum_range_succ] at r
  rcases hs with rfl | ⟨rfl,h⟩
  · have p := ones ha (Nat.zero_le (k-(s+2)))
    rw [constant] at p
    omega
  have p := ones ha (show a ≤ k-(a+2) by omega)
  have := double ha
  omega

end HookAudit.Drops
