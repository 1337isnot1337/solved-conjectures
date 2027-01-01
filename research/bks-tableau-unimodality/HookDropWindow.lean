import HookDropLower
import HookDropOne

/-!
# The coefficient window where no two numerator factors contribute
-/

namespace HookAudit.Drops
open Finset

theorem denominator {b : ℕ} (hb : b = 1 ∨ b = 2) (s : ℕ) :
    factors (List.range' b s) (parts b (b-1+s)) = start := by
  induction s with
  | zero => rcases hb with rfl | rfl <;> rfl
  | succ s ih =>
    have e : parts b (b-1+(s+1)) = extend (b+s) (parts b (b-1+s)) := by
      rw [← Nat.add_assoc,parts,ite_eq_left (by omega),show b-1+s+1 = b+s by omega]
    rw [e,List.range'_1_concat,factors_append,factors,factors, factors_comm,
      reduce (by omega),ih]

private theorem unchanged {b k : ℕ} (h : k < b) (s : ℕ) (f : Seq) :
    factors (List.range' b s) f k = f k := by
  induction s generalizing b with
  | zero => rfl
  | succ s ih =>
    rw [List.range',factors,← factors_comm,diff,ite_eq_right (by omega),
      sub_zero,ih (by omega)]

private theorem subtract {b k s : ℕ} (enough : k < b+s) (small : k < 2*b) (f : Seq) :
    factors (List.range' b s) f k = f k - ∑ j ∈ range (k+1-b), f j := by
  induction s generalizing b with
  | zero =>
    rw [unchanged (by omega),show k+1-b = 0 by omega]
    simp
  | succ s ih =>
    by_cases low : k < b
    · rw [unchanged low,show k+1-b = 0 by omega]
      simp
    rw [List.range',factors,← factors_comm,diff,ite_eq_left (by omega),
      unchanged (by omega : k-b < b+1),ih (by omega) (by omega),
      show k+1-(b+1) = k-b by omega,show k+1-b = k-b+1 by omega,sum_range_succ]
    omega

def hookDiff (u v : ℕ) : Seq :=
  factors (List.range' (u+1) v) (parts 2 v)

def pairDiff (u v : ℕ) : Seq :=
  diff (u+v) (diff (u-1) (factors (List.range' (u+1) (v-2))
    (extend v (parts 1 (v-2)))))

/-- Positivity in the two remaining degrees for hooks with both ends at least three. -/
theorem hook_nonneg {u v k : ℕ} (hv : 3 ≤ v) (hle : v ≤ u)
    (lo : u+v-2 ≤ k) (hi : k ≤ u+v-1) :
    0 ≤ hookDiff u v k := by
  have h := hook_estimate hv (show 2*v-2 ≤ k by omega)
  have q : ∑ j ∈ range (k+1-(u+1)), parts 2 v j ≤ ∑ j ∈ range (v-1), parts 2 v j :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ => nonnegative _ _ j)
  rw [hookDiff,subtract (by omega) (by omega)]
  omega

private theorem initial {v j : ℕ} (h : j < v) (f : Seq) : extend v f j = f j := by
  rw [extend, dite_eq_right (by omega)]

/-- Positivity in the two remaining degrees for one interior cell and both ends at least three. -/
theorem pair_nonneg {u v k : ℕ} (hv : 3 ≤ v) (hle : v ≤ u)
    (lo : u+v-3 ≤ k) (hi : k ≤ u+v-2) :
    0 ≤ pairDiff u v k := by
  have e : (∑ j ∈ range (k+1-(u+1)), extend v (parts 1 (v-2)) j) =
        ∑ j ∈ range (k+1-(u+1)), parts 1 (v-2) j := by
    refine sum_congr rfl fun j hj => initial ?_ _
    have := mem_range.mp hj
    omega
  have q : ∑ j ∈ range (k+1-(u+1)), parts 1 (v-2) j ≤ ∑ j ∈ range (v-2), parts 1 (v-2) j :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ => nonnegative _ _ j)
  have p := pair_estimate (a := v-2) (k := k) (s := k-(u-1))
    (by omega) (by omega) (by omega)
  rw [show v-2+2 = v by omega] at p
  rw [pairDiff,diff,ite_eq_right (by omega),sub_zero,diff,ite_eq_left (by omega),
    unchanged (by omega : k-(u-1) < u+1),initial (by omega : k-(u-1) < v),
    subtract (by omega) (by omega),e]
  omega

end HookAudit.Drops
