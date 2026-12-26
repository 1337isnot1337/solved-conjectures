import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Basic

/-!
# Counting subsets after deletions

For each of the `n.choose l` larger sets indexed by `s`, let `z i` count the
vertices removed. At each level Chebyshev's sum inequality controls the
average number of extensions, weighted by the number of surviving subsets.
-/

namespace Boyer

open Finset

variable {ι : Type*}

/-- Deleting `z i` vertices decreases the possible extension count by at most `z i`. -/
theorem extension_sum (s : Finset ι) (z : ι → ℕ) (l j : ℕ) :
    s.card * (l - j) ≤ (∑ i ∈ s, (l - z i - j)) + ∑ i ∈ s, z i := by
  rw [← sum_add_distrib, ← sum_const_nat (s := s) (f := fun _ => l - j) (fun _ _ => rfl)]
  exact sum_le_sum fun i _ => by omega

/-- Weight each count of possible extensions by the number of surviving `j`-sets. -/
theorem extension_weight (s : Finset ι) (x : ι → ℕ) (j : ℕ) :
    (∑ i ∈ s, (x i).choose j) * (∑ i ∈ s, (x i - j)) ≤
      s.card * ((∑ i ∈ s, (x i).choose (j + 1)) * (j + 1)) := by
  have h : MonovaryOn (fun i => (x i).choose j) (fun i => x i - j) s := by
    intro a _ b _ hab
    change x a - j < x b - j at hab
    exact Nat.choose_le_choose _ (by omega)
  rw [sum_mul _ _ (j + 1)]
  simp_rw [Nat.choose_succ_right_eq]
  exact h.sum_mul_sum_le_card_mul_sum

/-- Cancel the level multiplicity by counting nested pairs of subsets. -/
theorem cancel_level {n k l m a : ℕ} (hkn : k ≤ n) (hkl : k ≤ l)
    (h : n.choose l * l.choose k * m.choose k ≤ n.choose k * a) :
    m.choose k * (n - k).choose (l - k) ≤ a := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos hkn)
  rw [Nat.choose_mul hkl] at h
  rwa [mul_comm (m.choose k), ← mul_assoc]

end Boyer
