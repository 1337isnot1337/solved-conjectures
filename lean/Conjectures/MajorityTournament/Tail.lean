module

public import Conjectures.MajorityTournament.TailPrefix
public import Conjectures.MajorityTournament.TailRow

/-!
# Summing the large-degree tail

The prefix constraint supplies at least one additional factor of 15/16
for every six positions, independently of the degree cutoff.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament
open Finset
open Rotation
open scoped Classical

namespace Tail

theorem geometric (m : ℕ) :
    (∑ x ∈ range (6*m), (15/16:ℚ)^(x/6)) + 96*(15/16:ℚ)^m = 96 := by
  induction m with
  | zero => simp
  | succ n ih =>
    have block : (∑ x ∈ range 6, (15/16:ℚ)^((6*n+x)/6)) = 6*(15/16:ℚ)^n := by
      trans ∑ _ ∈ range 6, (15/16:ℚ)^n
      · apply sum_congr rfl
        intro x hx
        have := mem_range.mp hx
        rw [show (6*n+x)/6 = n by omega]
      simp
    rw [Nat.mul_succ,sum_range_add,block,pow_succ,add_assoc,
      show 6*(15/16:ℚ)^n + 96*((15/16:ℚ)^n*(15/16)) = 96*(15/16:ℚ)^n by ring,ih]

theorem geometric_le (m : ℕ) : (∑ x ∈ range (3*m), (15/16:ℚ)^(x/6)) ≤ 96 := by
  calc
    _ ≤ ∑ x ∈ range (6*m), (15/16:ℚ)^(x/6) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)
    _ ≤ _ := le_trans (le_add_of_nonneg_right (by positivity)) (geometric m).le

end Tail

variable {m : ℕ} {G : ℕ → ℕ → Prop}

theorem tail_sum_le (ho : Ordered (3*m) G) (D : ℕ) :
    (∑ x ∈ range (3*m), if D ≤ deg (range (3*m)) G x then
      ((∑ s : Shifts m, rowScore (range (3*m)) G (coloring s) x : ℕ) : ℚ) / 3^m else 0) ≤
      (16:ℚ)/3 * 96 * (8/9)^(D/2) := by
  calc
    _ ≤ ∑ x ∈ range (3*m), (16:ℚ)/3 * (8/9)^(D/2) * (15/16)^(x/6) := by
      apply sum_le_sum
      intro x hx
      split
      next hd =>
        have hx' := mem_range.mp hx
        have more := (ho.profile_bounds hx').1
        apply le_trans (Tail.row ho.toTournament hx')
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      next => positivity
    _ ≤ (16:ℚ)/3 * (8/9)^(D/2) * 96 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (Tail.geometric_le m) (by positivity)
    _ = _ := by ring

theorem tail_sum (ho : Ordered (3*m) G) :
    (∑ x ∈ range (3*m), if 186 ≤ deg (range (3*m)) G x then
      ((∑ s : Shifts m, rowScore (range (3*m)) G (coloring s) x : ℕ) : ℚ) / 3^m else 0) <
      (1:ℚ)/100 := by
  apply lt_of_le_of_lt (tail_sum_le ho 186)
  norm_num

end MajorityTournament
