import TriangleEdgeStep

/-! An integer lower approximation to Shearer's degree weights with a linear tail. -/

open Finset SimpleGraph
open scoped Classical
namespace TriangleFreeIndependenceRatio.Degree
open Edge
noncomputable section

universe u
variable {V : Type u} {G : SimpleGraph V} {S T A B : Finset V} {v w x y z : V}

/-- Rounded down through 42. The continuation is deliberately allowed to
be negative, so that even very large degrees need no separate hypothesis. -/
def f (i : ℕ) : ℤ :=
  if i ≤ 42 then
    [1000000, 500000, 400000, 340000, 298823, 268325, 244587, 225453, 209621, 196252,
      184779, 174800, 166024, 158233, 151260, 144976, 139277, 134080, 129318, 124935,
      120886, 117131, 113638, 110378, 107328, 104467, 101777, 99243, 96850, 94586,
      92441, 90405, 88470, 86627, 84870, 83193, 81590, 80056, 78587, 77178,
      75826, 74527, 73277].getD i 0
  else 73277 - 1240 * ((i : ℤ) - 42)

def g (i : ℕ) := f (i - 1) - f i

theorem through_26 {i : ℕ} (h : i ≤ 26) : 101777 ≤ f i := by
  interval_cases i <;> decide

theorem through_28 {i : ℕ} (h : i ≤ 28) : 96850 ≤ f i := by
  interval_cases i <;> decide

theorem support (i : ℕ) :
    99087 + 2690 * (27 - (i : ℤ)) + 1450 * ((i - 32 : ℕ) : ℤ) ≤ f i := by
  by_cases h : i ≤ 42
  · interval_cases i <;> decide
  rw [f, ite_eq_right h]
  omega

private lemma tail {i : ℕ} (h : 43 ≤ i) : g i = 1240 := by
  by_cases e : i = 43
  · rw [e]; decide
  rw [g, f, ite_eq_right (by omega), f, ite_eq_right (by omega)]
  omega

theorem value (i : ℕ) :
    (i + (1:ℤ)) * f i ≤ 1000000 + i * ((i:ℤ) - 1) * g i := by
  by_cases h : i ≤ 42
  · interval_cases i <;> decide
  rw [tail (by omega), f, ite_eq_right h]
  have k : (43 : ℤ) ≤ i := by omega
  nlinarith only [k, sq_nonneg ((i : ℤ) - 43)]

theorem fall {i : ℕ} (h : 1 ≤ i) : g (i + 1) ≤ g i := by
  by_cases hi : i ≤ 42
  · interval_cases i <;> decide
  rw [tail (by omega), tail (by omega)]

theorem decreasing {a b : ℕ} (ha : 1 ≤ a) (h : a ≤ b) : g b ≤ g a := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (fall (by omega)).trans ih

theorem tangent {a b : ℕ} (h : a ≤ b) :
    f b + ((b:ℤ) - a) * g b ≤ f a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have step : f (n + 1) + g (n + 1) = f n := by unfold g; rw [Nat.add_sub_cancel]; ring
    have cmp : ((n:ℤ) - a) * g (n + 1) ≤ ((n:ℤ) - a) * g n := by
      by_cases e : n = 0
      · have : a = 0 := by omega
        simp [this, e]
      exact mul_le_mul_of_nonneg_left (fall (by omega)) (by omega)
    rw [Nat.cast_succ]
    linarith only [cmp, step, ih]

theorem reverse_pair {i j : ℕ} (ia : 1 ≤ i) (ja : 1 ≤ j) :
    ((i:ℤ) - 1) * g i + ((j:ℤ) - 1) * g j ≤
      ((j:ℤ) - 1) * g i + ((i:ℤ) - 1) * g j := by
  rcases le_total i j with h|h
  · have hm := decreasing ia h
    linarith only [mul_nonneg (show (0:ℤ) ≤ j - (i:ℤ) by omega) (sub_nonneg.mpr hm)]
  · have hm := decreasing ja h
    linarith only [mul_nonneg (show (0:ℤ) ≤ i - (j:ℤ) by omega) (sub_nonneg.mpr hm)]

end
end TriangleFreeIndependenceRatio.Degree
