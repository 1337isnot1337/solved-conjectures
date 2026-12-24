import TriangleEdgeStep

/-! An integer lower approximation to Shearer's degree weights through degree 26. -/

open Finset SimpleGraph
open scoped Classical
namespace TriangleFreeIndependenceRatio.Degree
open Edge
noncomputable section

universe u
variable {V : Type u} {G : SimpleGraph V} {S T A B : Finset V} {v w x y z : V}

/-- Scaled by 10000 and rounded down at each step. The proof uses
only the checked inequalities below, so this list needs no external data. -/
def f (i : ℕ) : ℤ :=
  [10000, 5000, 4000, 3400, 2988, 2683, 2445, 2253, 2094, 1960,
    1845, 1745, 1657, 1579, 1509, 1446, 1389, 1337, 1289, 1245,
    1204, 1166, 1131, 1098, 1067, 1038, 1011].getD i 0

def g (i : ℕ) := f (i - 1) - f i

theorem value {i : ℕ} (h : i ≤ 26) :
    1011 ≤ f i ∧ (i + (1:ℤ)) * f i ≤ 10000 + i * ((i:ℤ) - 1) * g i := by
  interval_cases i <;> decide

theorem fall {i : ℕ} (h : 1 ≤ i) (k : i < 26) : g (i + 1) ≤ g i := by
  interval_cases i <;> decide

theorem decreasing {a b : ℕ} (ha : 1 ≤ a) (h : a ≤ b) (hb : b ≤ 26) :
    g b ≤ g a := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (fall (by omega) (by omega)).trans (ih (by omega))

theorem tangent {a b : ℕ} (h : a ≤ b) (hb : b ≤ 26) :
    f b + ((b:ℤ) - a) * g b ≤ f a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have step : f (n + 1) + g (n + 1) = f n := by unfold g; rw [Nat.add_sub_cancel]; ring
    have cmp : ((n:ℤ) - a) * g (n + 1) ≤ ((n:ℤ) - a) * g n := by
      by_cases e : n = 0
      · have : a = 0 := by omega
        simp [this, e]
      exact mul_le_mul_of_nonneg_left (fall (by omega) (by omega)) (by omega)
    rw [Nat.cast_succ]
    linarith only [cmp, step, ih (by omega)]

theorem reverse_pair {i j : ℕ} (ia : 1 ≤ i) (ib : i ≤ 26)
    (ja : 1 ≤ j) (jb : j ≤ 26) :
    ((i:ℤ) - 1) * g i + ((j:ℤ) - 1) * g j ≤
      ((j:ℤ) - 1) * g i + ((i:ℤ) - 1) * g j := by
  rcases le_total i j with h|h
  · have hm := decreasing ia h jb
    linarith only [mul_nonneg (show (0:ℤ) ≤ j - (i:ℤ) by omega) (sub_nonneg.mpr hm)]
  · have hm := decreasing ja h ib
    linarith only [mul_nonneg (show (0:ℤ) ≤ i - (j:ℤ) by omega) (sub_nonneg.mpr hm)]

end
end TriangleFreeIndependenceRatio.Degree
