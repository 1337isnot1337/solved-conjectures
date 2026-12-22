import Conjectures.YanPengSparsePerfection.Lagrange

/-! The elementary symmetric sums on any subset decrease with the
degree under a simplex weighting. This gives a fixed lower bound on
the coefficient of the two-coordinate averaging gain. -/

namespace YanPengSparsePerfection.Gap
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {x : V → ℝ}

theorem esym_step (hx : x ∈ simplex V) (S : Finset V) (k : ℕ) :
    esym (k+1) S x ≤ esym k S x := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    have he : powersetCard (k+1) (∅ : Finset V) = ∅ := by simp
    exact le_trans (le_of_eq (show esym (k+1) ∅ x = 0 by rw [esym,he,sum_empty]))
      (esym_nonneg _ _ fun i _ => hx.1 i)
  | @insert a S ha ih =>
    cases k with
    | zero =>
      have h : ∑ i ∈ insert a S, x i ≤ 1 := by
        rw [← hx.2]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hx.1 i
      change esym 1 (insert a S) x ≤ _
      rw [esym,powersetCard_one,sum_map]
      simpa [esym] using h
    | succ k =>
      rw [esym_insert _ ha,esym_insert k ha]
      exact add_le_add (ih (k+1)) (mul_le_mul_of_nonneg_left (ih k) (hx.1 a))

theorem coefficient (hx : x ∈ simplex V) (m : ℕ) {i j : V} {U : Finset V}
    (hij : i ≠ j) (hi : i ∉ U) (hj : j ∉ U) :
    esym (m+2) (insert i (insert j U)) x ≤ 4 * esym m U x := by
  have hu (l : V) : x l ≤ 1 := (simplex_subset_Icc hx).2 l
  have hE : 0 ≤ esym m U x := esym_nonneg _ _ fun k _ => hx.1 k
  have hE' := esym_step hx U m
  have hprod : x i * x j ≤ 1 := (mul_le_of_le_one_left (hx.1 j) (hu i)).trans (hu j)
  rw [esym_two m hij hi hj]
  calc
    _ ≤ esym m U x + (1+1) * esym m U x + 1 * esym m U x :=
      add_le_add (add_le_add ((esym_step hx U (m+1)).trans hE')
        (mul_le_mul (add_le_add (hu i) (hu j)) hE'
          (esym_nonneg _ _ fun k _ => hx.1 k) (by norm_num)))
        (mul_le_mul_of_nonneg_right hprod hE)
    _ = _ := by ring

end YanPengSparsePerfection.Gap
