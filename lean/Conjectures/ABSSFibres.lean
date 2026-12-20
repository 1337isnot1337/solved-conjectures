import Conjectures.ABSSTests

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {U V : Type}

theorem union_size {s p q : Finset U} {a b : ℝ} (hp : (p.card:ℝ) ≤ a)
    (hq : (q.card:ℝ) ≤ b) (cover : ∀ x ∈ s, x ∈ p ∨ x ∈ q) :
    (s.card:ℝ) ≤ a+b := by
  have h : s ⊆ p ∪ q := fun x hx => mem_union.mpr (cover x hx)
  have r := (card_le_card h).trans (card_union_le p q)
  apply (Nat.cast_le.mpr r).trans
  rw [Nat.cast_add]
  exact add_le_add hp hq

theorem by_fibers [DecidableEq V] (p : Finset U) (q : Finset V) (f : U → V)
    (maps : ∀ x ∈ p, f x ∈ q) {m n : ℝ} (total : (q.card:ℝ) ≤ m)
    (cap : ∀ y ∈ q, ((p.filter (fun x => f x = y)).card:ℝ) ≤ n) (pos : 0 ≤ n) :
    (p.card:ℝ) ≤ m*n := by
  have e : (p.card:ℝ) = ∑ x ∈ p, (1:ℝ) := by simp
  rw [e,← sum_fiberwise_of_maps_to maps]
  have u (y : V) (hy : y ∈ q) : ∑ _ ∈ p.filter (fun x => f x = y), (1:ℝ) ≤ n := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using cap y hy
  apply (sum_le_sum u).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right total pos

theorem size_le {p q : Finset V} {m : ℝ} (bound : (q.card:ℝ) ≤ m)
    (incl : ∀ x ∈ p, x ∈ q) : (p.card:ℝ) ≤ m :=
  (Nat.cast_le.mpr (card_le_card incl)).trans bound

theorem sigma_size (p : Finset U) (q : U → Finset V) {m n : ℝ} (total : (p.card:ℝ) ≤ m)
    (cap : ∀ y ∈ p, ((q y).card:ℝ) ≤ n) (pos : 0 ≤ n) :
    ((p.sigma q).card:ℝ) ≤ m*n := by
  rw [card_sigma,Nat.cast_sum]
  apply (sum_le_sum cap).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right total pos

end
end ABSS
