import Conjectures.UlamPrepareDefs

namespace Ulam.Moment
open Finset Function Filter Real Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k K : ℕ} {S T : Finset (Fin 3 → Fin n)} {Q : System (Fin n)}
    {z d : ℝ} {x y w : Fin n}

theorem trim_sub (S : Finset (Fin 3 → Fin n)) (z : ℝ) : trim S z ⊆ S :=
  filter_subset _ _

theorem InHost.sub (p : InHost S Q) (sub : T ⊆ S) : InHost T Q :=
  ⟨fun x hx y hy => p.part x (sub hx) y (sub hy),fun e he => p.edge_mem e (sub he)⟩

theorem rows_sub (h : T ⊆ S) : rows (row T) ⊆ rows (row S) := by
  intro y hy
  obtain ⟨a,ha⟩ := (mem_filter.mp hy).2
  exact mem_filter.mpr ⟨mem_univ _,a,mem_row.mpr (h (mem_row.mp ha))⟩

theorem keep_row (g : z ≤ ((row S y).card:ℝ)) : row (trim S z) y = row S y := by
  ext a
  rw [mem_row,mem_row]
  exact mem_filter.trans ⟨And.left, fun h => ⟨h,g⟩⟩

theorem trim_low (S : Finset (Fin 3 → Fin n)) (z : ℝ) (y : Fin n)
    (hy : y ∈ rows (row (trim S z))) : z ≤ ((row (trim S z) y).card:ℝ) := by
  obtain ⟨e,he⟩ := (mem_filter.mp hy).2
  have p : z ≤ ((row S y).card:ℝ) := (mem_filter.mp (mem_row.mp he)).2
  rwa [keep_row p]

theorem row_sum (S : Finset (Fin 3 → Fin n)) :
    ∑ y, ((row S y).card:ℝ) = S.card := by
  rw [← Nat.cast_sum,row_card]

theorem trim_loss (S : Finset (Fin 3 → Fin n)) (hz : 0 ≤ z) :
    (S.card:ℝ) ≤ (trim S z).card + (rows (row S)).card*z := by
  rw [← row_sum,← row_sum,← nsmul_eq_mul,← sum_const]
  rw [rows,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  split
  · by_cases a : z ≤ ((row S y).card:ℝ)
    · rw [keep_row a]
      exact le_add_of_nonneg_right hz
    exact (lt_of_not_ge a).le.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · next h =>
      rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,add_zero]
      exact Nat.cast_nonneg _

end
end Ulam.Moment
