import Conjectures.UlamPrepareDefs

namespace Ulam.Moment
open Finset Function Filter Real Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k K : ℕ} {S T : Finset (Fin 3 → Fin n)} {Q : System (Fin n)}
    {z d : ℝ} {x y w : Fin n}

theorem InHost.row_degree (h : InHost S Q) (y : Fin n) :
    (row S y).card ≤ degree Q y := by
  unfold degree
  rw [row_size]
  apply card_le_card_of_injOn edge
  · intro e he
    obtain ⟨he,ey⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨h.edge_mem _ he,ey ▸ hit_coordinate _ 1⟩
  intro e he f hf eq
  exact Pairs.edge_inj h.part (mem_filter.mp he).1 (mem_filter.mp hf).1 eq

theorem InHost.row_support (h : InHost S Q) :
    rows (row S) ⊆ Duo.supp Q := by
  intro y hy
  obtain ⟨e,he⟩ := (mem_filter.mp hy).2
  exact Duo.cover (h.edge_mem _ (mem_row.mp he)) (hit_coordinate _ 1)

theorem InHost.support_max (h : InHost S Q) (y : Fin n) :
    MaxRow (row S y) (Duo.supp Q).card := by
  constructor
  · intro x
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.snd
    · intro e he
      exact Duo.cover (h.edge_mem _ (mem_row.mp (mem_filter.mp he).1))
        (hit_coordinate _ 2)
    intro a ha b hb eq
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) eq
  intro x
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.fst
  · intro e he
    exact Duo.cover (h.edge_mem _ (mem_row.mp (mem_filter.mp he).1))
      (hit_coordinate _ 0)
  intro a ha b hb eq
  exact Prod.ext eq ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

end
end Ulam.Moment
