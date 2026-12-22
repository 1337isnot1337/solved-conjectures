import Conjectures.UlamPrepareDefs

namespace Ulam.Moment
open Finset Function Filter Real Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k K : ℕ} {S T : Finset (Fin 3 → Fin n)} {Q : System (Fin n)}
    {z d : ℝ} {x y w : Fin n}

theorem InHost.row_rare (h : InHost S Q) (hz : 0 ≤ z)
    (rare : ∀ p : Finset (Fin n), p.card = 2 → (codegree Q p:ℝ) ≤ z)
    (e : Fin n × Fin n) :
    (((rows (row S)).filter fun y => e ∈ row S y).card:ℝ) ≤ z := by
  let D := (rows (row S)).filter fun y => e ∈ row S y
  have mem : ∀ y ∈ D, ![e.1,y,e.2] ∈ S :=
    fun _ hy => mem_row.mp (mem_filter.mp hy).2
  by_cases ne : D.Nonempty
  · obtain ⟨y,hy⟩ := ne
    have distinct : e.1 ≠ e.2 := fun eq => (by decide : (0:Fin 3) ≠ 2)
      (h.part _ (mem y hy) _ (mem y hy) 0 2 eq)
    refine le_trans (Nat.cast_le.mpr ?_) (rare {e.1,e.2} (card_pair_eq_two_iff.mpr distinct))
    apply card_le_card_of_injOn (fun x => edge ![e.1,x,e.2])
    · intro x hx
      exact mem_filter.mpr ⟨h.edge_mem _ (mem x hx),by simp [vec_edge]⟩
    intro x hx v hv eq
    exact congrFun (Pairs.edge_inj h.part (mem x hx) (mem v hv) eq) 1
  change (D.card:ℝ) ≤ z
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
  exact hz

theorem MaxRow.increase {M : Link n} (h : MaxRow M d) (hd : d ≤ z) : MaxRow M z :=
  ⟨fun y => (h.1 y).trans hd,fun y => (h.2 y).trans hd⟩

end
end Ulam.Moment
