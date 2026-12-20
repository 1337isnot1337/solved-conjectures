import Conjectures.UlamPrepareDefs

namespace Ulam.Moment
open Finset Function Filter Real Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k K : ℕ} {S T : Finset (Fin 3 → Fin n)} {Q : System (Fin n)}
    {z d : ℝ} {x y w : Fin n}

theorem InHost.row_pair (h : InHost S Q) (y : Fin n) (q : Finset (Fin n))
    (P : Fin n × Fin n → Prop) [DecidablePred P]
    (use : ∀ x, P x → q ⊆ edge ![x.1,y,x.2]) :
    ((row S y).filter P).card ≤ codegree Q q := by
  apply card_le_card_of_injOn (fun x => edge ![x.1,y,x.2])
  · intro x hx
    obtain ⟨v,p⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h.edge_mem _ (mem_row.mp v),use x p⟩
  intro a ha b hb eq
  have e := Pairs.edge_inj h.part (mem_row.mp (mem_filter.mp ha).1)
    (mem_row.mp (mem_filter.mp hb).1) eq
  exact Prod.ext (congrFun e 0) (congrFun e 2)

theorem InHost.row_max (h : InHost S Q) (hz : 0 ≤ z)
    (l : ∀ e ∈ S, Protected Q z e) (y : Fin n) : MaxRow (row S y) z := by
  constructor
  · intro x
    by_cases e : ((row S y).filter fun e => e.1 = x).Nonempty
    · obtain ⟨⟨a,b⟩,hab⟩ := e
      obtain ⟨t,eq⟩ := mem_filter.mp hab
      change a = x at eq
      subst a
      refine le_trans (Nat.cast_le.mpr (h.row_pair y {x,y} (fun e => e.1 = x) ?_)) (l _ (mem_row.mp t)).1
      rintro ⟨v,w⟩ eq
      change v = x at eq
      subst v
      rw [vec_edge]
      simp
    rw [not_nonempty_iff_eq_empty.mp e,card_empty,Nat.cast_zero]
    exact hz
  intro x
  by_cases e : ((row S y).filter fun e => e.2 = x).Nonempty
  · obtain ⟨⟨a,b⟩,hab⟩ := e
    obtain ⟨t,eq⟩ := mem_filter.mp hab
    change b = x at eq
    subst b
    refine le_trans (Nat.cast_le.mpr (h.row_pair y {y,x} (fun e => e.2 = x) ?_)) (l _ (mem_row.mp t)).2
    rintro ⟨v,w⟩ eq
    change w = x at eq
    subst w
    rw [vec_edge]
    simp
  rw [not_nonempty_iff_eq_empty.mp e,card_empty,Nat.cast_zero]
  exact hz

end
end Ulam.Moment
