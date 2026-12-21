import Conjectures.EightCycleCopy
import Conjectures.EightCycleSlice

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X Y : Type} {G : SimpleGraph X} {H : SimpleGraph Y} {i j k l n m h : ℕ}

namespace Repeat

variable [Fintype X] [Nonempty X] {J : SimpleGraph (Site X k l)}

theorem disjoint_limit (bound : ∀ H ≤ G, Ordinary H → H.edgeFinset.card ≤ h)
    (hle : J ≤ bank G k l) (o : Ordinary J) : J.edgeFinset.card ≤ h := by
  by_cases hOn : ∃ y, live J y
  · obtain ⟨y,hy⟩ := hOn
    obtain ⟨i,cover⟩ := one_copy hle o hy
    have sub : J.comap (entry l i) ≤ G := fun _ _ e =>
      at_entry.mp (hle (SimpleGraph.comap_adj.mp e))
    have inv : Function.LeftInverse (read (X:=X)) (entry l i) := fun _ => rfl
    exact (edges_comap cover).trans (bound _ sub (ordinary_comap inv cover o))
  rw [edges_zero hOn]
  exact Nat.zero_le _

end Repeat

end
end EightCycle
