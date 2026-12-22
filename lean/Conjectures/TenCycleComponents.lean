import Conjectures.DukeErdosRodlTenCycles

/-! The components of a union of cliques with isolated vertices. -/

namespace DukeErdosRodlTenCycles.Sharp

open SimpleGraph Finset

abbrev Vertex (b s d : ℕ) := (Fin b × Fin s) ⊕ Fin d

variable {b s d : ℕ}

def label : Vertex b s d → Fin b ⊕ Fin d
  | .inl x => .inl x.1
  | .inr i => .inr i

/-- A clique on each of the `b` complete blocks, and `d` isolated vertices. -/
def cliques (b s d : ℕ) : SimpleGraph (Vertex b s d) where
  Adj u v := u ≠ v ∧ label u = label v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma same_label {u v : Vertex b s d} (path : (cliques b s d).Reachable u v) :
    label u = label v := by
  obtain ⟨p⟩ := path
  induction p with
  | nil => rfl
  | cons adj _ ih => exact adj.2.trans ih

open scoped Classical in
theorem component (hs : 0 < s) (u : Vertex b s d) :
    (univ.filter (fun v => (cliques b s d).Reachable u v)).card ≤ s := by
  let f : Vertex b s d → Fin s := Sum.elim Prod.snd (fun _ => ⟨0, hs⟩)
  refine le_trans (b := (univ : Finset (Fin s)).card) ?_ (by simp)
  apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
  intro v hv w hw eq
  have same := (same_label (mem_filter.mp hv).2).symm.trans (same_label (mem_filter.mp hw).2)
  rcases v with ⟨i,j⟩ | l <;> rcases w with ⟨i',j'⟩ | l' <;>
    simp_all [label, f]

end DukeErdosRodlTenCycles.Sharp
