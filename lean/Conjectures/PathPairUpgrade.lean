import Conjectures.PathPairMonotone

/-! For graphs on more than k vertices one can attain maximum degree
exactly k by filling in one neighborhood. Other degrees increase by at
most one. -/

namespace PathPair
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

theorem upgrade {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hn : k < n) (pair : PathPairable G) (cap : G.maxDegree ≤ k) :
    ∃ H : SimpleGraph (Fin n), PathPairable H ∧ H.maxDegree = k := by
  rcases cap.eq_or_lt with eq|low
  · exact ⟨G,pair,eq⟩
  let v : Fin n := ⟨k,hn⟩
  have sub : G.neighborFinset v ⊆ univ.erase v := by
    intro y hy
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hy).ne.symm,mem_univ _⟩
  have enough : k ≤ (univ.erase v).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨S,incl,inside,size⟩ :=
    exists_subsuperset_card_eq sub ((G.degree_le_maxDegree v).trans cap) enough
  have outside : v ∉ S := fun hv => notMem_erase _ _ (inside hv)
  let H : SimpleGraph (Fin n) := {
    Adj := fun x y => G.Adj x y ∨ (x=v ∧ y∈S) ∨ (y=v ∧ x∈S)
    symm := ⟨fun _ _ h => h.elim (fun e => Or.inl e.symm) (fun h => Or.inr h.symm)⟩
    loopless := ⟨fun x h => by
      rcases h with e|⟨eq,hx⟩|⟨eq,hx⟩
      · exact e.ne rfl
      · exact outside (eq ▸ hx)
      · exact outside (eq ▸ hx)⟩ }
  let _ : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  have ext : G ≤ H := fun _ _ e => Or.inl e
  have center : H.degree v = k := by
    have eq : H.neighborFinset v = S := by
      ext y
      rw [mem_neighborFinset]
      constructor
      · rintro (e|⟨_,hy⟩|⟨_,hv⟩)
        · exact incl ((G.mem_neighborFinset _ _).mpr e)
        · exact hy
        · exact (outside hv).elim
      exact fun hy => Or.inr (Or.inl ⟨rfl,hy⟩)
    rw [← card_neighborFinset_eq_degree,eq,size]
  refine ⟨H,pair.mono ext,le_antisymm ?_ (center ▸ H.degree_le_maxDegree v)⟩
  apply H.maxDegree_le_of_forall_degree_le
  intro x
  by_cases same : x = v
  · exact by rw [same,center]
  have grow : H.neighborFinset x ⊆ insert v (G.neighborFinset x) := by
    intro y hy
    rw [mem_neighborFinset] at hy
    rcases hy with h|⟨eq,_⟩|⟨eq,_⟩
    · exact mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr h)
    · exact (same eq).elim
    exact mem_insert.mpr (Or.inl eq)
  exact (card_le_card grow).trans ((card_insert_le _ _).trans
    (Nat.succ_le_of_lt ((G.degree_le_maxDegree x).trans_lt low)))

end
end PathPair
