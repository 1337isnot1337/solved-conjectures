import GPApexGeo

/-! # A leaf on a six-cycle with two further adjacent vertices -/

namespace GPInterval.Rank.Pair.Top.CycleLeaf
open Finset

abbrev side (u v : Fin 9) : Prop :=
  (u.val < 6 ∧ u.val + 1 = v.val) ∨ (u = 1 ∧ v = 6) ∨
  ((u = 3 ∨ u = 5) ∧ (v = 7 ∨ v = 8)) ∨ (u = 7 ∧ v = 8)

abbrev graph (u v : Fin 9) : Prop := side u v ∨ side v u

abbrev clique : Finset (Fin 9) := {7,8}

theorem sym (u v) : graph u v ↔ graph v u := or_comm

theorem loopless : ∀ u, ¬ graph u u := by decide

theorem leaf : ∀ v, graph 0 v → v = 1 := by decide

theorem cycle_route : LeafRoute graph 0 1 clique := by
  let W := (univ : Finset (Fin 9)) \ insert 6 clique
  have size : W.card = 6 := by decide
  have small : ∀ i : Fin 9, i ∈ W ↔ i.val < 6 := by decide
  have ord : PathOrder graph W Fin.val := by
    refine ⟨fun i hi => size.symm ▸ (small i).mp hi, ?_, fun _ _ _ _ => Fin.ext, ?_⟩
    · intro k hk
      rw [size] at hk
      exact ⟨⟨k,by omega⟩, (small _).mpr hk, rfl⟩
    intro i hi j _ next
    exact .inl (.inl ⟨(small i).mp hi, next⟩)
  refine ⟨6,5,Fin.val,by decide,by decide,by decide,by decide,ord,by decide,
    rfl,by decide,rfl,by decide,by decide,by decide,by decide,by decide,
    ?_,3,by decide,by decide,by decide⟩
  have twin : ∀ i ∈ W, graph i 7 ↔ graph i 8 := by decide
  intro i hi y hy edge v hv
  simp only [clique, mem_insert, mem_singleton] at hy hv
  rcases hy with rfl | rfl <;> rcases hv with rfl | rfl
  · exact edge
  · exact (twin i hi).mp edge
  · exact (twin i hi).mpr edge
  exact edge

/-- Attach 0 to 1 on the cycle 1 to 6, and make 7 and 8 adjacent
to each other and to both 3 and 5. Score five is attained. -/
theorem score_five : ∃ D, Orients graph D ∧ score D = 5 := by
  have cl : Clique graph clique := by unfold Clique; decide
  have attained := apex_geo sym loopless leaf cl cycle_route
  rwa [show clique.card = 2 by decide] at attained

end GPInterval.Rank.Pair.Top.CycleLeaf
