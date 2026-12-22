import Conjectures.PathPairDefs

/-! Any partial pairing extends to a pairing of all the vertices when
the order of the graph is even. -/

namespace PathPair
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V}

theorem PathPairable.complete (h : PathPairable G) : Complete G :=
  fun I _ x y inj => h I x y inj.1

theorem complete_iff [Fintype V] (he : Even (Fintype.card V)) :
    Complete G ↔ PathPairable G := by
  refine ⟨?_,PathPairable.complete⟩
  intro h I _ x y inj
  let f := Sum.elim x y
  let R := {v : V // v ∉ Set.range f}
  let e : ((I ⊕ I) ⊕ R) ≃ V :=
    (Equiv.sumCongr (Equiv.ofInjective f inj) (Equiv.refl R)).trans
      (Equiv.sumCompl (fun v => v ∈ Set.range f))
  have even : Even (Fintype.card R) := by
    obtain ⟨n,hn⟩ := he
    have eq := Fintype.card_congr e
    rw [Fintype.card_sum,Fintype.card_sum] at eq
    exact ⟨n-Fintype.card I,by omega⟩
  obtain ⟨k,hk⟩ := even
  let u : (Fin k ⊕ Fin k) ≃ R := Fintype.equivOfCardEq (by simp [hk])
  let J := I ⊕ Fin k
  let a : (J ⊕ J) ≃ V := (Equiv.sumSumSumComm I (Fin k) I (Fin k)).trans
    ((Equiv.sumCongr (Equiv.refl _) u).trans e)
  let X := fun i : J => a (.inl i)
  let Y := fun i : J => a (.inr i)
  have bij : Function.Bijective (Sum.elim X Y) := by
    have eq : Sum.elim X Y = a := by funext i; cases i <;> rfl
    rw [eq]
    exact a.bijective
  obtain ⟨p,path,sep⟩ := h J X Y bij
  exact ⟨fun i => p (.inl i),fun i => path (.inl i),fun i j ne =>
    sep (.inl i) (.inl j) (fun eq => ne (Sum.inl.inj eq))⟩

end
end PathPair
