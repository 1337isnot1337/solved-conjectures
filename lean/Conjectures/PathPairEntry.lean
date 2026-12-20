import Conjectures.PathPairEntryEdges

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I V W : Type} {G H : SimpleGraph V} {x y a c : I → V}

theorem enter.witness {i : I} {e : Sym2 V} (h : enter x y a c i e) :
    ∃ u : I ⊕ I, Sum.elim id id u = i ∧
      e = s(Sum.elim x y u, Sum.elim a c u) := by
  rcases h with h|h
  · exact ⟨.inl i,rfl,h⟩
  · exact ⟨.inr i,rfl,h⟩

theorem Routes.access {Z : Finset V} (rt : Routes G a c)
    (inj : Function.Injective (Sum.elim x y))
    (inside : ∀ i, a i ∈ Z ∧ c i ∈ Z) (outside : ∀ i, x i ∉ Z ∧ y i ∉ Z)
    (left : ∀ i, H.Adj (x i) (a i)) (right : ∀ i, H.Adj (y i) (c i))
    (hleft : ∀ i, ¬G.Adj (x i) (a i)) (hright : ∀ i, ¬G.Adj (y i) (c i)) :
    Routes (G ⊔ H) x y := by
  have excl : ∀ u : I ⊕ I, Sum.elim x y u ∉ Z :=
    Sum.rec (fun i => (outside i).1) (fun i => (outside i).2)
  have incl : ∀ u : I ⊕ I, Sum.elim a c u ∈ Z :=
    Sum.rec (fun i => (inside i).1) (fun i => (inside i).2)
  refine rt.attach left right hleft hright ?_
  intro i j e hi hj
  obtain ⟨u,rfl,hu⟩ := hi.witness
  obtain ⟨v,rfl,hv⟩ := hj.witness
  rcases Sym2.eq_iff.mp (hu.symm.trans hv) with eq|eq
  · exact congrArg (Sum.elim id id) (inj eq.1)
  exact False.elim (excl u (eq.1.symm ▸ incl v))

end
end PathPair
