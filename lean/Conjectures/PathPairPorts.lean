import Conjectures.PathPairMainSelect
import Conjectures.PathPairEmbed

namespace PathPair.Main
open Finset Price SimpleGraph
open scoped Classical
noncomputable section

variable {V X : Type} [Fintype V] [DecidableEq X] {r J : ℕ} {Z : Finset V}
    {L : V → Fin r → X} {f : X → V}

def link (Z : Finset V) (J : ℕ) (L : V → Fin r → X) (f : X → V) (v w : V) :=
  ∃ p, Entry Z J L v p ∧ f p = w

def wiring (Z : Finset V) (J : ℕ) (L : V → Fin r → X) (f : X → V) : SimpleGraph V :=
  fromRel (link Z J L f)

theorem Entry.adj {v : V} {p : X} (h : Entry Z J L v p) (inside : f p ∈ Z) :
    (wiring Z J L f).Adj v (f p) :=
  ⟨fun e => h.1 (e.symm ▸ inside),Or.inl ⟨p,h,rfl⟩⟩

/-- Repeated requests at a port contribute only one edge per terminal. -/
theorem incoming (inj : Function.Injective f) (Z : Finset V) (J : ℕ) (L : V → Fin r → X)
    (w : V) : ∃ U : Finset V, U.card ≤ J ∧ ∀ v, link Z J L f v w → v ∈ U := by
  classical
  by_cases live : ∃ v, link Z J L f v w
  · obtain ⟨v,p,h,rfl⟩ := live
    obtain ⟨_,light,i,rfl⟩ := h
    have bound : visits L (L v i) ≤ J :=
      le_of_not_gt (fun bad => light (mem_excluded.mpr ⟨i,bad⟩))
    let B := univ.filter fun t : V × Fin r => L t.1 t.2 = L v i
    refine ⟨B.image Prod.fst,card_image_le.trans bound,?_⟩
    rintro u ⟨a,⟨_,_,j,hj⟩,ha⟩
    exact mem_image.mpr ⟨(u,j),mem_filter.mpr ⟨mem_univ _,hj.trans (inj ha)⟩,rfl⟩
  · exact ⟨∅,by simp,fun v h => False.elim (live ⟨v,h⟩)⟩

theorem wiring_degree (inj : Function.Injective f) (Z : Finset V) (J : ℕ)
    (L : V → Fin r → X) : (wiring Z J L f).maxDegree ≤ r + J := by
  classical
  apply maxDegree_le_of_forall_degree_le
  intro w
  obtain ⟨U,hu,inc⟩ := incoming inj Z J L w
  let B := univ.image (fun i => f (L w i))
  have hb : B.card ≤ r := card_image_le.trans_eq (card_univ.trans (Fintype.card_fin _))
  have sub : (wiring Z J L f).neighborFinset w ⊆ B ∪ U := by
    intro v hv
    have h := (mem_neighborFinset _ _ _).mp hv
    rcases h.2 with ⟨p,⟨_,_,i,hi⟩,e⟩|e
    · exact mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,(congrArg f hi).trans e⟩)
    exact mem_union_right _ (inc v e)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (add_le_add hb hu))

end
end PathPair.Main
