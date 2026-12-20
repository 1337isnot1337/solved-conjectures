import Conjectures.PathPairTournament

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I V W X : Type} {G H : SimpleGraph V} {x y a c : I → V} {r J : ℕ}

namespace Reserve

def designated (tag : V → Fin 7) (A : V → Finset X) (f : Fin 7 → X → V) (v w : V) :=
  ∃ i, allow (tag v) i ∧ ∃ p ∈ A v, f i p = w

def wire (tag : V → Fin 7) (A : V → Finset X) (f : Fin 7 → X → V) :
    SimpleGraph V := fromRel (designated tag A f)

theorem wired {tag : V → Fin 7} {A : V → Finset X} {f : Fin 7 → X → V}
    (key : ∀ i x, tag (f i x) = i) {v : V} {x : X} {i : Fin 7}
    (h : allow (tag v) i) (hx : x ∈ A v) :
    (wire tag A f).Adj v (f i x) := by
  refine ⟨?_,Or.inl ⟨i,h,x,hx,rfl⟩⟩
  intro e
  have a : tag v = i := (congrArg tag e).trans (key i x)
  exact irrel i (a ▸ h)

private theorem incoming [Fintype V] {A : V → Finset X} {f : X → V} (hf : Injective f)
    (bound : ∀ x, (univ.filter fun v => x ∈ A v).card ≤ J) (u : V) :
    ∃ s : Finset V, s.card ≤ J ∧ ∀ v, (∃ x ∈ A v, f x = u) → v ∈ s := by
  by_cases h : ∃ x, f x = u
  · obtain ⟨x,rfl⟩ := h
    refine ⟨_,bound x,?_⟩
    rintro v ⟨y,hv,e⟩
    exact mem_filter.mpr ⟨mem_univ _,hf e ▸ hv⟩
  refine ⟨∅,by simp,?_⟩
  rintro v ⟨x,_,e⟩
  exact (h ⟨x,e⟩).elim

theorem wire_degree [Fintype V] (tag : V → Fin 7) {A : V → Finset X} {f : Fin 7 → X → V}
    (hf : ∀ i, Injective (f i)) (small : ∀ v, (A v).card ≤ r)
    (bound : ∀ x, (univ.filter fun v => x ∈ A v).card ≤ J) :
    (wire tag A f).maxDegree ≤ 7*(r+J) := by
  apply maxDegree_le_of_forall_degree_le
  intro u
  choose s b h using (fun i => incoming (hf i) bound u)
  let B (i : Fin 7) := (A u).image (f i) ∪ s i
  have sub : (wire tag A f).neighborFinset u ⊆ univ.biUnion B := by
    intro v hv
    rw [mem_neighborFinset] at hv
    rcases hv.2 with ⟨i,_,x,hx,e⟩ | ⟨i,_,m⟩
    · exact mem_biUnion.mpr ⟨i,mem_univ _,mem_union_left _ (mem_image.mpr ⟨x,hx,e⟩)⟩
    · exact mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _ (h i v m)⟩
  have cap (i) : (B i).card ≤ r+J :=
    (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (small u)) (b i))
  rw [← card_neighborFinset_eq_degree]
  refine (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum fun i _ => cap i).trans ?_))
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

end Reserve
end
end PathPair
