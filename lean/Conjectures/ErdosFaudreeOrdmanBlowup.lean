import Conjectures.ErdosFaudreeOrdmanCliqueRatio

/-! A pair design on the edges between the base vertices gives a
partition on any induced subgraph of the blow-up. Within each fibre
all edges, if present, form a single clique. -/

namespace ErdosFaudreeOrdmanRectangle.Lift
open Finset ErdosFaudreeOrdmanCliqueRatio
open scoped Classical
noncomputable section

variable {W V X B : Type} [Fintype W] [DecidableEq W] [Fintype V] [Fintype B]

theorem indexed_partition (G : SimpleGraph W) (K : B → Finset W)
    (valid : ∀ b, G.IsClique (K b : Set W))
    (unique : ∀ i j, G.Adj i j → ∃! b, i ∈ K b ∧ j ∈ K b) :
    cp G ≤ Fintype.card B := by
  refine (cp_le (F := univ.image K) ?_).trans (card_image_le.trans_eq card_univ)
  constructor
  · intro L h
    obtain ⟨b,_,rfl⟩ := mem_image.mp h
    exact valid b
  intro i j hij
  obtain ⟨b,h,uniq⟩ := unique i j hij
  refine ⟨K b,⟨mem_image_of_mem K (mem_univ _),h⟩,?_⟩
  rintro L ⟨hl,h'⟩
  obtain ⟨c,_,rfl⟩ := mem_image.mp hl
  exact congrArg K (uniq c h')

theorem blowup (G : SimpleGraph W) (R : V → V → Prop)
    (u : W → V) (x : W → X)
    (inj : Function.Injective fun i => (u i,x i))
    (adj : ∀ i j, i ≠ j → (G.Adj i j ↔ R (u i) (u j)))
    (K : B → Finset V) (l : B → V → X)
    (valid : ∀ b, ∀ i ∈ K b, ∀ j ∈ K b, i ≠ j → R i j)
    (cover : ∀ i j, i ≠ j → R i j → ∀ a c : X,
      ∃! b, (i ∈ K b ∧ j ∈ K b) ∧ l b i = a ∧ l b j = c) :
    cp G ≤ Fintype.card V + Fintype.card B := by
  let P (t : V ⊕ B) (i : W) : Prop := match t with
    | .inl v => u i = v ∧ R v v
    | .inr b => u i ∈ K b ∧ l b (u i) = x i
  let T (t : V ⊕ B) := univ.filter (P t)
  have mem (t : V ⊕ B) (i : W) : i ∈ T t ↔ P t i := by simp [T]
  have diff (b : B) {i j : W} (ne : i ≠ j)
      (hi : P (.inr b) i) (hj : P (.inr b) j) : u i ≠ u j := by
    intro e
    exact ne (inj (Prod.ext e (hi.2.symm.trans ((congrArg (l b) e).trans hj.2))))
  rw [← Fintype.card_sum]
  apply indexed_partition G T
  · intro t i hi j hj ne
    apply (adj i j ne).mpr
    have hi' := (mem t i).mp hi
    have hj' := (mem t j).mp hj
    cases t with
    | inl v =>
      rw [hi'.1,hj'.1]
      exact hi'.2
    | inr b => exact valid b _ hi'.1 _ hj'.1 (diff b ne hi' hj')
  intro i j e
  simp only [mem]
  have r := (adj i j e.ne).mp e
  by_cases eq : u i = u j
  · rw [← eq] at r
    refine ⟨.inl (u i),⟨⟨rfl,r⟩,⟨eq.symm,r⟩⟩,?_⟩
    rintro (v|b) ⟨hi,hj⟩
    · exact congrArg Sum.inl hi.1.symm
    exact (diff b e.ne hi hj eq).elim
  obtain ⟨b,⟨⟨mi,mj⟩,li,lj⟩,uniq⟩ := cover _ _ eq r (x i) (x j)
  refine ⟨.inr b,⟨⟨mi,li⟩,⟨mj,lj⟩⟩,?_⟩
  rintro (v|c) ⟨hi,hj⟩
  · exact (eq (hi.1.trans hj.1.symm)).elim
  exact congrArg Sum.inr (uniq c ⟨⟨hi.1,hj.1⟩,hi.2,hj.2⟩)

end
end ErdosFaudreeOrdmanRectangle.Lift
