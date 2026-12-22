import Conjectures.UlamSupportLemma

/-! Combine relabelings whose sources and images are disjoint. Only the
permutation values on vertices lying on retained edges matter. -/

namespace Ulam.Duo
open Finset
open scoped Classical
noncomputable section

open Function Real
variable {V : Type} [DecidableEq V] {A B F G : System V} {x y : V}
  {p q : Equiv.Perm V} {T U : Finset V} {w z : ℝ} {n m s h j : ℕ}

theorem splice (sep : Disjoint T U)
    (apart : ∀ x ∈ T, ∀ y ∈ U, p x ≠ q y) :
    ∃ f : Equiv.Perm V, (∀ x ∈ T, f x = p x) ∧ ∀ y ∈ U, f y = q y := by
  let R := T ∪ U
  let g : ↥R → V := fun x => if x.val ∈ T then p x.val else q x.val
  have inj : Injective g := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ eq
    simp only [g] at eq
    apply Subtype.ext
    split_ifs at eq with a b b
    · exact p.injective eq
    · exact (apart _ a _ ((mem_union.mp hy).resolve_left b) eq).elim
    · exact (apart _ b _ ((mem_union.mp hx).resolve_left a) eq.symm).elim
    exact q.injective eq
  obtain ⟨f,hf⟩ := Equiv.Perm.exists_extending_pair Subtype.val g Subtype.val_injective inj
  refine ⟨f,fun x hx => ?_,fun y hy => ?_⟩
  · exact (hf ⟨x,mem_union_left _ hx⟩).trans (ite_eq_left hx)
  · exact (hf ⟨y,mem_union_right _ hy⟩).trans
      (ite_eq_right (show y ∉ T from fun a => disjoint_left.mp sep a hy))

omit [DecidableEq V] in
theorem mapped (e : Finset V) (agree : ∀ x ∈ e, p x = q x) :
    e.map p.toEmbedding = e.map q.toEmbedding := by
  ext y
  simp only [mem_map,Equiv.coe_toEmbedding]
  exact exists_congr fun x => and_congr_right fun hx => by rw [agree x hx]

theorem merge (into : Carries p F B) (sub : G ⊆ avoid A (supp F))
    (next : Carries q G (avoid B ((supp F).map p.toEmbedding))) :
    ∃ r, Carries r (F ∪ G) B := by
  have sep : Disjoint (supp F) (supp G) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨e,he,h⟩ := mem_biUnion.mp hx'
    exact disjoint_left.mp (mem_avoid.mp (sub he)).2 h hx
  have apart : ∀ x ∈ supp F, ∀ y ∈ supp G, p x ≠ q y := by
    intro x hx y hy eq
    obtain ⟨e,he,h⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (mem_avoid.mp (next e he)).2
      (mem_map.mpr ⟨y,h,rfl⟩) (mem_map.mpr ⟨x,hx,eq⟩)
  obtain ⟨r,a,b⟩ := splice sep apart
  refine ⟨r,?_⟩
  intro e he
  rcases mem_union.mp he with left|right
  · rw [mapped e (fun x hx => a x (cover left hx))]
    exact into e left
  rw [mapped e (fun x hx => b x (cover right hx))]
  exact (mem_avoid.mp (next e right)).1

theorem separate (tr : Triple A) (fs : F ⊆ A) (sub : G ⊆ avoid A (supp F)) :
    Disjoint F G := by
  apply disjoint_left.mpr
  intro e he hg
  obtain ⟨x,hx⟩ := card_pos.mp (by rw [tr e (fs he)]; decide)
  exact disjoint_left.mp (mem_avoid.mp (sub hg)).2 hx (cover he hx)

end
end Ulam.Duo
