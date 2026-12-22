import Conjectures.UlamEmbedUniform

namespace Ulam.Embed
open Finset Function PCF Real
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {D : Finset V} {r k : ℕ}

omit [DecidableEq V] in
theorem bins_size (hr : 0 < r) (h : r ≤ k) : k ≤ 2*(k/r)*r := by
  have a := Nat.mod_lt k hr
  have b := Nat.mod_add_div k r
  have c : 1 ≤ k/r := (Nat.le_div_iff_mul_le hr).mpr (by simpa using h)
  have e : r ≤ r*(k/r) := Nat.le_mul_of_pos_right _ c
  rw [mul_assoc,mul_comm (k/r)]
  omega

theorem bins (room : r*k ≤ D.card) :
    ∃ B : Fin r → Finset V, (∀ i, B i ⊆ D) ∧ (∀ i, (B i).card = k) ∧
      (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint B := by
  obtain ⟨e⟩ : Nonempty (Fin r × Fin k ↪ ↥D) :=
    Embedding.nonempty_of_card_le (by simpa using room)
  let B (i : Fin r) := univ.image fun j => (e (i,j)).val
  refine ⟨B,?_,?_,?_⟩
  · intro i x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact (e (i,j)).property
  · intro i
    have inj : Injective (fun j => (e (i,j)).val) :=
      fun _ _ eq => (Prod.mk.inj (e.injective (Subtype.ext eq))).2
    unfold B
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  · intro i _ j _ ne
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨u,_,eq⟩ := mem_image.mp hx
    obtain ⟨v,_,eq'⟩ := mem_image.mp hy
    exact ne (Prod.mk.inj (e.injective (Subtype.ext (eq.trans eq'.symm)))).1

omit [DecidableEq V] in
theorem bins_hits {B : Fin r → Finset V} (sub : ∀ i, B i ⊆ D)
    (dis : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint B)
    (P : V → Prop) [DecidablePred P] (h : ∀ i ∈ univ, ∃ x ∈ B i, P x) :
    r ≤ (D.filter P).card := by
  choose f hf good using fun i => h i (mem_univ _)
  have inj : Injective f := by
    intro i j eq
    by_contra a
    exact disjoint_left.mp (dis (mem_univ i) (mem_univ j) a) (hf i) (eq.symm ▸ hf j)
  rw [← Fintype.card_fin r,← card_univ]
  exact card_le_card_of_injOn f
    (fun i _ => mem_filter.mpr ⟨sub i (hf i),good i⟩) inj.injOn

end
end Ulam.Embed
