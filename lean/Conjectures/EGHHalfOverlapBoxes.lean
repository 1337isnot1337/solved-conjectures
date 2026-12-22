import Conjectures.EGHHalfOverlapRows

/-! Rectangles and arbitrary trimmings that retain more than one row's worth of vertices. -/

namespace EGHHalfOverlap
open Finset
open scoped Classical
noncomputable section

variable {I K V : Type} [LinearOrder K] (e : V ≃ K × I)

def box (x y : K) (S : Finset I) : Finset V :=
  (({x,y} : Finset K) ×ˢ S).map e.symm.toEmbedding

lemma mem_box {x y : K} {S : Finset I} {p : V} :
    p ∈ box e x y S ↔ ((e p).1 = x ∨ (e p).1 = y) ∧ (e p).2 ∈ S := by
  simp [box]

lemma box_size {x y : K} (h : x < y) (S : Finset I) :
    (box e x y S).card = 2*S.card := by
  simp [box,card_product,h.ne]

lemma same_rows {x y u v : K} (h : x < y) (h' : u < v)
    (he : ({x,y} : Finset K) = {u,v}) : x = u ∧ y = v := by
  have h₁ : x ∈ ({u,v} : Finset K) := he ▸ mem_insert_self _ _
  have h₂ : y ∈ ({u,v} : Finset K) := he ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert,mem_singleton] at h₁ h₂
  grind

lemma row_overlap {x y u v : K} (h : x < y) (h' : u < v) (hne : ¬(x = u ∧ y = v)) :
    (({x,y} : Finset K) ∩ {u,v}).card ≤ 1 := by
  have he : ({x,y} : Finset K) ≠ {u,v} := fun he => hne (same_rows h h' he)
  have hcard : ({x,y} : Finset K).card = 2 := by simp [h.ne]
  have hcard' : ({u,v} : Finset K).card = 2 := by simp [h'.ne]
  have hsub : ({x,y} : Finset K) ∩ {u,v} ⊂ {x,y} := by
    refine ⟨inter_subset_left,fun hs => he ?_⟩
    exact eq_of_subset_of_card_le (hs.trans inter_subset_right) (by omega)
  have := card_lt_card hsub
  omega

lemma overlap {x y u v : K} (h : x < y) (h' : u < v) (hne : ¬(x = u ∧ y = v))
    {P Q : Finset V} {S T : Finset I} (hp : P ⊆ box e x y S) (hq : Q ⊆ box e u v T) :
    (P ∩ Q).card ≤ S.card := by
  let R := ({x,y} : Finset K) ∩ {u,v}
  have hs : (P ∩ Q).card ≤ (R ×ˢ S).card := by
    refine card_le_card_of_injOn e ?_ (e.injective.injOn)
    intro p hmem
    obtain ⟨hp',hq'⟩ := mem_inter.mp hmem
    obtain ⟨h₁,h₂⟩ := (mem_box e).mp (hp hp')
    have h₃ := ((mem_box e).mp (hq hq')).1
    exact mem_product.mpr ⟨by simp [R,h₁,h₃],h₂⟩
  rw [card_product] at hs
  exact hs.trans ((Nat.mul_le_mul_right _ (row_overlap h h' hne)).trans_eq (one_mul _))

lemma proper_columns {x y : K} (h : x < y) {P : Finset V} {S : Finset I}
    (hp : P ⊆ box e x y S) (hs : 3 ≤ P.card) :
    ∃ p ∈ P, ∃ q ∈ P, (e p).2 ≠ (e q).2 := by
  by_contra! he
  obtain ⟨p,hp'⟩ := card_pos.mp (by omega : 0 < P.card)
  have hc : P ⊆ box e x y {(e p).2} := by
    intro q hq
    exact (mem_box e).mpr ⟨((mem_box e).mp (hp hq)).1,mem_singleton.mpr (he q hq p hp')⟩
  have hx := card_le_card hc
  rw [box_size e h,card_singleton] at hx
  omega

lemma trim_exists {n r : ℕ} (hr : r ≤ 2*n) (F : K → K → Finset I) :
    ∃ B : K → K → Finset V, ∀ x y, x < y → (F x y).card = n →
      B x y ⊆ box e x y (F x y) ∧ (B x y).card = r := by
  have h : ∀ x y, x < y → (F x y).card = n → ∃ P ⊆ box e x y (F x y), P.card = r := by
    intro x y hxy hz
    exact exists_subset_card_eq (by rwa [box_size e hxy,hz])
  choose! B hb hb' using h
  exact ⟨B,fun x y hxy hz => ⟨hb x y hxy hz,hb' x y hxy hz⟩⟩

end
end EGHHalfOverlap
