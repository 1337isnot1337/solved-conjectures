import Conjectures.MooreRouteCount

namespace MooreGap.Route
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d t : ℕ} {x y a b : V}

theorem Thin.inject_left (h : Thin G) {S : Finset (V × V)} (hs : S ⊆ Trip G x y) :
    Set.InjOn (fun p : V × V => p.1) ↑S := by
  rintro ⟨a,b⟩ ha ⟨u,v⟩ hu eq
  by_contra ne
  exact (h.distinct (hs hu) (hs ha) ne).1 eq

theorem Thin.inject_right (h : Thin G) {S : Finset (V × V)} (hs : S ⊆ Trip G x y) :
    Set.InjOn (fun p : V × V => p.2) ↑S := by
  rintro ⟨a,b⟩ ha ⟨u,v⟩ hu eq
  by_contra ne
  exact (h.distinct (hs hu) (hs ha) ne).2 eq

theorem Thin.in_R (h : Thin G) (p : (a,b) ∈ Trip G x y)
    (many : t < w G x y) : y ∈ R G t a := by
  rw [mem_R]
  have size : t ≤ ((Trip G x y).erase (a,b)).card :=
    (show t ≤ (Trip G x y).card - 1 by unfold w at many; omega).trans pred_card_le_card_erase
  apply size.trans
  refine card_le_card_of_injOn (fun q => ((b,y),q.2)) ?_ ?_
  · rintro ⟨u,v⟩ hq
    obtain ⟨ne,hq⟩ := mem_erase.mp hq
    obtain ⟨_,v1,v2⟩ := h.repeated p hq ne
    exact mem_filter.mpr ⟨mem_pool.mpr ⟨v1,v2⟩,rfl⟩
  · intro q hq r hr e
    exact h.inject_right (erase_subset (a,b) (Trip G x y)) hq hr (by simpa using e)

theorem Thin.in_L (h : Thin G) (p : (a,b) ∈ Trip G x y)
    (many : t ≤ (heavy G t x y (a,b)).card) : x ∈ L G t a := by
  let S := heavy G t x y (a,b)
  have sub : S ⊆ Trip G x y := (filter_subset _ _).trans (erase_subset _ _)
  have size : t ≤ (S.image Prod.fst).card :=
    many.trans_eq (card_image_of_injOn (h.inject_left sub)).symm
  rw [mem_L,sq]
  apply (Nat.mul_le_mul_right t size).trans
  apply list_bound (fun p : (V × V) × V => p.1.2)
  intro u hu
  obtain ⟨⟨v,w'⟩,hq,rfl⟩ := mem_image.mp hu
  obtain ⟨hq,high⟩ := mem_filter.mp hq
  obtain ⟨ne,hq⟩ := mem_erase.mp hq
  have rotated := (h.rotate p hq ne).1
  have big : t ≤ ((Trip G b v).erase (a,x)).card := by
    apply le_trans _ pred_card_le_card_erase
    change t < (Trip G b v).card at high
    omega
  apply big.trans
  refine card_le_card_of_injOn (fun q => ((x,v),q.2)) ?_ ?_
  · rintro ⟨u,z⟩ hr
    obtain ⟨diff,hr⟩ := mem_erase.mp hr
    obtain ⟨_,v1,v2⟩ := h.repeated rotated hr diff
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_pool.mpr ⟨v1,v2⟩,rfl⟩,rfl⟩
  · intro q hq r hr e
    exact h.inject_right (erase_subset (a,x) (Trip G b v)) hq hr (by simpa using e)

end
end MooreGap.Route
