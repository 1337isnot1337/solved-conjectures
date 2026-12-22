import Conjectures.UlamPairIndex

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Pairs
open Duo Real Filter
variable [DecidableEq V] {A B Q R : System V} {T U : Finset V} {g : Finset V → Finset V}
  {s h d j b : ℕ} {p : Equiv.Perm V}

/-- Attach distinct additional vertices to every pair, respecting
an existing map on pair endpoints. -/
theorem attach (F : System V) (p : Equiv.Perm V) (f u : ↥F × Fin s ↪ V)
    (left : ∀ i, f i ∉ supp F) (right : ∀ i, ∀ v ∈ supp F, p v ≠ u i)
    (ha : ∀ i, insert (f i) i.1.val ∈ A)
    (hb : ∀ i, insert (u i) (i.1.val.map p.toEmbedding) ∈ B) :
    Hit A B ((F.card:ℝ) * s) := by
  let S := univ.map f
  have sep : Disjoint (supp F) S := by
    apply disjoint_left.mpr
    intro v hv h
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    exact left i hv
  obtain ⟨q,eq⟩ := Equiv.Perm.exists_extending_pair f u f.injective u.injective
  have free : ∀ v ∈ supp F, ∀ x ∈ S, p v ≠ q x := by
    intro v hv x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    rw [eq]
    exact right i v hv
  obtain ⟨w,hp,hq⟩ := splice sep free
  let e := fun i : ↥F × Fin s => insert (f i) i.1.val
  have inj : Injective e := by
    intro i j h
    apply f.injective
    have hi : f i ∈ e j := h ▸ mem_insert_self _ _
    exact (mem_insert.mp hi).resolve_right fun a => left i (cover j.1.property a)
  refine ⟨univ.image e,?_,w,?_,?_⟩
  · intro a h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ha i
  · intro a h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    have v : w (f i) = u i := (hq _ (mem_map_of_mem _ (mem_univ i))).trans (eq i)
    unfold e
    rw [map_insert,Equiv.coe_toEmbedding,v,mapped _ (fun x hx => hp x (cover i.1.property hx))]
    exact hb i
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_prod,Fintype.card_coe,
    Fintype.card_fin,Nat.cast_mul]

end Pairs

end
end Ulam
