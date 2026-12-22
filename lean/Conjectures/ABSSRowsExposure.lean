import Conjectures.ABSSPartTest

namespace ABSS.Rows
open ABSS.Part Finset Function Equiv
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D c : ℝ}
    {S U T : Finset V} {A : Perm V → Finset V} {z : V}

def Reads (U : Finset V) (A : Perm V → Finset V) :=
  ∀ σ τ : Perm V, (∀ i ∈ U, σ i = τ i) → A σ = A τ

def allIn (A : Perm V → Finset V) (S : Finset V) :=
  univ.filter fun σ : Perm V => ∀ y ∈ S, σ y ∈ A σ

def crowded (S : Finset V) (A : Perm V → Finset V) (k : ℕ) :=
  univ.filter fun σ : Perm V => k ≤ (S.filter fun z => σ z ∈ A σ).card

theorem expose_sub (read : Reads U A) (dis : Disjoint U (insert z S)) (fresh : z ∉ S) :
    ((allIn A (insert z S)) ×ˢ (univ \ (U ∪ S))).image (shift z) ⊆
      (allIn A S).biUnion (fun σ => (A σ).image (Prod.mk σ)) := by
  intro p hp
  obtain ⟨⟨σ,y⟩,m,rfl⟩ := mem_image.mp hp
  obtain ⟨n,v⟩ := mem_product.mp m
  have e := (mem_filter.mp n).2
  have out := (mem_sdiff.mp v).2
  have same : A (exchange z y σ) = A σ := by
    apply read
    intro w hw
    have wz : w ≠ z := fun a => disjoint_left.mp dis hw (mem_insert.mpr (Or.inl a))
    have wy : w ≠ y := fun a => out (mem_union_left _ (a ▸ hw))
    exact exchange_other wz wy σ
  refine mem_biUnion.mpr ⟨exchange z y σ,mem_filter.mpr ⟨mem_univ _,?_⟩,
    mem_image.mpr ⟨σ z,by rw [same]; exact e z (mem_insert_self ..),rfl⟩⟩
  intro w hw
  have wz : w ≠ z := fun a => fresh (a ▸ hw)
  have wy : w ≠ y := fun a => out (mem_union_right _ (a ▸ hw))
  rw [same,exchange_other wz wy σ]
  exact e w (mem_insert_of_mem hw)

theorem expose_step (read : Reads U A) (dis : Disjoint U (insert z S)) (fresh : z ∉ S)
    (cap : ∀ σ, vol (A σ) ≤ D) :
    vol (allIn A (insert z S)) * vol (univ \ (U ∪ S)) ≤ vol (allIn A S) * D := by
  have bound := vol_cover (expose_sub read dis fresh)
  have fee (σ : Perm V) (_ : σ ∈ allIn A S) : vol ((A σ).image (Prod.mk σ)) ≤ D :=
    (Nat.cast_le.mpr card_image_le).trans (cap _)
  have cost := bound.trans (sum_le_sum fee)
  rw [vol,card_image_of_injective _ (shift_inj z),card_product,Nat.cast_mul,
    sum_const,nsmul_eq_mul] at cost
  exact cost
end
end ABSS.Rows
