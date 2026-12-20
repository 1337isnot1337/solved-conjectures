import Conjectures.YanPengSymDefs

/-! An edge of the blow-up has distinct labels. Therefore a pair-covered
core projects injectively to the original host. -/

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t q : ℕ}
  {G : Graph V} {F : Graph (Fin t)} {p p' : V → V} {W U e : Finset V} {x y : V}

theorem BL_inj (ug : IsUniform r G) (he : e ∈ BL r U G p) : Set.InjOn p ↑e := by
  obtain ⟨_,size,mem⟩ := mem_BL.mp he
  exact card_image_iff.mp ((ug _ mem).trans size.symm)

theorem BL_weak (ug : IsUniform r G) (weak : WeakFree F G) (U : Finset V) (p : V → V) :
    WeakFree F (BL r U G p) := by
  intro φ core all
  apply weak (p ∘ φ)
  · constructor
    · intro i j e
      by_contra ne
      obtain ⟨D,hd,a,b⟩ := all i j ne
      exact ne (core.1 (BL_inj ug hd a b e))
    intro D hd
    rw [← image_image]
    exact (mem_BL.mp (core.2 D hd)).2.2
  intro i j ne
  obtain ⟨D,hd,a,b⟩ := all i j ne
  exact ⟨D.image p,(mem_BL.mp hd).2.2,mem_image_of_mem _ a,mem_image_of_mem _ b⟩

theorem restrict_BL (sub : W ⊆ U) : restrict (BL r U G p) W = BL r W G p := by
  ext D
  simp only [restrict,mem_filter,mem_BL]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans sub,h.2⟩,h.1⟩⟩

theorem BL_agree (same : ∀ z ∈ U, p' z = p z) : BL r U G p' = BL r U G p := by
  ext D
  rw [mem_BL,mem_BL]
  exact and_congr_right fun sub => by rw [image_congr (fun z hz => same z (sub hz))]

theorem BL_erase (eq : ∀ z, z ≠ x → p' z = p z) :
    BL r (U.erase x) G p' = BL r (U.erase x) G p :=
  BL_agree fun z hz => eq z (mem_erase.mp hz).1

end
end YanPengSparsePerfection.Turan
