import Conjectures.YanPengSymProjection

/-! Maximization over any nonempty family of admissible maps, breaking
ties in edge count by the number of pairs with equal labels. -/

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

theorem BL_max {V : Type} [Fintype V] [DecidableEq V]
    (r : ℕ) (U : Finset V) (G : Graph V) (P : (V → V) → Prop)
    (ex : ∃ p, Admissible U p ∧ P p) :
    ∃ p, Admissible U p ∧ P p ∧
      ∀ p', Admissible U p' → Improves r U G p p' → ¬ P p' := by
  let S := univ.filter fun p => Admissible U p ∧ P p
  obtain ⟨p₀,h₀⟩ := ex
  have hs : S.Nonempty := ⟨p₀,mem_filter.mpr ⟨mem_univ _,h₀⟩⟩
  let n := fun p => (BL r U G p).card
  obtain ⟨u,hu,best⟩ := S.exists_max_image n hs
  let T := S.filter fun p => n p = n u
  have ht : T.Nonempty := ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨p,hp,opt⟩ := T.exists_max_image (concentration U) ht
  obtain ⟨mem,eq⟩ := mem_filter.mp hp
  refine ⟨p,(mem_filter.mp mem).2.1,(mem_filter.mp mem).2.2,?_⟩
  intro p' adm imp ok
  have h : p' ∈ S := mem_filter.mpr ⟨mem_univ _,adm,ok⟩
  have e : n p = n p' := le_antisymm imp.1 ((best p' h).trans_eq eq.symm)
  exact (not_lt.mpr (opt p' (mem_filter.mpr ⟨h,e.symm.trans eq⟩))) (imp.2 e)

end
end YanPengSparsePerfection.Turan
