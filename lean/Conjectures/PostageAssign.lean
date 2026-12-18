import Conjectures.PostageCells

namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

abbrev Index (h : ℕ) (E : Type) := Fin h × Port h E

omit [Fintype E] [DecidableEq E] in
theorem avoid (o : Fin h) (he : Fits G a e) :
    ∃ c : E → Fin h, ∀ b ≠ a, G.row b (e (c b)) = none := by
  classical
  have hw (b : E) : ∃ i, b ≠ a → G.row b (e i) = none := by
    by_cases h : b = a
    · exact ⟨o,fun hab => (hab h).elim⟩
    obtain ⟨i,hi⟩ := he.2 b h
    exact ⟨i,fun _ => hi⟩
  exact Classical.axiomOfChoice hw

def used (a : E) (c : E → Fin h) :=
  ((univ.erase a) ×ˢ (univ : Finset (Fin h))).image (fun z => (c z.1,z))

theorem spare (a : E) (c : E → Fin h) :
    pads h E = Fintype.card ↥(univ \ used a c) := by
  have hh : 0 < h := Nat.zero_lt_of_lt (c a).isLt
  have hu : (used a c).card + h = Fintype.card (Port h E) := by
    rw [used,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      card_product,card_erase_of_mem (mem_univ a),card_univ,card_univ,Fintype.card_fin,
      Fintype.card_prod,Fintype.card_fin]
    have hl := Fintype.card_pos_iff.mpr (Nonempty.intro a)
    have hh := congrArg (· * h) (show Fintype.card E-1+1 = Fintype.card E by omega)
    rw [add_mul,one_mul] at hh
    exact hh
  rw [Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,
    Fintype.card_prod,Fintype.card_fin,pads]
  have ht := congrArg (· * Fintype.card (Port h E)) (show h-1+1=h by omega)
  rw [add_mul,one_mul] at ht
  unfold Port at *
  omega

theorem assign (o : Fin h) (he : Fits G a e) :
    ∃ f : Local h E → Index h E, ∀ i z, ∃ r, f r = (i,z) ∧ mode G (e i) r = none := by
  obtain ⟨c,hc⟩ := avoid o he
  let g : Extra h E ≃ ↥(univ \ used a c) :=
    Fintype.equivOfCardEq ((Fintype.card_fin _).trans (spare a c))
  refine ⟨Sum.elim (fun z => (c z.1,z)) (fun l => (g l).val),?_⟩
  intro i z
  by_cases hu : (i,z) ∈ used a c
  · obtain ⟨⟨b,j⟩,hb,he⟩ := mem_image.mp hu
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨.inl (b,j),rfl,by simp [mode,hc b (mem_erase.mp (mem_product.mp hb).1).1]⟩
  let w : ↥(univ \ used a c) := ⟨(i,z),mem_sdiff.mpr ⟨mem_univ _,hu⟩⟩
  exact ⟨.inr (g.symm w),congrArg Subtype.val (g.apply_symm_apply w),rfl⟩

end
end Postage.Lift
