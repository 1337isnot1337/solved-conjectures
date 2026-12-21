import Conjectures.CoverProductBad

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

/-- On the boundary, failure of the ordinary bound determines both
parameters. Completeness would give a smaller edge cover. -/
theorem Bad.exact (g : Bad V E r q d 1) (hk : k+r = V.card) :
    Parameters V E r k (q+2) := by
  have hv := g.order
  have hr := g.small
  have hl : r ≤ q*r := by simpa using Nat.mul_le_mul_right r g.pos
  have h : ∃ I ⊆ V, I.card = r ∧ ¬ Contains E I := by
    by_contra! h
    apply g.high
    refine full_cover (by omega : r ≤ V.card) ?_ (Subset.refl _) (by rw [Nat.succ_mul];omega)
    intro I hi
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hi
    obtain ⟨e,he,hu⟩ := h I hs hc
    rwa [← eq_of_subset_of_card_le hu (by rw [hc,g.sys.uniform he])]
  obtain ⟨I,hi,hc,ho⟩ := h
  have ht := transversal_of_dense g.sys hi ho (by rw [hc];exact g.dense)
  rw [hc,show V.card-r=k by omega] at ht
  refine ⟨g.sys,ht,interval_upper g.sys g.dense hv (by omega) hr.le,fun i h' => ?_⟩
  by_contra! h''
  exact g.high (h'.weaken (Subset.refl _) (by omega))

theorem System.partition (g : System V E r) (hv : V.card = t*r)
    (hs : M ⊆ E) (hl : M.card ≤ t) (hc : V ⊆ unionOf M)
    (he : e ∈ M) (hf : f ∈ M) (hn : e ≠ f) : Disjoint e f := by
  have hm := card_erase_add_one he
  have hu : Covers (unionOf (M.erase e)) E (M.erase e).card :=
    ⟨_,(erase_subset _ _).trans hs,le_rfl,Subset.rfl⟩
  have h₁ := g.edge_bound hu
  have h₂ := Nat.mul_le_mul_right r hl
  rw [← hm,Nat.succ_mul] at h₂
  have h₃ := card_le_card hc
  have h₄ : unionOf M = e ∪ unionOf (M.erase e) := by
    rw [← union_insert,insert_erase he]
  rw [h₄] at h₃
  have h₅ := card_union_add_card_inter e (unionOf (M.erase e))
  rw [g.uniform (hs he)] at h₅
  have hd : e ∩ unionOf (M.erase e) = ∅ := card_eq_zero.mp (by omega)
  exact (disjoint_iff_inter_eq_empty.mpr hd).mono_right
    (under (mem_erase.mpr ⟨hn.symm,hf⟩))

end
end CoverProduct
