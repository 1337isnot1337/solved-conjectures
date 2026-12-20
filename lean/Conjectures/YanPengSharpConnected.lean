import Conjectures.YanPengSharpPattern

/-! Every vertex belongs to an edge containing the same K.
Consequently every nontrivial vertex cut is crossed by an edge. -/

namespace YanPengSparsePerfection
namespace Sharp
open Finset

variable {r t h m n : ℕ} {U K : Finset (Fin t)}

def Connected (F : Finset (Finset (Fin t))) : Prop :=
  ∀ S : Finset (Fin t), S.Nonempty → (univ \ S).Nonempty →
    ∃ e ∈ F, (e ∩ S).Nonempty ∧ (e \ S).Nonempty

theorem hub (sub : K ⊆ U) (size : K.card + 1 = r) (room : r ≤ U.card)
    (v : Fin t) : ∃ e ∈ pattern r U K, v ∈ e ∧ K ⊆ e := by
  have step (w : Fin t) (hw : w ∉ K) : insert w K ∈ pattern r U K := by
    by_cases a : w ∈ U
    · exact mem_union_left _ (mem_powersetCard.mpr
        ⟨insert_subset a sub,(card_insert_of_notMem hw).trans size⟩)
    exact mem_union_right _ (mem_image.mpr ⟨w,mem_sdiff.mpr ⟨mem_univ _,a⟩,rfl⟩)
  by_cases h : v ∈ K
  · have ht : K.card < U.card := by omega
    obtain ⟨w,_,hk⟩ := exists_mem_notMem_of_card_lt_card ht
    exact ⟨insert w K,step w hk,mem_insert_of_mem h,subset_insert _ _⟩
  exact ⟨insert v K,step v h,mem_insert_self _ _,subset_insert _ _⟩

theorem connected (hr : 2 ≤ r) (sub : K ⊆ U) (size : K.card + 1 = r) (room : r ≤ U.card) :
    Connected (pattern r U K) := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < K.card by omega)
  rintro S ⟨x,hx⟩ ⟨y,hy⟩
  by_cases h : v ∈ S
  · obtain ⟨e,he,ey,ek⟩ := hub sub size room y
    exact ⟨e,he,⟨v,mem_inter.mpr ⟨ek hv,h⟩⟩,⟨y,mem_sdiff.mpr ⟨ey,(mem_sdiff.mp hy).2⟩⟩⟩
  obtain ⟨e,he,ex,ek⟩ := hub sub size room x
  exact ⟨e,he,⟨x,mem_inter.mpr ⟨ex,hx⟩⟩,⟨v,mem_sdiff.mpr ⟨ek hv,h⟩⟩⟩

end Sharp
end YanPengSparsePerfection
