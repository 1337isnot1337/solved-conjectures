import Conjectures.YanPengSparsePerfection.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-! Take the complete pattern on U and attach every outside
vertex to a fixed set K of r−1 vertices of U. -/

namespace YanPengSparsePerfection
namespace Sharp
open Finset

variable {r t h m n : ℕ} {U K : Finset (Fin t)}

def pattern (r : ℕ) (U K : Finset (Fin t)) : Finset (Finset (Fin t)) :=
  U.powersetCard r ∪ (univ \ U).image (fun v => insert v K)

theorem uniform (sub : K ⊆ U) (size : K.card + 1 = r) :
    IsUniform r (pattern r U K) := by
  intro e he
  rcases mem_union.mp he with hin|hout
  · exact (mem_powersetCard.mp hin).2
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hout
  rw [card_insert_of_notMem (show v ∉ K from fun h => (mem_sdiff.mp hv).2 (sub h)),size]

theorem pattern_card (sub : K ⊆ U) (r : ℕ) :
    (pattern r U K).card = U.card.choose r + (t - U.card) := by
  have disj : Disjoint (U.powersetCard r) ((univ \ U).image fun v => insert v K) := by
    apply disjoint_left.mpr
    intro e he h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact (mem_sdiff.mp hv).2 ((mem_powersetCard.mp he).1 (mem_insert_self _ _))
  unfold pattern
  have inj : Set.InjOn (fun v => insert v K) ↑(univ \ U) := by
    intro v hv w _ e
    change insert v K = insert w K at e
    have h : v ∈ insert w K := by rw [← e]; exact mem_insert_self _ _
    exact (mem_insert.mp h).resolve_right (fun a => (mem_sdiff.mp hv).2 (sub a))
  rw [card_union_of_disjoint disj,card_powersetCard,card_image_of_injOn inj,
      card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]

theorem pattern_le (sub : K ⊆ U) (r : ℕ) :
    (pattern r U K).card ≤ U.card^r+t := by
  rw [pattern_card sub]
  exact Nat.add_le_add (Nat.choose_le_pow _ _) (Nat.sub_le _ _)

end Sharp
end YanPengSparsePerfection
