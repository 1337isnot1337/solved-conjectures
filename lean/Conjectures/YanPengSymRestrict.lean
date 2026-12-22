import Conjectures.YanPengSymLabels
import Conjectures.YanPengSecondSupport

/-! Pulling a weighting back along the enumeration of its support
preserves the polynomial exactly, even with isolated vertices. -/

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t q : ℕ}
  {G : Graph V} {F : Graph (Fin t)} {p p' : V → V} {W U e : Finset V} {x y : V}


theorem labeled_support [Fintype V] {z : V → ℝ} (ug : IsUniform r G)
    (hz : z ∈ simplex V) (a : Fin q ↪ V)
    (eq : univ.map a = univ.filter fun i => 0 < z i) :
    lagPoly r G z = lagPoly r (labeled r a G) (fun i => z (a i)) := by
  let L := (labeled r a G).map (mapEmbedding a).toEmbedding
  have sub : L ⊆ G := by
    intro D hD
    obtain ⟨e,he,rfl⟩ := mem_map.mp hD
    exact (mem_filter.mp he).2
  have sum : ∑ D ∈ L, ∏ i ∈ D, z i = ∑ D ∈ G, ∏ i ∈ D, z i := by
    apply sum_subset sub
    intro D hD miss
    have outside : ¬ D ⊆ univ.map a := by
      intro hs
      have hd : D ∈ (univ.map a).powersetCard r := mem_powersetCard.mpr ⟨hs,ug _ hD⟩
      rw [powersetCard_map] at hd
      obtain ⟨e,he,rfl⟩ := mem_map.mp hd
      exact miss (mem_map.mpr ⟨e,mem_filter.mpr ⟨he,hD⟩,rfl⟩)
    rw [eq] at outside
    obtain ⟨i,hi,off⟩ := not_subset.mp outside
    exact prod_eq_zero hi (le_antisymm (le_of_not_gt
      (fun h => off (mem_filter.mpr ⟨mem_univ _,h⟩))) (hz.1 i))
  rw [lagPoly,lagPoly,← sum]
  unfold L
  rw [sum_map]
  congr 1
  refine sum_congr rfl fun D _ => ?_
  change (∏ i ∈ D.map a, z i) = _
  rw [prod_map]

end
end YanPengSparsePerfection.Turan
