import Conjectures.GeodesicIntersectionEntropy.Axis
import Conjectures.GeodesicIntersectionEntropy.OrbitCount

/-!
# Surfaces with cusps or boundary

After truncating the cusps, the Nielsen core is compact. No closed geodesic stays in a cusp, so
every closed geodesic meets the truncated core. This is the first assertion of Section 3 of
`WINDING.md`.
-/

open Set
open scoped MatrixGroups Pointwise UpperHalfPlane

namespace GeodesicIntersectionEntropy

/-- The closed geodesics of `Γ \ ℍ` lie in the union of a compact part and disjoint open cusp
neighbourhoods. In the upper half-plane the latter lift to disjoint open horoballs, permuted by
`Γ`, and no hyperbolic element takes one of them to itself. For a finitely generated discrete
group this is the decomposition of the Nielsen core into its truncation and its cusps. -/
def HasTruncatedCore (Γ : Subgroup SL(2, ℝ)) : Prop :=
  ∃ (C : Set ℍ) (H : Set (Set ℍ)), IsCompact C ∧ (∀ U ∈ H, IsOpen U) ∧
    H.PairwiseDisjoint id ∧ (∀ U ∈ H, ∀ g : Γ, g • U ∈ H) ∧
    (∀ U ∈ H, ∀ g : Γ, IsHyp g → g • U ≠ U) ∧
    ∀ g : Γ, IsHyp g → axis g ⊆ (⋃ k : Γ, k • C) ∪ ⋃₀ H

theorem HasTruncatedCore.meetsCompactPart {Γ : Subgroup SL(2, ℝ)} (h : HasTruncatedCore Γ) :
    MeetsCompactPart Γ := by
  obtain ⟨C, H, hC, hopen, hdis, hinv, hhyp, hcov⟩ := h
  refine ⟨C, hC, fun g hg ε hε => ?_⟩
  have hconn := axis_isConnected hg
  -- some point of the axis is outside all cusp neighbourhoods
  have hout : ∃ z ∈ axis (g : SL(2, ℝ)), z ∉ ⋃₀ H := by
    by_contra hcon
    push Not at hcon
    obtain ⟨z, hz⟩ := hconn.nonempty
    obtain ⟨U, hU, hzU⟩ := hcon z hz
    have hsub : axis (g : SL(2, ℝ)) ⊆ U := by
      refine hconn.isPreconnected.subset_left_of_subset_union (hopen U hU)
        (isOpen_sUnion (s := H \ {U}) fun V hV => hopen V hV.1) ?_ ?_ ⟨z, hz, hzU⟩
      · refine disjoint_sUnion_right.2 fun V hV => hdis hU hV.1 (Ne.symm hV.2)
      · intro w hw
        obtain ⟨V, hV, hwV⟩ := hcon w hw
        by_cases e : V = U
        · exact Or.inl (e ▸ hwV)
        · exact Or.inr ⟨V, ⟨hV, e⟩, hwV⟩
    refine hhyp U hU g hg ?_
    by_contra hne
    exact (hdis (hinv U hU g) hU hne).le_bot
      ⟨smul_mem_smul_set (hsub hz), hsub (smul_mem_axis hz)⟩
  obtain ⟨z, hz, hzH⟩ := hout
  obtain ⟨k, hk⟩ := mem_iUnion.1 ((hcov g hg hz).resolve_right hzH)
  refine ⟨k⁻¹ • z, mem_smul_set_iff_inv_smul_mem.1 hk, k⁻¹, ?_⟩
  have h1 := dist_conj (g : SL(2, ℝ)) (k⁻¹ : Γ) z
  have h2 : dist z ((g : SL(2, ℝ)) • z) = trLength g := hz
  exact (h1.trans h2).le.trans (by linarith)

end GeodesicIntersectionEntropy
