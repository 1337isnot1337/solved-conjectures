import Conjectures.AckelsbergRichterStability.Circle

/-!
# Interval hulls of phase sets

`exists_hull` gives the closed interval hull of a nonempty subset of an arc.  `exists_middle`
provides an arc of common phases for two intersecting arcs.
-/

namespace AckelsbergRichterStability

open Filter Topology

local notation "𝕋" => UnitAddCircle

/-- The set `Φ` lies in the arc of center `d` and length `U` and has points near both ends. -/
structure IsHull (Φ : Set 𝕋) (d : 𝕋) (U : ℝ) : Prop where
  nonneg : 0 ≤ U
  sub : ∀ φ ∈ Φ, ‖φ - d‖ ≤ U / 2
  left : ∀ ρ > 0, ∃ φ ∈ Φ, ∃ t : ℝ, 0 ≤ t ∧ t ≤ ρ ∧ φ = d + ((-(U / 2) + t : ℝ) : 𝕋)
  right : ∀ ρ > 0, ∃ φ ∈ Φ, ∃ t : ℝ, 0 ≤ t ∧ t ≤ ρ ∧ φ = d + ((U / 2 - t : ℝ) : 𝕋)

theorem exists_hull {Φ : Set 𝕋} (hne : Φ.Nonempty) {d : 𝕋} {ρ : ℝ}
    (h : ∀ φ ∈ Φ, ‖φ - d‖ ≤ ρ) : ∃ d' U, U ≤ 2 * ρ ∧ IsHull Φ d' U := by
  set L : Set ℝ := {τ | |τ| ≤ ρ ∧ d + (τ : 𝕋) ∈ Φ}
  have hlift : ∀ φ ∈ Φ, ∃ τ ∈ L, φ = d + (τ : 𝕋) := by
    intro φ hφ
    obtain ⟨τ, h1, h2, -⟩ := exists_lift (φ - d)
    have h3 : d + (τ : 𝕋) = φ := by rw [h1, add_sub_cancel]
    exact ⟨τ, ⟨h2.trans_le (h φ hφ), by rwa [h3]⟩, h3.symm⟩
  have hLne : L.Nonempty := by
    obtain ⟨φ, hφ⟩ := hne
    obtain ⟨τ, h1, -⟩ := hlift φ hφ
    exact ⟨τ, h1⟩
  have hbb : BddBelow L := ⟨-ρ, fun τ hτ => (abs_le.1 hτ.1).1⟩
  have hba : BddAbove L := ⟨ρ, fun τ hτ => (abs_le.1 hτ.1).2⟩
  have h1 : -ρ ≤ sInf L := le_csInf hLne fun τ hτ => (abs_le.1 hτ.1).1
  have h2 : sSup L ≤ ρ := csSup_le hLne fun τ hτ => (abs_le.1 hτ.1).2
  have h3 : sInf L ≤ sSup L := by
    obtain ⟨τ, hτ⟩ := hLne
    exact (csInf_le hbb hτ).trans (le_csSup hba hτ)
  have hco : ∀ s t : ℝ, d + (((sInf L + sSup L) / 2 : ℝ) : 𝕋) + (s : 𝕋) = d + (t : 𝕋) ↔
      ((((sInf L + sSup L) / 2 + s : ℝ)) : 𝕋) = (t : 𝕋) := fun s t => by
    rw [add_assoc, ← AddCircle.coe_add, add_right_inj]
  refine ⟨d + (((sInf L + sSup L) / 2 : ℝ) : 𝕋), sSup L - sInf L, by linarith, by linarith, ?_,
    fun ε hε => ?_, fun ε hε => ?_⟩
  · intro φ hφ
    obtain ⟨τ, hτ, rfl⟩ := hlift φ hφ
    have h4 : d + (τ : 𝕋) - (d + (((sInf L + sSup L) / 2 : ℝ) : 𝕋))
        = ((τ - (sInf L + sSup L) / 2 : ℝ) : 𝕋) := by rw [AddCircle.coe_sub]; abel
    rw [h4]
    have h5 := csInf_le hbb hτ
    have h6 := le_csSup hba hτ
    exact (norm_coe_le _).trans (abs_le.2 ⟨by linarith, by linarith⟩)
  · obtain ⟨τ, hτ, hτ'⟩ := exists_lt_of_csInf_lt hLne (show sInf L < sInf L + ε by linarith)
    refine ⟨_, hτ.2, τ - sInf L, sub_nonneg.2 (csInf_le hbb hτ), by linarith, ?_⟩
    refine ((hco _ _).2 ?_).symm
    congr 1; ring
  · obtain ⟨τ, hτ, hτ'⟩ := exists_lt_of_lt_csSup hLne (show sSup L - ε < sSup L by linarith)
    refine ⟨_, hτ.2, sSup L - τ, sub_nonneg.2 (le_csSup hba hτ), by linarith, ?_⟩
    refine ((hco _ _).2 ?_).symm
    congr 1; ring

/-- Two arcs whose centers are not too far from each other have a common arc. -/
theorem exists_middle {d e ψ : 𝕋} {U V l : ℝ} (hU : l ≤ U) (hV : l ≤ V)
    (h : ‖ψ - (d + e)‖ ≤ (U + V) / 2 - l) :
    ∃ c : 𝕋, ∀ φ, ‖φ - c‖ < l / 2 → ‖φ - d‖ ≤ U / 2 ∧ ‖ψ - φ - e‖ ≤ V / 2 := by
  obtain ⟨t, ht1, ht2, -⟩ := exists_lift (ψ - (d + e))
  rw [← ht2] at h
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℝ, |s| ≤ (U - l) / 2 ∧ |t - s| ≤ (V - l) / 2 := by
    refine ⟨max (-((U - l) / 2)) (t - (V - l) / 2), abs_le.2 ⟨le_max_left _ _,
      max_le (by linarith) (by linarith)⟩, abs_le.2 ⟨?_, ?_⟩⟩
    · rw [neg_le, neg_sub, sub_le_iff_le_add]
      exact max_le (by linarith) (by linarith)
    · linarith [le_max_right (-((U - l) / 2)) (t - (V - l) / 2)]
  refine ⟨d + (s : 𝕋), fun φ hφ => ⟨?_, ?_⟩⟩
  · rw [show φ - d = (φ - (d + (s : 𝕋))) + (s : 𝕋) by abel]
    exact (norm_add_le _ _).trans (by linarith [norm_coe_le s])
  · have h3 : ψ - φ - e = ((t - s : ℝ) : 𝕋) - (φ - (d + (s : 𝕋))) := by
      rw [AddCircle.coe_sub, ht1]; abel
    rw [h3]
    exact (norm_sub_le _ _).trans (by linarith [norm_coe_le (t - s)])

end AckelsbergRichterStability
