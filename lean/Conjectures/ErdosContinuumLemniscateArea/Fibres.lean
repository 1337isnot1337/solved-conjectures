import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Change of variables with multiplicities

For a differentiable map with invertible derivative on a measurable plane set, the integral of
`|det| k` is the integral over the target of the sums of `k` over the fibres.
-/

open MeasureTheory Set Function
open scoped ENNReal NNReal

namespace ErdosContinuumLemniscateArea

/-- A measurable set on which the derivative is invertible is a countable union of measurable pieces
on which the map is injective. -/
lemma exists_injective_pieces {P : Set ℂ} (hP : MeasurableSet P) {F : ℂ → ℂ} {F' : ℂ → ℂ →L[ℝ] ℂ}
    (hF : ∀ z ∈ P, HasFDerivWithinAt F (F' z) P z) (hdet : ∀ z ∈ P, (F' z).det ≠ 0) :
    ∃ s : ℕ → Set ℂ, (∀ n, MeasurableSet (s n)) ∧ Pairwise (Disjoint on s) ∧ ⋃ n, s n = P ∧
      ∀ n, InjOn F (s n) := by
  classical
  let r : (ℂ →L[ℝ] ℂ) → ℝ≥0 := fun A => if h : A.det ≠ 0 then
    ‖((A.toContinuousLinearEquivOfDetNeZero h).symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ / 2 else 1
  have hN : ∀ A : ℂ ≃L[ℝ] ℂ, ‖(A.symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ ≠ 0 := fun A =>
    inv_ne_zero (A.nnnorm_symm_pos.ne')
  have hr : ∀ A, r A ≠ 0 := by
    intro A
    by_cases h : A.det ≠ 0
    · simp only [r, dite_eq_left h]; exact div_ne_zero (hN _) two_ne_zero
    · simp only [r, dite_eq_right h]; exact one_ne_zero
  obtain ⟨t, A, h1, h2, h3, h4, h5⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt F P F' hF r hr
  refine ⟨fun n => P ∩ t n, fun n => hP.inter (h2 n), fun i j hij =>
    (h1 hij).mono inter_subset_right inter_subset_right, ?_, fun n => ?_⟩
  · rw [← inter_iUnion, inter_eq_left.2 h3]
  · rcases P.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨y, hy, hAy⟩ := h5 hne n
    have hd : (A n).det ≠ 0 := hAy ▸ hdet y hy
    have h6 := h4 n
    set e := (A n).toContinuousLinearEquivOfDetNeZero hd with he
    have h7 : ApproximatesLinearOn F (e : ℂ →L[ℝ] ℂ) (P ∩ t n) (r (A n)) := by
      rw [he, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]; exact h6
    refine h7.injOn (Or.inr ?_)
    simp only [r, dite_eq_left hd]
    exact NNReal.half_lt_self (hN e)

/-- **The area formula** with multiplicities. -/
theorem lintegral_fibres {P : Set ℂ} (hP : MeasurableSet P) {F : ℂ → ℂ} {F' : ℂ → ℂ →L[ℝ] ℂ}
    (hF : ∀ z ∈ P, HasFDerivWithinAt F (F' z) P z) (hdet : ∀ z ∈ P, (F' z).det ≠ 0)
    {k : ℂ → ℝ≥0∞} (hk : Measurable k) :
    ∫⁻ z in P, ENNReal.ofReal |(F' z).det| * k z =
      ∫⁻ ξ, ∑' z : {z // z ∈ P ∧ F z = ξ}, k z := by
  classical
  obtain ⟨s, hs, hd, hU, hinj⟩ := exists_injective_pieces hP hF hdet
  have hsP : ∀ n, s n ⊆ P := fun n => hU ▸ subset_iUnion s n
  have hFs : ∀ n, ∀ z ∈ s n, HasFDerivWithinAt F (F' z) (s n) z := fun n z hz =>
    (hF z (hsP n hz)).mono (hsP n)
  have hemb := fun n => measurableEmbedding_of_fderivWithin (hs n) (hFs n) (hinj n)
  let g : ℕ → ℂ → ℝ≥0∞ := fun n => extend ((s n).domRestrict F) ((s n).domRestrict k) 0
  have hgm : ∀ n, Measurable (g n) := fun n =>
    (hemb n).measurable_extend (hk.comp measurable_subtype_coe) measurable_const
  have hg1 : ∀ n, ∀ z ∈ s n, g n (F z) = k z := fun n z hz =>
    (hemb n).injective.extend_apply (g := (s n).domRestrict k) (e' := 0) ⟨z, hz⟩
  have hg0 : ∀ n ξ, ξ ∉ F '' s n → g n ξ = 0 := by
    intro n ξ hξ
    simp only [g]
    rw [extend_apply' _ _ _ (by rintro ⟨⟨z, hz⟩, rfl⟩; exact hξ ⟨z, hz, rfl⟩)]
    rfl
  have h1 : ∀ n, ∫⁻ z in s n, ENNReal.ofReal |(F' z).det| * k z = ∫⁻ ξ, g n ξ := by
    intro n
    rw [← setLIntegral_eq_of_support_subset (s := F '' s n) (f := g n),
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hs n) (hFs n) (hinj n)]
    · refine setLIntegral_congr_fun (hs n) fun z hz => ?_
      rw [hg1 n z hz]
    · intro ξ hξ
      by_contra h
      exact hξ (hg0 n ξ h)
  rw [← hU, lintegral_iUnion hs hd]
  simp_rw [h1]
  rw [← lintegral_tsum fun n => (hgm n).aemeasurable]
  refine lintegral_congr fun ξ => ?_
  have h2 : ∀ n, g n ξ = ∑' z : ℂ, if z ∈ s n ∧ F z = ξ then k z else 0 := by
    intro n
    by_cases h : ξ ∈ F '' s n
    · obtain ⟨z, hz, rfl⟩ := h
      rw [hg1 n z hz, tsum_eq_single z, ite_eq_left ⟨hz, rfl⟩]
      intro y hy
      rw [ite_eq_right]
      rintro ⟨h3, h4⟩
      exact hy (hinj n h3 hz h4)
    · rw [hg0 n ξ h, eq_comm, ENNReal.tsum_eq_zero]
      intro z
      rw [ite_eq_right]
      rintro ⟨h3, h4⟩
      exact h ⟨z, h3, h4⟩
  simp_rw [h2]
  have h5 := tsum_subtype {z | z ∈ ⋃ n, s n ∧ F z = ξ} k
  rw [ENNReal.tsum_comm]
  refine Eq.trans ?_ h5.symm
  refine tsum_congr fun z => ?_
  by_cases h : z ∈ {z | z ∈ ⋃ n, s n ∧ F z = ξ}
  · rw [indicator_of_mem h]
    obtain ⟨h3, h4⟩ := h
    obtain ⟨n, hn⟩ := mem_iUnion.1 h3
    rw [tsum_eq_single n, ite_eq_left ⟨hn, h4⟩]
    intro m hm
    rw [ite_eq_right]
    rintro ⟨h5, -⟩
    exact disjoint_left.1 (hd hm) h5 hn
  · rw [indicator_of_notMem h, ENNReal.tsum_eq_zero]
    intro n
    rw [ite_eq_right]
    rintro ⟨h3, h4⟩
    exact h ⟨mem_iUnion.2 ⟨n, h3⟩, h4⟩

end ErdosContinuumLemniscateArea
