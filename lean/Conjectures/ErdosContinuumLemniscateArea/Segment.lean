import Conjectures.ErdosContinuumLemniscateArea.LowerBound

/-!
# The capacity of a segment

The segment `[-2 t, 2 t]` has capacity `t`. The lower bound uses the maximum principle for
`ζ ^ m p(ζ + 1 / ζ)`, where `p` is a monic polynomial of degree `m` that is small on `[-2, 2]`.
-/

open Set Metric Filter Topology
open DiscriminantsAndCapacity (capacity diameter discriminant pairProduct pairProduct_add star
  capacity_star_le capacity_smul)

namespace ErdosContinuumLemniscateArea

noncomputable section

/-- The real segment `[-2 t, 2 t]` in the complex plane. -/
def realSegment (t : ℝ) : Set ℂ := Complex.ofReal '' Icc (-(2 * t)) (2 * t)

lemma isCompact_segment (t : ℝ) : IsCompact (realSegment t) :=
  isCompact_Icc.image Complex.continuous_ofReal

lemma isConnected_segment {t : ℝ} (ht : 0 ≤ t) : IsConnected (realSegment t) :=
  (isConnected_Icc (by linarith)).image _ Complex.continuous_ofReal.continuousOn

lemma discriminant_translate (a : ℂ) (E : Set ℂ) (n : ℕ) :
    discriminant ((fun z => a + z) '' E) n = discriminant E n := by
  unfold discriminant
  congr 1
  ext r
  constructor
  · rintro ⟨w, hw, rfl⟩
    choose v hv hvw using hw
    refine ⟨v, hv, ?_⟩
    rw [← pairProduct_add a v]
    exact congrArg _ (funext fun i => (hvw i).symm)
  · rintro ⟨w, hw, rfl⟩
    exact ⟨fun i => a + w i, fun i => mem_image_of_mem _ (hw i), (pairProduct_add a w).symm⟩

lemma capacity_translate (a : ℂ) (E : Set ℂ) :
    capacity ((fun z => a + z) '' E) = capacity E := by
  simp only [capacity, diameter, discriminant_translate]

lemma realSegment_one : realSegment 1 = (fun z : ℂ => -2 + z) '' star 1 := by
  ext z
  constructor
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    refine ⟨((s + 2 : ℝ) : ℂ), ⟨s + 2, by linarith, by linarith, pow_one _⟩, ?_⟩
    push_cast; ring
  · rintro ⟨u, ⟨s, h1, h2, hs⟩, rfl⟩
    refine ⟨s - 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [pow_one] at hs
    rw [hs]; push_cast; ring

lemma one_le_capacity_segment : 1 ≤ capacity (realSegment 1) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨m, x, hx⟩ := exists_encloses (isCompact_segment 1) (isConnected_segment zero_le_one) hcon
  set q : ℂ → ℂ := fun ζ => ∏ i, (ζ ^ 2 - x i * ζ + 1) with hq
  have hqd : Differentiable ℂ q := by rw [hq]; fun_prop
  have hsmall : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖q ζ‖ < 1 := by
    intro ζ hζ
    have h1 : ‖ζ‖ = 1 := by simpa using hζ
    have h0 : ζ ≠ 0 := norm_pos_iff.1 (by rw [h1]; exact one_pos)
    have h2 : ζ + ζ⁻¹ = ((2 * ζ.re : ℝ) : ℂ) := by
      rw [Complex.inv_eq_conj h1, Complex.add_conj]
    have hre := abs_le.1 ((Complex.abs_re_le_norm ζ).trans_eq h1)
    have h3 := hx.small (ζ + ζ⁻¹) (by
      rw [h2]; exact ⟨_, ⟨by linarith [hre.1], by linarith [hre.2]⟩, rfl⟩)
    have h4 : q ζ = ζ ^ m * prodFun 1 x (ζ + ζ⁻¹) := by
      rw [prodFun, one_mul, ← Fin.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      field_simp; ring
    rw [h4, norm_mul, norm_pow, h1, one_pow, one_mul]
    exact h3
  obtain ⟨u, hu, hmax⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hqd.continuous.norm.continuousOn
  have h5 := Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1) isBounded_ball
    hqd.diffContOnCl (C := ‖q u‖) (fun z hz => hmax (by rwa [frontier_ball _ one_ne_zero] at hz))
    (subset_closure (mem_ball_self one_pos))
  have h6 : q 0 = 1 := by simp [hq]
  rw [h6, norm_one] at h5
  linarith [hsmall u hu]

/-- The capacity of the segment `[-2 t, 2 t]` is `t`. -/
theorem capacity_segment {t : ℝ} (ht : 0 ≤ t) : capacity (realSegment t) = t := by
  have h1 : realSegment t = (fun z : ℂ => (t : ℂ) * z) '' realSegment 1 := by
    ext z
    constructor
    · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
      rcases ht.eq_or_lt with h0 | h0
      · subst h0
        exact ⟨0, ⟨0, by simp, by simp⟩, by
          rw [show s = 0 by linarith]; simp⟩
      · refine ⟨((s / t : ℝ) : ℂ), ⟨s / t, ⟨?_, ?_⟩, rfl⟩, ?_⟩
        · rw [le_div_iff₀ h0]; linarith
        · rw [div_le_iff₀ h0]; linarith
        · have : (t : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
          push_cast; field_simp
    · rintro ⟨_, ⟨s, ⟨h1, h2⟩, rfl⟩, rfl⟩
      exact ⟨t * s, ⟨by nlinarith, by nlinarith⟩, by push_cast; rfl⟩
  have h2 : capacity (realSegment 1) = 1 := by
    refine le_antisymm ?_ one_le_capacity_segment
    rw [realSegment_one, capacity_translate]
    exact capacity_star_le le_rfl
  rw [h1, capacity_smul _ ht, h2, mul_one]

end

end ErdosContinuumLemniscateArea
