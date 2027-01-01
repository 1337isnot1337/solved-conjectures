import Conjectures.PythagoreanAverages.Results
import Conjectures.PythagoreanAverages.FiniteTranslates

/-!
# Pythagorean averages: finitely generated actions

For a finitely generated action the averages of two bounded functions converge in `L²`, and the
averages of the measures of the Pythagorean intersections of a set of positive measure converge
to a positive limit.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter MeasureTheory Topology
open scoped InnerProductSpace ENNReal NNReal
open OAI.EuclideanFiveColor.BoundedMeasurable

/-- The proportion of the triangle in the square converges to a nonzero limit. -/
theorem tendsto_card_tri {c : ℕ} (hc : 0 < c) (hc2 : c ≤ 2) : ∃ l : ℂ, l ≠ 0 ∧
    Tendsto (fun N : ℕ => ((N : ℂ) ^ 2)⁻¹ * ((tri c N).card : ℂ)) atTop (𝓝 l) := by
  obtain ⟨l, hl⟩ := tendsto_periodic hc one_pos (φ := fun _ => 1) (fun _ _ => rfl)
    (fun _ _ => rfl) (C := 1) fun _ => by simp
  simp only [sum_const, nsmul_eq_mul, mul_one] at hl
  refine ⟨l, fun h0 => ?_, hl⟩
  have h1 : (1 / 16 : ℝ) ≤ ‖l‖ := by
    refine ge_of_tendsto hl.norm ?_
    filter_upwards [eventually_ge_atTop 6] with N hN
    have h2 : (0 : ℝ) < (N : ℝ) ^ 2 := by
      have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      positivity
    have h3 : ((N : ℝ) ^ 2) ≤ 16 * (tri c N).card := by exact_mod_cast card_tri_ge hc2 hN
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, Complex.norm_natCast, inv_mul_eq_div,
      le_div_iff₀ h2]
    linarith
  rw [h0, norm_zero] at h1
  norm_num at h1

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

namespace MultAction

/-- Convergence of the averages of bounded functions in the Hilbert space. -/
theorem exists_lim_avgFunc (hFKM : FKMTheorem) {A : MultAction μ} (hA : A.IsFinitelyGenerated)
    (F G : Func X) {q : Fin 3 → Quad} {c : ℕ} (hq : IsRow q c) :
    ∃ v : Lp ℂ 2 μ, Tendsto (fun N => l2 μ (A.avgFunc q c N F G)) atTop (𝓝 v) := by
  have hF := hA.finite_range (l2 μ F)
  have hG := hA.finite_range (l2 μ G)
  have hc0 : 0 < c := lt_of_lt_of_le (q 0).slope_pos (hq.slope_le 0)
  obtain ⟨v, hv⟩ := converges_of_finite hFKM (A.multiplier G) hF hG
    (condC_of_totallyBounded hF.totallyBounded) (condC_of_totallyBounded hG.totallyBounded)
    hq.injective hq.slope_le hq.le_two (hq.ne_add (by decide)) (hq.ne_add (by decide))
  obtain ⟨l, hl0, hl⟩ := tendsto_card_tri hc0 hq.le_two
  refine ⟨l⁻¹ • v, ((hl.inv₀ hl0).smul hv).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : N ≠ 0))
  have h1 : l2 μ (A.avgFunc q c N F G) =
      ((tri c N).card : ℂ)⁻¹ • pairSum (A.multiplier G) q c (l2 μ F) N := by
    rw [pairSum_eq]; rfl
  rw [h1, smul_smul]
  congr 1
  rw [mul_inv, inv_inv, mul_comm ((N : ℂ) ^ 2), mul_inv_cancel_right₀ hN0]

/-- **Norm convergence for finitely generated actions.**  For arbitrary bounded functions the
averages of either row converge in `L²`. -/
theorem IsFinitelyGenerated.exists_lim_avg (hFKM : FKMTheorem) {A : MultAction μ}
    (hA : A.IsFinitelyGenerated) {F G : X → ℂ} (hF : MemLp F ∞ μ) (hG : MemLp G ∞ μ)
    {q : Fin 3 → Quad} {c : ℕ} (hq : IsRow q c) :
    ∃ L : X → ℂ, MemLp L 2 μ ∧
      Tendsto (fun N => eLpNorm (fun x => A.avg q c N F G x - L x) 2 μ) atTop (𝓝 0) := by
  obtain ⟨F', hF'⟩ := exists_func hF
  obtain ⟨G', hG'⟩ := exists_func hG
  obtain ⟨v, hv⟩ := exists_lim_avgFunc hFKM hA F' G' hq
  refine ⟨v, Lp.memLp v, ?_⟩
  have h1 := ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.mp hv)
  rw [ENNReal.ofReal_zero] at h1
  refine h1.congr fun N => ?_
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (l2 μ (A.avgFunc q c N F' G')) v,
    l2_ae μ (A.avgFunc q c N F' G'), A.avg_congr q c N hF' hG'] with x h2 h3 h4
  rw [h2, Pi.sub_apply, h3, avgFunc_apply, h4]

/-- **Vanishing of the norm for finitely generated actions**, for either row. -/
theorem IsFinitelyGenerated.tendsto_norm_avg (hFKM : FKMTheorem) {A : MultAction μ}
    (hA : A.IsFinitelyGenerated) {F G : X → ℂ} (hF : MemLp F ∞ μ) (hG : MemLp G ∞ μ)
    {q : Fin 3 → Quad} {c : ℕ} (hq : IsRow q c) (h : A.IsAperiodic F ∨ A.IsAperiodic G) :
    Tendsto (fun N => eLpNorm (A.avg q c N F G) 2 μ) atTop (𝓝 0) :=
  MultAction.tendsto_norm_avg hFKM A hF hG (hA.conditionC (hF.mono_exponent le_top))
    (hA.conditionC (hG.mono_exponent le_top)) hq h

/-- **Vanishing of the integrals for finitely generated actions.**  In the first row an aperiodic
function in one of the first two positions suffices; in the second row an aperiodic function in
any position. -/
theorem IsFinitelyGenerated.tendsto_tripleAvg (hFKM : FKMTheorem) {A : MultAction μ}
    (hA : A.IsFinitelyGenerated) {F : Fin 3 → X → ℂ} (hF : ∀ k, MemLp (F k) ∞ μ)
    {q : Fin 3 → Quad} {c : ℕ} (hq : IsRow q c) {i : Fin 3} (hi : q i ≠ .add)
    (h : A.IsAperiodic (F i)) : Tendsto (fun N => A.tripleAvg q c N F) atTop (𝓝 0) :=
  MultAction.tendsto_tripleAvg hFKM A hF
    (fun k => hA.conditionC ((hF k).mono_exponent le_top)) hq hi h

/-- **The averages of the Pythagorean intersections converge** for finitely generated actions. -/
theorem IsFinitelyGenerated.exists_lim_pythAvg (hFKM : FKMTheorem) {A : MultAction μ}
    (hA : A.IsFinitelyGenerated) {E : Set X} (hE : MeasurableSet E) :
    ∃ l : ℝ, Tendsto (pythAvg A E) atTop (𝓝 l) := by
  set F := chi E hE
  obtain ⟨v, hv⟩ := exists_lim_avgFunc hFKM hA (A.shift (pr 2) F) F IsRow.first
  have h1 : Tendsto (fun N => ⟪l2 μ (bmConj F), l2 μ (A.avgFunc rowOne 1 N (A.shift (pr 2) F) F)⟫_ℂ)
      atTop (𝓝 ⟪l2 μ (bmConj F), v⟫_ℂ) := tendsto_const_nhds.inner hv
  have h2 := (Complex.continuous_re.tendsto _).comp h1
  refine ⟨_, h2.congr fun N => ?_⟩
  have h3 := A.pythAvg_eq hE N
  have h4 := A.tripleAvg_eq rowOne 1 N ![A.shift (pr 2) F, F, F]
  rw [h4] at h3
  rw [Function.comp, ← Complex.ofReal_re (pythAvg A E N), ← h3]
  congr 1
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [l2_ae μ (bmConj F), l2_ae μ (A.avgFunc rowOne 1 N (A.shift (pr 2) F) F)]
    with x h5 h6
  rw [h5, h6]; simp [RCLike.inner_apply]

/-- **Pythagorean recurrence for finitely generated actions.**  For every measurable set of
positive measure the averages over `1 ≤ n < m ≤ N` of
`μ(T_{2mn}⁻¹ E ∩ T_{m²-n²}⁻¹ E ∩ T_{m²+n²}⁻¹ E)` converge to a strictly positive limit.  No
ergodicity is assumed. -/
theorem IsFinitelyGenerated.exists_pos_lim_pythAvg (hFKM : FKMTheorem) (hFM : FMTheorem.{u_1})
    {A : MultAction μ} (hA : A.IsFinitelyGenerated) {E : Set X} (hE : MeasurableSet E)
    (hpos : 0 < μ E) : ∃ l : ℝ, 0 < l ∧ Tendsto (pythAvg A E) atTop (𝓝 l) := by
  obtain ⟨l, hl⟩ := hA.exists_lim_pythAvg hFKM hE
  have hm : MemLp (E.indicator fun _ => (1 : ℂ)) 2 μ := (memLp_const 1).indicator hE.nullMeasurableSet
  obtain ⟨c, hc, hfr⟩ := A.frequently_pythAvg hFKM hFM hE (hA.conditionC hm) hpos
  exact ⟨l, hc.trans_le (ge_of_tendsto_of_frequently hl hfr), hl⟩

end MultAction

end PythagoreanAverages

end
