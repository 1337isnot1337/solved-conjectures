import Conjectures.PartialCubeProfiles.Core
import Conjectures.PartialCubeProfiles.Approx

/-! # Approximation of profiles by tilts -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal RealInnerProductSpace

namespace PartialCubeProfiles

variable {d : ℕ}

lemma lap_supp {g : Eu d → ℝ} (hc : HasCompactSupport g) : HasCompactSupport (lap g) := by
  refine hc.mono' fun x hx => ?_
  by_contra hn
  refine hx ?_
  have h2 : ∀ i, pd i (pd i g) x = 0 := fun i =>
    image_eq_zero_of_notMem_tsupport fun h' => hn (tsupport_pd g i (tsupport_pd _ i h'))
  simp [lap, h2]

lemma lap_smooth {g : Eu d → ℝ} (h : Smooth g) : Smooth (lap g) :=
  ContDiff.sum fun i _ => pd_smooth (pd_smooth h i) i

lemma int_lap {g : Eu d → ℝ} (h : Smooth g) (hc : HasCompactSupport g) : ∫ x, -lap g x * g x = ∫ x, gsq g x := by
  have i1 : ∀ i, Integrable fun x => g x * pd i (pd i g) x := fun i => int_cs h.continuous hc (pd_smooth (pd_smooth h i) i).continuous
  have i2 : ∀ i, Integrable fun x => pd i g x ^ 2 := fun i => by
    have := int_cs (pd_smooth h i).continuous (pd_supp hc i) (pd_smooth h i).continuous
    exact this.congr (ae_of_all _ fun x => by beta_reduce; ring)
  have e1 : ∀ i, ∫ x, g x * pd i (pd i g) x = -∫ x, pd i g x ^ 2 := fun i => by
    rw [ibp (pd_smooth h i) (pd_supp hc i) h i]; congr 1; exact integral_congr_ae (ae_of_all _ fun x => by beta_reduce; ring)
  calc ∫ x, -lap g x * g x = ∫ x, -∑ i, g x * pd i (pd i g) x := integral_congr_ae (ae_of_all _ fun x => by
        beta_reduce; rw [lap, ← Finset.mul_sum]; ring)
    _ = ∑ i, ∫ x, pd i g x ^ 2 := by
        rw [integral_neg, integral_finsetSum _ fun i _ => i1 i]; simp only [e1, Finset.sum_neg_distrib, neg_neg]
    _ = _ := by rw [← integral_finsetSum _ fun i _ => i2 i]; rfl

/-- A tilt with a small multiple of the ground state is close to its first part. -/
lemma near {L : ℕ} {L' : ℝ} (hL' : 0 < L') (hLL : L' < L) {g : Eu d → ℝ} (hg : Smooth g) (hs : tsupport g ⊆ bxD d L')
    (h0 : ∀ x, 0 ≤ g x) {δ : ℝ} (hδ : 0 < δ) (Φ : Finset (Eu d → ℝ)) (hΦ : ∀ φ ∈ Φ, Continuous φ ∧ HasCompactSupport φ) :
    ∃ T : TD d, (∀ φ ∈ Φ, |(∫ x, φ x * T.u x ^ 2) - ∫ x, φ x * g x ^ 2| ≤ δ) ∧ |T.m - ∫ x, g x ^ 2| ≤ δ ∧ |T.E - ∫ x, gsq g x| ≤ δ := by
  let T : ℕ → TD d := fun n => ⟨L, L', hL', hLL, g, hg, hs, h0, 1 / ((n : ℝ) + 1), by positivity⟩
  have hc : HasCompactSupport g := (T 0).cpt
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hε0 : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hε1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  obtain ⟨M, hM0, hM⟩ := bdd_of_supp hg.continuous hc
  obtain ⟨M', hM0', hM'⟩ := bdd_of_supp (lap_smooth hg).continuous (lap_supp hc)
  set a := (T 0).a
  have ha : ∀ n, (T n).a = a := fun n => rfl
  have hψ : ∀ x ∈ bxD d (L : ℝ), 0 ≤ psi a x ∧ psi a x ≤ 1 := fun x hx =>
    ⟨((T 0).psi_pos hx).le, Finset.prod_le_one₀ (fun i _ => ((T 0).cos_pos hx i).le) fun i _ => Real.cos_le_one _⟩
  have hf : ∀ n x, (T n).f x = g x + 1 / ((n : ℝ) + 1) * psi a x := fun n x => rfl
  have hgD : ∀ x, x ∉ bxD d (L : ℝ) → g x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx ((T 0).supp_sub h)
  have hlD : ∀ x, x ∉ bxD d (L : ℝ) → lap g x = 0 := fun x hx => by
    have h2 : ∀ i, pd i (pd i g) x = 0 := fun i =>
      image_eq_zero_of_notMem_tsupport fun h' => hx ((T 0).supp_sub (tsupport_pd g i (tsupport_pd _ i h')))
    simp [lap, h2]
  have hDb : IntegrableOn (fun _ : Eu d => (1 : ℝ)) (bxD d (L : ℝ)) :=
    (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall 0 (d * L + 1))).mono_set
      ((bxD_ball (T 0).Lpos.le).trans Metric.ball_subset_closedBall)
  have hfb : ∀ n, ∀ x ∈ bxD d (L : ℝ), |(T n).f x| ≤ M + 1 := fun n x hx => by
    have h1 := (abs_le.1 (hM x)).2; have h2 := hψ x hx
    rw [hf, abs_of_nonneg (add_nonneg (h0 x) (mul_nonneg (hε0 n).le h2.1))]
    nlinarith [hε1 n, hε0 n]
  have hfl : ∀ x, Tendsto (fun n => (T n).f x) atTop (𝓝 (g x)) := fun x => by
    simp only [hf]; simpa using (hε.mul_const (psi a x)).const_add (g x)
  -- convergence of the occupation integrals
  have l1 : ∀ φ : Eu d → ℝ, Continuous φ → (∃ K, ∀ x ∈ bxD d (L : ℝ), |φ x| ≤ K) →
      Tendsto (fun n => ∫ x, φ x * (T n).u x ^ 2) atTop (𝓝 (∫ x, φ x * g x ^ 2)) := fun φ hφ ⟨K, hK⟩ => by
    refine tendsto_integral_of_dominated_convergence (indicator (bxD d (L : ℝ)) fun _ => |K| * (M + 1) ^ 2) (fun n =>
      ((T n).u_int hφ).aestronglyMeasurable) ?_ (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · refine (integrable_indicator_iff (bxD_open _).measurableSet).2 ?_
      have := Integrable.const_mul hDb (|K| * (M + 1) ^ 2); simp only [mul_one] at this; exact this
    · rw [(T n).u_mul]
      by_cases hx : x ∈ bxD d (L : ℝ)
      · rw [indicator_of_mem hx, indicator_of_mem hx, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul ((hK x hx).trans (le_abs_self _)) (pow_le_pow_left₀ (abs_nonneg _) (hfb n x hx) 2) (by positivity) (abs_nonneg _)
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, norm_zero]
    · simp only [fun n => (T n).u_mul φ x]
      by_cases hx : x ∈ bxD d (L : ℝ)
      · simp only [fun n => show indicator (bxD d ((T n).L : ℝ)) (fun x => φ x * (T n).f x ^ 2) x = φ x * (T n).f x ^ 2 from indicator_of_mem hx _]
        exact ((hfl x).pow 2).const_mul _
      · simp only [fun n => show indicator (bxD d ((T n).L : ℝ)) (fun x => φ x * (T n).f x ^ 2) x = 0 from indicator_of_notMem hx _]
        rw [hgD x hx]; simp
  have l2 : Tendsto (fun n => (T n).m) atTop (𝓝 (∫ x, g x ^ 2)) := by
    simpa [TD.m] using l1 (fun _ => 1) continuous_const ⟨1, by simp⟩
  have l3 : Tendsto (fun n => (T n).E) atTop (𝓝 (∫ x, gsq g x)) := by
    rw [← int_lap hg hc]
    have e1 : ∀ n x, (T n).κ x * (T n).u x ^ 2 = indicator (bxD d (L : ℝ))
        (fun x => -(lap g x - 1 / ((n : ℝ) + 1) * (d * a ^ 2) * psi a x) * (T n).f x) x := fun n x => by
      rw [(T n).u_mul]
      by_cases hx : x ∈ bxD d (L : ℝ)
      · rw [indicator_of_mem hx, indicator_of_mem hx, pow_two, ← mul_assoc, (T n).κ_eq hx, (T n).f_lap]; rfl
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    simp only [TD.E]
    refine tendsto_integral_of_dominated_convergence (indicator (bxD d (L : ℝ)) fun _ => (M' + d * a ^ 2) * (M + 1)) (fun n =>
      ((T n).u_int (T n).κ_cont).aestronglyMeasurable) ?_ (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · refine (integrable_indicator_iff (bxD_open _).measurableSet).2 ?_
      have := Integrable.const_mul hDb ((M' + d * a ^ 2) * (M + 1)); simp only [mul_one] at this; exact this
    · rw [e1]
      by_cases hx : x ∈ bxD d (L : ℝ)
      · rw [indicator_of_mem hx, indicator_of_mem hx, norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
        have h3 := hψ x hx
        have h4 : |1 / ((n : ℝ) + 1) * (d * a ^ 2) * psi a x| ≤ d * a ^ 2 := by
          have h5 : 0 ≤ (d : ℝ) * a ^ 2 := by positivity
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg (hε0 n).le h5) h3.1)]
          calc _ ≤ 1 * (d * a ^ 2) * 1 := by
                refine mul_le_mul (mul_le_mul_of_nonneg_right (hε1 n) h5) h3.2 h3.1 (by positivity)
            _ = _ := by ring
        have h5 := abs_sub (lap g x) (1 / ((n : ℝ) + 1) * (d * a ^ 2) * psi a x)
        exact mul_le_mul (h5.trans (add_le_add (hM' x) h4)) (hfb n x hx) (abs_nonneg _) (by positivity)
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, norm_zero]
    · simp only [e1]
      by_cases hx : x ∈ bxD d (L : ℝ)
      · simp only [indicator_of_mem hx]
        have h6 : Tendsto (fun n : ℕ => -(lap g x - 1 / ((n : ℝ) + 1) * (d * a ^ 2) * psi a x)) atTop (𝓝 (-lap g x)) := by
          have := (((hε.mul_const ((d : ℝ) * a ^ 2)).mul_const (psi a x)).const_sub (lap g x)).neg
          simpa using this
        exact h6.mul (hfl x)
      · simp only [indicator_of_notMem hx]; rw [hgD x hx, mul_zero]; exact tendsto_const_nhds
  have a1 : ∀ᶠ n in atTop, ∀ φ ∈ Φ, |(∫ x, φ x * (T n).u x ^ 2) - ∫ x, φ x * g x ^ 2| < δ := (Finset.eventually_all Φ).2 fun φ hφ => by
    obtain ⟨K, -, hK⟩ := bdd_of_supp (hΦ φ hφ).1 (hΦ φ hφ).2
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.1 (l1 φ (hΦ φ hφ).1 ⟨K, fun x _ => hK x⟩) δ hδ
  obtain ⟨n, b1, b2, b3⟩ := (a1.and ((Metric.tendsto_nhds.1 l2 δ hδ).and (Metric.tendsto_nhds.1 l3 δ hδ))).exists
  exact ⟨T n, fun φ hφ => (b1 φ hφ).le, by simpa only [Real.dist_eq] using b2.le, by simpa only [Real.dist_eq] using b3.le⟩

end PartialCubeProfiles
