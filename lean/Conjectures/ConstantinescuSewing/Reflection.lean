import Conjectures.ConstantinescuSewing.RiemannMap
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Convex.Contractible

/-!
# Schwarz reflection at the real line

Let `g` be holomorphic on a half disc, with values in the punctured unit disc, and let `‖g‖` tend
to `1` at the diameter. Then `g = exp (i G)` with a function `G` that is holomorphic on a smaller
full disc, real on the diameter and has a positive derivative there. No continuity of `g` itself at
the diameter is assumed.
-/

open Set Filter Topology Metric Complex

namespace ConstantinescuSewing

/-- The open upper half-plane as a set. -/
def upper : Set ℂ := {z | 0 < z.im}

lemma isOpen_upper : IsOpen upper := isOpen_lt continuous_const continuous_im

lemma mem_upper {z : ℂ} : z ∈ upper ↔ 0 < z.im := Iff.rfl

section Cayley

variable {F : ℂ → ℂ} {w : ℂ} {R : ℝ}

private lemma cayley_den {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    a + (starRingEnd ℂ) b ≠ 0 := by
  intro h
  have := congrArg re h
  simp at this
  linarith

private lemma cayley_lt {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    ‖(a - b) / (a + (starRingEnd ℂ) b)‖ < 1 := by
  rw [norm_div, div_lt_one (norm_pos_iff.2 (cayley_den ha hb))]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [← normSq_eq_norm_sq, normSq_apply, ← normSq_eq_norm_sq, normSq_apply]
  simp only [sub_re, sub_im, add_re, add_im, conj_re, conj_im]
  nlinarith [mul_pos ha hb]

/-- The Schwarz–Pick lemma for the right half-plane. -/
lemma cayley_bound (hF : DifferentiableOn ℂ F (ball w R)) (hp : ∀ z ∈ ball w R, 0 < (F z).re)
    {z : ℂ} (hz : z ∈ ball w R) :
    ‖F z - F w‖ ≤ ‖z - w‖ / R * ‖F z + (starRingEnd ℂ) (F w)‖ := by
  have hR : 0 < R := dist_nonneg.trans_lt hz
  have hw := mem_ball_self (x := w) hR
  have hd : DifferentiableOn ℂ (fun z => (F z - F w) / (F z + (starRingEnd ℂ) (F w)))
      (ball w R) :=
    (hF.sub_const _).fun_div (hF.add_const _) fun z hz => cayley_den (hp z hz) (hp w hw)
  have h := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 1) hd (fun z hz => by
    simpa using (cayley_lt (hp z hz) (hp w hw)).le) hz
  simp only [sub_self, zero_div, dist_zero_right, norm_div] at h
  rw [div_le_iff₀ (norm_pos_iff.2 (cayley_den (hp z hz) (hp w hw)))] at h
  rw [dist_eq_norm] at h
  calc _ ≤ _ := h
    _ = _ := by ring

lemma deriv_bound (hR : 0 < R) (hF : DifferentiableOn ℂ F (ball w R))
    (hp : ∀ z ∈ ball w R, 0 < (F z).re) : ‖deriv F w‖ ≤ 2 * (F w).re / R := by
  have hw := mem_ball_self (x := w) hR
  have hd : DifferentiableOn ℂ (fun z => (F z - F w) / (F z + (starRingEnd ℂ) (F w)))
      (ball w R) :=
    (hF.sub_const _).fun_div (hF.add_const _) fun z hz => cayley_den (hp z hz) (hp w hw)
  have h := norm_deriv_le_div_of_mapsTo_ball (R₂ := 1) hd (fun z hz => by
    simpa using (cayley_lt (hp z hz) (hp w hw)).le) hR
  have hF' := (hF.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
  have e := ((hF'.sub_const (F w)).fun_div (hF'.add_const ((starRingEnd ℂ) (F w)))
    (cayley_den (hp w hw) (hp w hw))).deriv
  rw [e] at h
  have hq := hp w hw
  have e2 : F w + (starRingEnd ℂ) (F w) = ((2 * (F w).re : ℝ) : ℂ) := by
    rw [add_conj]
  have e3 : (deriv F w * (F w + (starRingEnd ℂ) (F w)) - (F w - F w) * deriv F w) /
      (F w + (starRingEnd ℂ) (F w)) ^ 2 = deriv F w / ((2 * (F w).re : ℝ) : ℂ) := by
    have : (((2 * (F w).re : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (by positivity)
    rw [e2]; field_simp; ring
  rw [e3, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_le_iff₀ (by positivity)] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-- Harnack's lower bound. -/
lemma harnack_lower (hF : DifferentiableOn ℂ F (ball w R)) (hp : ∀ z ∈ ball w R, 0 < (F z).re)
    {z : ℂ} (hz : z ∈ ball w R) : (F w).re * (R - ‖z - w‖) / (2 * R) ≤ (F z).re := by
  have hR : 0 < R := dist_nonneg.trans_lt hz
  have h := cayley_bound hF hp hz
  have ha := hp w (mem_ball_self hR)
  have hb := hp z hz
  have hzn : ‖z - w‖ < R := by simpa [dist_eq_norm] using hz
  set t := ‖z - w‖ / R with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := (div_lt_one hR).2 hzn
  have h2 : ‖F z - F w‖ ^ 2 ≤ t ^ 2 * ‖F z + (starRingEnd ℂ) (F w)‖ ^ 2 := by
    rw [← mul_pow]; gcongr
  rw [← normSq_eq_norm_sq, normSq_apply, ← normSq_eq_norm_sq, normSq_apply] at h2
  simp only [sub_re, sub_im, add_re, add_im, conj_re, conj_im] at h2
  have h3 : ((F z).re - (F w).re) ^ 2 ≤ (t * ((F z).re + (F w).re)) ^ 2 := by
    nlinarith [sq_nonneg ((F z).im - (F w).im), mul_nonneg (sub_nonneg.2 (by nlinarith : t ^ 2 ≤ 1))
      (sq_nonneg ((F z).im - (F w).im))]
  have h4 := abs_le_of_sq_le_sq h3 (by positivity)
  have h5 : (F w).re * (R - ‖z - w‖) / (2 * R) = (F w).re * (1 - t) / 2 := by
    rw [ht]; field_simp
  rw [h5]
  nlinarith [(abs_le.1 h4).1]

end Cayley

/-- A harmonic function that vanishes on the diameter is bounded by a multiple of the
distance to the diameter. -/
lemma re_le_mul_im {f : ℂ → ℂ} {c : ℝ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball (c : ℂ) r ∩ upper))
    (hb : ∀ x : ℝ, (x : ℂ) ∈ ball (c : ℂ) r → Tendsto (fun z => (f z).re) (𝓝[upper] x) (𝓝 0)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ upper, |z.re - c| < r / 4 → z.im < r / 4 → (f z).re ≤ K * z.im := by
  classical
  have hV : IsOpen (ball (c : ℂ) r ∩ upper) := isOpen_ball.inter isOpen_upper
  let u : ℂ → ℝ := fun z => if 0 < z.im then (f z).re else 0
  have hu : ∀ z, 0 < z.im → u z = (f z).re := fun z hz => ite_eq_left hz
  have hu0 : ∀ z, z.im = 0 → u z = 0 := fun z hz => ite_eq_right (by simp [hz])
  have huc : ContinuousOn u (ball (c : ℂ) r ∩ {z | 0 ≤ z.im}) := by
    rintro z ⟨hz, hz2⟩
    rcases (show 0 ≤ z.im from hz2).eq_or_lt with h | h
    · have hzx : (z.re : ℂ) = z := by apply Complex.ext <;> simp [← h]
      have h1 := hb z.re (by rwa [hzx])
      rw [hzx] at h1
      rw [ContinuousWithinAt, hu0 z h.symm, Metric.tendsto_nhds]
      intro ε hε
      have h2 := eventually_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 h1 ε hε)
      refine eventually_nhdsWithin_iff.2 (h2.mono fun w hw _ => ?_)
      by_cases hw2 : 0 < w.im
      · rw [hu w hw2]; exact hw hw2
      · have : u w = 0 := ite_eq_right hw2
        simpa [this] using hε
    · have h1 : ContinuousAt (fun z => (f z).re) z :=
        continuous_re.continuousAt.comp (hf.continuousOn.continuousAt (hV.mem_nhds ⟨hz, h⟩))
      refine ContinuousAt.continuousWithinAt (h1.congr ?_)
      filter_upwards [isOpen_upper.mem_nhds h] with w hw using (hu w hw).symm
  set C : Set ℂ := closedBall (c : ℂ) (3 * r / 4) ∩ {z | 0 ≤ z.im}
  have hC : IsCompact C :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im)
  have hCs : C ⊆ ball (c : ℂ) r ∩ {z | 0 ≤ z.im} :=
    inter_subset_inter_left _ (closedBall_subset_ball (by linarith))
  obtain ⟨M, hM⟩ := (hC.image_of_continuousOn (huc.mono hCs)).bddAbove
  have hM' : ∀ z ∈ C, u z ≤ M := fun z hz => hM (mem_image_of_mem u hz)
  have hM0 : 0 ≤ M := by
    have := hM' (c : ℂ) ⟨mem_closedBall_self (by positivity), by simp⟩
    rwa [hu0 _ (by simp)] at this
  have hunif := hC.uniformContinuousOn_of_continuous (huc.mono hCs)
  set ρ := r / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  refine ⟨2 * M / ρ, by positivity, fun z₀ hz₀ hx hy => ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hδ2⟩ := Metric.uniformContinuousOn_iff.1 hunif (ε / 2) (by positivity)
  set η := min (δ / 2) (ρ / 2) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η < δ := (min_le_left _ _).trans_lt (by linarith)
  have hη2 : η ≤ ρ / 2 := min_le_right _ _
  set x : ℝ := z₀.re
  set Ω : Set ℂ := ball (x : ℂ) ρ ∩ upper
  have hΩ : IsOpen Ω := isOpen_ball.inter isOpen_upper
  have hcl : closure Ω ⊆ closedBall (x : ℂ) ρ ∩ {z | 0 ≤ z.im} :=
    closure_minimal (fun z hz => ⟨ball_subset_closedBall hz.1, le_of_lt (mem_upper.1 hz.2)⟩)
      (isClosed_closedBall.inter (isClosed_le continuous_const continuous_im))
  have hxc : ‖(x : ℂ) - c‖ < ρ := by
    rw [← ofReal_sub, norm_real]; exact hx
  have hshift : ∀ z ∈ closedBall (x : ℂ) ρ ∩ {z | 0 ≤ z.im},
      z ∈ C ∧ z + η * I ∈ C ∧ 0 < (z + η * I).im := by
    rintro z ⟨h1, h2⟩
    have h1' : ‖z - x‖ ≤ ρ := by simpa [dist_eq_norm] using h1
    have h3 : ‖z - c‖ ≤ ‖z - x‖ + ‖(x : ℂ) - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h2' : 0 ≤ z.im := h2
    have h4 : 0 < (z + η * I).im := by simp; linarith
    refine ⟨⟨?_, h2⟩, ⟨?_, h4.le⟩, h4⟩
    · rw [mem_closedBall, dist_eq_norm]; linarith
    · rw [mem_closedBall, dist_eq_norm]
      have h5 : ‖z + η * I - c‖ ≤ ‖z - c‖ + ‖(η : ℂ) * I‖ := by
        rw [show z + η * I - c = (z - c) + η * I by ring]; exact norm_add_le _ _
      have h6 : ‖(η : ℂ) * I‖ = η := by simp [abs_of_pos hη0]
      linarith
  have hnear : ∀ z ∈ closedBall (x : ℂ) ρ ∩ {z | 0 ≤ z.im},
      |u (z + η * I) - u z| < ε / 2 := by
    intro z hz
    have h := hshift z hz
    refine hδ2 _ h.2.1 _ h.1 ?_
    rw [dist_eq_norm, show z + η * I - z = η * I by ring]
    simpa [abs_of_pos hη0] using hη1
  set b : ℂ → ℂ := fun z => -((2 * M / ρ : ℝ) : ℂ) * I * (z - x) + ((M / ρ ^ 2 : ℝ) : ℂ) * (z - x) ^ 2
  have hbre : ∀ z, (b z).re = 2 * M / ρ * z.im + M / ρ ^ 2 * ((z.re - x) ^ 2 - z.im ^ 2) := by
    intro z
    simp only [b, sq, add_re, mul_re, neg_re, neg_im, ofReal_re, ofReal_im, I_re, I_im, sub_re,
      sub_im, mul_im]
    ring
  have hP := norm_le_of_forall_mem_frontier_norm_le (U := Ω)
    (f := fun z => exp (f (z + η * I) - b z)) (isBounded_ball.subset inter_subset_left)
    (DifferentiableOn.diffContOnCl fun z hz => by
      have h := hshift z (hcl hz)
      have h1 : DifferentiableAt ℂ f (z + η * I) :=
        hf.differentiableAt (hV.mem_nhds ⟨(hCs h.2.1).1, h.2.2⟩)
      have h2 : DifferentiableAt ℂ (fun z => f (z + η * I)) z :=
        DifferentiableAt.comp z h1 (by fun_prop)
      exact ((h2.sub (by fun_prop)).cexp).differentiableWithinAt) (C := Real.exp (ε / 2)) ?_
    (subset_closure (show z₀ ∈ Ω from ⟨?_, hz₀⟩))
  · have hz₀c : z₀ ∈ closedBall (x : ℂ) ρ ∩ {z | 0 ≤ z.im} := by
      refine ⟨?_, le_of_lt (mem_upper.1 hz₀)⟩
      rw [mem_closedBall, dist_eq_norm, show z₀ - x = z₀.im * I by apply Complex.ext <;> simp [x]]
      simpa [abs_of_pos (show 0 < z₀.im from hz₀)] using hy.le
    have h := hshift z₀ hz₀c
    rw [norm_exp, Real.exp_le_exp, sub_re, hbre, ← hu _ h.2.2] at hP
    have h2 := abs_lt.1 (hnear z₀ hz₀c)
    rw [← hu z₀ hz₀]
    have h3 : 0 ≤ M / ρ ^ 2 * z₀.im ^ 2 := by positivity
    simp only [x, sub_self] at hP
    linarith
  · intro z hz
    have hz1 := hcl hz.1
    have h := hshift z hz1
    rw [norm_exp, Real.exp_le_exp, sub_re, hbre, ← hu _ h.2.2]
    have h2 := abs_lt.1 (hnear z hz1)
    have him : 0 ≤ z.im := hz1.2
    suffices u z ≤ 2 * M / ρ * z.im + M / ρ ^ 2 * ((z.re - x) ^ 2 - z.im ^ 2) by linarith
    rcases him.eq_or_lt with h0 | h0
    · rw [hu0 z h0.symm, ← h0]
      have : 0 ≤ M / ρ ^ 2 * (z.re - x) ^ 2 := by positivity
      linarith
    · have hns : z ∉ Ω := by
        have := hz.2; rwa [hΩ.interior_eq] at this
      have h3 : ρ ≤ ‖z - x‖ := by
        by_contra hcon
        exact hns ⟨by rw [mem_ball, dist_eq_norm]; exact not_le.1 hcon, h0⟩
      have h4 : ‖z - x‖ ≤ ρ := by simpa [dist_eq_norm] using hz1.1
      have h5 : (z.re - x) ^ 2 + z.im ^ 2 = ρ ^ 2 := by
        rw [← le_antisymm h4 h3, ← normSq_eq_norm_sq, normSq_apply]
        simp; ring
      have h6 : z.im ≤ ρ := by nlinarith [sq_nonneg (z.re - x)]
      have h7 : 2 * M / ρ * z.im + M / ρ ^ 2 * ((z.re - x) ^ 2 - z.im ^ 2) =
          M + 2 * (M / ρ ^ 2) * (z.im * (ρ - z.im)) := by
        have : (z.re - x) ^ 2 = ρ ^ 2 - z.im ^ 2 := by linarith
        rw [this]; field_simp; ring
      rw [h7]
      have : 0 ≤ 2 * (M / ρ ^ 2) * (z.im * (ρ - z.im)) :=
        mul_nonneg (by positivity) (mul_nonneg him (by linarith))
      linarith [hM' z h.1]
  · rw [mem_ball, dist_eq_norm, show z₀ - x = z₀.im * I by apply Complex.ext <;> simp [x]]
    simpa [abs_of_pos (show 0 < z₀.im from hz₀)] using hy

lemma isSimplyConnected_of_convex {U : Set ℂ} (hU : Convex ℝ U) (hne : U.Nonempty) :
    IsSimplyConnected U := by
  have := hU.contractibleSpace hne
  exact (inferInstance : SimplyConnectedSpace U)

/-- **Schwarz reflection** for the modulus. -/
theorem schwarz_reflect {g : ℂ → ℂ} {c r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball (c : ℂ) r ∩ upper))
    (h0 : ∀ z ∈ ball (c : ℂ) r ∩ upper, g z ≠ 0)
    (h1 : ∀ z ∈ ball (c : ℂ) r ∩ upper, ‖g z‖ < 1)
    (hb : ∀ x : ℝ, (x : ℂ) ∈ ball (c : ℂ) r → Tendsto (fun z => ‖g z‖) (𝓝[upper] x) (𝓝 1)) :
    ∃ δ > 0, δ ≤ r ∧ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (c : ℂ) δ) ∧
      (∀ z ∈ ball (c : ℂ) δ, 0 < z.im → g z = exp (I * G z) ∧ 0 < (G z).im) ∧
      (∀ z ∈ ball (c : ℂ) δ, z.im < 0 → (G z).im < 0) ∧
      (∀ x : ℝ, (x : ℂ) ∈ ball (c : ℂ) δ → (G x).im = 0 ∧ ∃ d : ℝ, 0 < d ∧ HasDerivAt G d x) := by
  classical
  have hV : IsOpen (ball (c : ℂ) r ∩ upper) := isOpen_ball.inter isOpen_upper
  have hup : Convex ℝ upper := convex_halfSpace_im_gt 0
  have hVc : Convex ℝ (ball (c : ℂ) r ∩ upper) := (convex_ball _ _).inter hup
  have hVne : (ball (c : ℂ) r ∩ upper).Nonempty := by
    refine ⟨c + (r / 2 : ℝ) * I, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real, norm_I,
        Real.norm_of_nonneg (by positivity)]
      linarith
    · rw [mem_upper]; simp; positivity
  obtain ⟨l, hl, hl2⟩ := exists_log hV (isSimplyConnected_of_convex hVc hVne) hg h0
  set f : ℂ → ℂ := fun z => -l z with hfdef
  have hf : DifferentiableOn ℂ f (ball (c : ℂ) r ∩ upper) := hl.neg
  have hnorm : ∀ z ∈ ball (c : ℂ) r ∩ upper, (f z).re = -Real.log ‖g z‖ := by
    intro z hz
    rw [← hl2 z hz, norm_exp, Real.log_exp]; simp [f]
  have hp : ∀ z ∈ ball (c : ℂ) r ∩ upper, 0 < (f z).re := by
    intro z hz
    rw [hnorm z hz]
    have := Real.log_neg (norm_pos_iff.2 (h0 z hz)) (h1 z hz)
    linarith
  have hb' : ∀ x : ℝ, (x : ℂ) ∈ ball (c : ℂ) r →
      Tendsto (fun z => (f z).re) (𝓝[upper] x) (𝓝 0) := by
    intro x hx
    have h2 : Tendsto (fun z => -Real.log ‖g z‖) (𝓝[upper] x) (𝓝 0) := by
      have := ((Real.continuousAt_log one_ne_zero).tendsto.comp (hb x hx)).neg
      simpa using this
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hx)]
      with z hz hz2 using (hnorm z ⟨hz2, hz⟩).symm
  obtain ⟨K, hK, hKb⟩ := re_le_mul_im hr hf hb'
  set δ := r / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  set H := ball (c : ℂ) δ ∩ upper with hH
  have hHc : Convex ℝ H := (convex_ball _ _).inter hup
  have hHV : H ⊆ ball (c : ℂ) r ∩ upper :=
    inter_subset_inter_left _ (ball_subset_ball (by rw [hδ]; linarith))
  have hHfacts : ∀ z ∈ H, ‖z - c‖ < δ ∧ 0 < z.im ∧ z.im < δ ∧ |z.re - c| < δ := by
    intro z hz
    have h2 : ‖z - c‖ < δ := by simpa [dist_eq_norm] using hz.1
    have h3 := (abs_im_le_norm (z - c)).trans_lt h2
    have h4 := (abs_re_le_norm (z - c)).trans_lt h2
    simp only [sub_im, ofReal_im, sub_zero, sub_re, ofReal_re] at h3 h4
    exact ⟨h2, hz.2, (le_abs_self _).trans_lt h3, h4⟩
  have hderiv : ∀ z ∈ H, ‖deriv f z‖ ≤ 2 * K := by
    intro z hz
    obtain ⟨h2, h3, h4, h5⟩ := hHfacts z hz
    have hs : ball z z.im ⊆ ball (c : ℂ) r ∩ upper := by
      intro w hw
      have h6 : ‖w - z‖ < z.im := by simpa [dist_eq_norm] using hw
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm]
        have := norm_sub_le_norm_sub_add_norm_sub w z c
        linarith
      · have := (abs_im_le_norm (w - z)).trans_lt h6
        rw [sub_im, abs_lt] at this
        rw [mem_upper]; linarith
    have h7 := deriv_bound h3 (hf.mono hs) (fun w hw => hp w (hs hw))
    have h8 := hKb z h3 (by linarith) (by linarith)
    refine h7.trans ?_
    rw [div_le_iff₀ h3]
    linarith
  have hlip : ∀ x ∈ H, ∀ y ∈ H, ‖f x - f y‖ ≤ 2 * K * ‖x - y‖ := fun x hx y hy =>
    hHc.norm_image_sub_le_of_norm_deriv_le
      (fun z hz => hf.differentiableAt (hV.mem_nhds (hHV hz))) hderiv hy hx
  have hK2 : (0 : ℝ) ≤ 2 * K := by positivity
  obtain ⟨g1, hg1, hg1e⟩ := (LipschitzOnWith.of_dist_le_mul (K := ⟨2 * K, hK2⟩) (s := H)
    (f := fun z => (f z).re) (fun x hx y hy => by
      rw [Real.dist_eq, dist_eq_norm, ← sub_re]
      exact (abs_re_le_norm _).trans (hlip x hx y hy))).extend_real
  obtain ⟨g2, hg2, hg2e⟩ := (LipschitzOnWith.of_dist_le_mul (K := ⟨2 * K, hK2⟩) (s := H)
    (f := fun z => (f z).im) (fun x hx y hy => by
      rw [Real.dist_eq, dist_eq_norm, ← sub_im]
      exact (abs_im_le_norm _).trans (hlip x hx y hy))).extend_real
  set fe : ℂ → ℂ := fun z => (g1 z : ℂ) + g2 z * I with hfe
  have hfec : Continuous fe := by
    have := hg1.continuous
    have := hg2.continuous
    fun_prop
  have hfeH : ∀ z ∈ H, fe z = f z := by
    intro z hz
    have e1 := hg1e hz
    have e2 := hg2e hz
    simp only at e1 e2
    rw [hfe]; simp only; rw [← e1, ← e2, re_add_im]
  have hmemH : ∀ x : ℝ, (x : ℂ) ∈ ball (c : ℂ) δ → H ∈ 𝓝[upper] (x : ℂ) := fun x hx =>
    inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hx)) self_mem_nhdsWithin
  have hneBot : ∀ x : ℝ, (𝓝[upper] (x : ℂ)).NeBot := by
    intro x
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have : closure upper = {z : ℂ | 0 ≤ z.im} := closure_setOfPred_lt_im 0
    rw [this]; simp
  have hδr : ball (c : ℂ) δ ⊆ ball (c : ℂ) r := ball_subset_ball (by rw [hδ]; linarith)
  have hfe0 : ∀ x : ℝ, (x : ℂ) ∈ ball (c : ℂ) δ → (fe x).re = 0 := by
    intro x hx
    have := hneBot x
    refine tendsto_nhds_unique (f := fun z => (fe z).re) (l := 𝓝[upper] (x : ℂ)) ?_
      ((hb' x (hδr hx)).congr' ?_)
    · exact ((continuous_re.comp hfec).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [hmemH x hx] with z hz
      rw [hfeH z hz]
  have hconj : ∀ z, z ∈ ball (c : ℂ) δ → (starRingEnd ℂ) z ∈ ball (c : ℂ) δ := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    rw [← norm_conj]
    simpa using hz
  -- the reflected function
  set Fr : ℂ → ℂ := fun z => if 0 ≤ z.im then fe z else -(starRingEnd ℂ) (fe ((starRingEnd ℂ) z))
    with hFr
  have hFrc : ContinuousOn Fr (ball (c : ℂ) δ) := by
    refine ContinuousOn.if ?_ hfec.continuousOn (Continuous.continuousOn (by fun_prop))
    rintro z ⟨hz, hz2⟩
    have hz3 : z.im = 0 := by
      have h2 : frontier {a : ℂ | 0 ≤ a.im} = {a : ℂ | a.im = 0} := frontier_setOfPred_le_im 0
      rw [h2] at hz2; exact hz2
    have hzx : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hz3]
    have h4 := hfe0 z.re (by rwa [hzx])
    rw [hzx] at h4
    have h5 : (starRingEnd ℂ) z = z := by rw [← hzx, conj_ofReal]
    rw [h5]
    apply Complex.ext <;> simp [h4]
  have hFr1 : ∀ z ∈ H, Fr z = f z := fun z hz => by
    rw [hFr]; simp only [ite_eq_left (le_of_lt (mem_upper.1 hz.2)), hfeH z hz]
  have hFr2 : ∀ z ∈ ball (c : ℂ) δ, z.im < 0 → (starRingEnd ℂ) z ∈ H ∧
      Fr z = -(starRingEnd ℂ) (f ((starRingEnd ℂ) z)) := by
    intro z hz hz2
    have h3 : (starRingEnd ℂ) z ∈ H := ⟨hconj z hz, by rw [mem_upper]; simpa using hz2⟩
    refine ⟨h3, ?_⟩
    rw [hFr]; simp only [ite_eq_right (not_le.2 hz2), hfeH _ h3]
  have hHo : IsOpen H := isOpen_ball.inter isOpen_upper
  have hFrd : DifferentiableOn ℂ Fr (ball (c : ℂ) δ) := by
    refine differentiableOn_of_off_real isOpen_ball hFrc fun z hz hz2 => ?_
    rcases lt_or_gt_of_ne hz2 with h | h
    · have h3 := (hFr2 z hz h).1
      have h4 : DifferentiableAt ℂ f ((starRingEnd ℂ) z) :=
        hf.differentiableAt (hV.mem_nhds (hHV h3))
      have h5 : DifferentiableAt ℂ (fun w => -(starRingEnd ℂ) (f ((starRingEnd ℂ) w))) z := by
        have h6 := h4.hasDerivAt.conj_conj
        rw [conj_conj] at h6
        exact h6.differentiableAt.fun_neg
      refine h5.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hz, (isOpen_lt continuous_im continuous_const).mem_nhds h]
        with w hw hw2 using (hFr2 w hw hw2).2
    · have h3 : z ∈ H := ⟨hz, h⟩
      refine (hf.differentiableAt (hV.mem_nhds (hHV h3))).congr_of_eventuallyEq ?_
      filter_upwards [hHo.mem_nhds h3] with w hw using hFr1 w hw
  refine ⟨δ, hδ0, by rw [hδ]; linarith, fun z => I * Fr z, hFrd.const_mul I, ?_, ?_, ?_⟩
  · intro z hz hz2
    have h3 : z ∈ H := ⟨hz, hz2⟩
    dsimp only
    refine ⟨?_, ?_⟩
    · rw [hFr1 z h3, ← mul_assoc, I_mul_I, ← hl2 z (hHV h3)]
      simp [f]
    · rw [hFr1 z h3]; simpa using hp z (hHV h3)
  · intro z hz hz2
    obtain ⟨h3, h4⟩ := hFr2 z hz hz2
    simp only [h4]
    simpa using hp _ (hHV h3)
  · intro x hx
    have hFrx : (Fr x).re = 0 := by
      rw [hFr]; simpa using hfe0 x hx
    refine ⟨by simpa using hFrx, ?_⟩
    have hD := (hFrd.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
    set d := deriv Fr x
    have hDI : HasDerivAt (fun z => I * Fr z) (I * d) x := hD.const_mul I
    -- the derivative is real
    have hreal : (I * d).im = 0 := by
      have h2 : HasDerivAt (fun t : ℝ => (I * Fr (t : ℂ)).im) (I * d).im x := by
        have := hDI.comp_ofReal
        exact (imCLM.hasFDerivAt.comp_hasDerivAt x this)
      have h3 : HasDerivAt (fun t : ℝ => (I * Fr (t : ℂ)).im) 0 x := by
        refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
        have : ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ∈ ball (c : ℂ) δ :=
          continuous_ofReal.continuousAt.eventually_mem (isOpen_ball.mem_nhds hx)
        filter_upwards [this] with t ht
        rw [hFr]; simpa using hfe0 t ht
      exact h2.unique h3
    -- the derivative is positive
    have hpos : 0 < (I * d).re := by
      have hxδ : ‖(x : ℂ) - c‖ < δ := by simpa [dist_eq_norm] using hx
      set ρ := (δ - ‖(x : ℂ) - c‖) / 2 with hρ
      have hρ0 : 0 < ρ := by rw [hρ]; linarith
      set w : ℂ := x + ρ * I with hw
      have hwx : ‖w - x‖ = ρ := by rw [hw]; simp [abs_of_pos hρ0]
      have hs : ball w ρ ⊆ H := by
        intro z hz
        have h6 : ‖z - w‖ < ρ := by simpa [dist_eq_norm] using hz
        refine ⟨?_, ?_⟩
        · rw [mem_ball, dist_eq_norm]
          have h7 := norm_sub_le_norm_sub_add_norm_sub z w c
          have h8 := norm_sub_le_norm_sub_add_norm_sub w x c
          rw [hρ] at *; linarith
        · have := (abs_im_le_norm (z - w)).trans_lt h6
          rw [sub_im, abs_lt] at this
          rw [mem_upper]
          simp [hw] at this; linarith
      have hwH : w ∈ H := hs (mem_ball_self hρ0)
      set a := (f w).re with ha
      have ha0 : 0 < a := hp w (hHV hwH)
      have h2 : ∀ y : ℝ, y ∈ Ioo 0 ρ → a / (2 * ρ) ≤ (y⁻¹ • ((Fr (x + y * I)).re - (Fr x).re)) := by
        intro y hy
        have hyb : (x + y * I : ℂ) ∈ ball w ρ := by
          rw [mem_ball, dist_eq_norm, hw,
            show (x + y * I - (x + ρ * I) : ℂ) = ((y - ρ : ℝ) : ℂ) * I by push_cast; ring,
            norm_mul, norm_I, norm_real, mul_one, Real.norm_eq_abs, abs_lt]
          exact ⟨by linarith [hy.1], by linarith [hy.2, hy.1]⟩
        have h3 := harnack_lower (hf.mono (hs.trans hHV)) (fun z hz => hp z (hHV (hs hz))) hyb
        have h4 : ‖(x + y * I : ℂ) - w‖ = ρ - y := by
          rw [hw, show (x + y * I - (x + ρ * I) : ℂ) = ((y - ρ : ℝ) : ℂ) * I by push_cast; ring,
            norm_mul, norm_I, norm_real, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith [hy.2])]
          ring
        rw [h4] at h3
        rw [hFr1 _ (hs hyb), hFrx, sub_zero, smul_eq_mul, le_inv_mul_iff₀ hy.1]
        calc _ = a * (ρ - (ρ - y)) / (2 * ρ) := by ring
          _ ≤ _ := h3
      have h3 : HasDerivAt (fun y : ℝ => (Fr (x + y * I)).re) (d * I).re 0 := by
        have h4 : HasDerivAt (fun y : ℝ => (x + y * I : ℂ)) I 0 := by
          have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).const_add (x : ℂ)
          simpa using this
        have h5 : HasDerivAt Fr d ((fun y : ℝ => (x + y * I : ℂ)) 0) := by simpa using hD
        have h6 := h5.comp (0 : ℝ) h4
        exact reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h6
      have h4 := h3.tendsto_slope_zero_right
      have h5 : a / (2 * ρ) ≤ (d * I).re := by
        refine ge_of_tendsto h4 ?_
        filter_upwards [Ioo_mem_nhdsGT hρ0] with y hy
        simpa using h2 y hy
      rw [mul_comm]
      exact lt_of_lt_of_le (by positivity) h5
    refine ⟨(I * d).re, hpos, ?_⟩
    have : ((I * d).re : ℂ) = I * d := by apply Complex.ext; · simp
                                          · rw [hreal]; simp
    rw [this]; exact hDI

end ConstantinescuSewing
