import Conjectures.CoffeySmith.Zeta
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.Calculus.LogDeriv

/-!
# Zeros of `(s - 1) ζ(s)` near `2 + it`

For every real `t` there are zeros `ρ` within distance `13/8` of `2 + it` with natural number
weights `m ρ` (in the proof, their orders) of total size `O(log (|t| + 4))`, such that at the
points `s` of the disk of radius `49/32` about `2 + it` with `zetaE s ≠ 0` the logarithmic
derivative is the sum of `m ρ / (s - ρ)` up to `O(log (|t| + 4))`. The constant does not depend
on `t`.
-/

open Complex Metric Set Filter Topology MeromorphicOn
open ErdosTuranConjugacyClassOrders (zetaE)

namespace CoffeySmith

/-- Logarithmic derivative of a zero-free function with controlled growth, on a smaller disk. -/
lemma logDeriv_le_of_zeroFree {h : ℂ → ℂ} {M : ℝ} (hM : 0 < M)
    (hh : ∀ z ∈ ball (0 : ℂ) (13 / 8), AnalyticAt ℂ h z)
    (hne : ∀ z ∈ ball (0 : ℂ) (13 / 8), h z ≠ 0)
    (hbd : ∀ z ∈ ball (0 : ℂ) (13 / 8), Real.log ‖h z‖ - Real.log ‖h 0‖ ≤ M)
    {w : ℂ} (hw : ‖w‖ ≤ 49 / 32) : ‖logDeriv h w‖ ≤ 1600 * M := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (13 / 8) := mem_ball_self (by norm_num)
  have hd : DifferentiableOn ℂ (logDeriv h) (ball 0 (13 / 8)) := fun z hz =>
    ((hh z hz).deriv.differentiableAt.div (hh z hz).differentiableAt
      (hne z hz)).differentiableWithinAt
  obtain ⟨H0, hH0⟩ := hd.isExactOn_ball
  set H : ℂ → ℂ := fun z => H0 z - H0 0 with hH
  have hHd : ∀ z ∈ ball (0 : ℂ) (13 / 8), HasDerivAt H (logDeriv h z) z := fun z hz =>
    (hH0 z hz).sub_const _
  have hexp : ∀ z ∈ ball (0 : ℂ) (13 / 8), h z = h 0 * cexp (H z) := by
    have hk : ∀ z ∈ ball (0 : ℂ) (13 / 8), HasDerivAt (fun z => h z * cexp (-H z)) 0 z := by
      intro z hz
      refine ((hh z hz).differentiableAt.hasDerivAt.mul (hHd z hz).neg.cexp).congr_deriv ?_
      have := hne z hz
      rw [logDeriv_apply]
      field_simp
      ring
    intro z hz
    have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) (13 / 8)).isPreconnected
      (fun x hx => (hk x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hk x hx).deriv) hz h0
    have h1 : H 0 = 0 := by simp [hH]
    rw [h1, neg_zero, Complex.exp_zero, mul_one] at this
    rw [← this, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hre : MapsTo H (ball 0 (13 / 8)) {z | z.re ≤ M} := by
    intro z hz
    have h1 := hbd z hz
    have h2 := congrArg (fun x => Real.log ‖x‖) (hexp z hz)
    simp only [norm_mul, Complex.norm_exp] at h2
    rw [Real.log_mul (norm_ne_zero_iff.2 (hne 0 h0)) (Real.exp_pos _).ne', Real.log_exp] at h2
    change (H z).re ≤ M
    linarith
  have hHdo : DifferentiableOn ℂ H (ball 0 (13 / 8)) := fun z hz =>
    (hHd z hz).differentiableAt.differentiableWithinAt
  have hsmall : ∀ z : ℂ, ‖z‖ ≤ 25 / 16 → ‖H z‖ ≤ 50 * M := by
    intro z hz
    have hzm : z ∈ ball (0 : ℂ) (13 / 8) := mem_ball_zero_iff.2 (by linarith)
    refine (Complex.borelCaratheodory_zero hM hHdo hre (by norm_num) hzm
      (by simp [hH])).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hsub : closedBall w (1 / 32) ⊆ ball (0 : ℂ) (13 / 8) := fun z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    have := norm_add_le (z - w) w
    rw [sub_add_cancel] at this
    linarith
  have hwm : w ∈ ball (0 : ℂ) (13 / 8) := mem_ball_zero_iff.2 (by linarith)
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := w) (R := 1 / 32) (C := 50 * M)
    (f := H) (by norm_num) ((hHdo.mono (by
      rw [closure_ball _ (by norm_num)]; exact hsub)).diffContOnCl) (fun z hz => by
      refine hsmall z ?_
      rw [mem_sphere, dist_eq_norm] at hz
      have := norm_add_le (z - w) w
      rw [sub_add_cancel] at this
      linarith)
  rw [(hHd w hwm).deriv] at this
  exact this.trans (le_of_eq (by ring))

/-- Factor out the zeros in the closed disk of radius `13/8` of a function analytic on the closed
disk of radius `61/32`. -/
lemma factor_zeros {f : ℂ → ℂ} (hf : ∀ z ∈ closedBall (0 : ℂ) (61 / 32), AnalyticAt ℂ f z)
    (h0 : f 0 ≠ 0) :
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ) (h : ℂ → ℂ),
      (∀ u ∈ Z, ‖u‖ ≤ 13 / 8 ∧ f u = 0) ∧
      (∀ z ∈ closedBall (0 : ℂ) (15 / 8), AnalyticAt ℂ h z) ∧
      (∀ z ∈ closedBall (0 : ℂ) (13 / 8), h z ≠ 0) ∧
      (∀ z ∈ closedBall (0 : ℂ) (15 / 8), f z = (∏ u ∈ Z, (z - u) ^ m u) * h z) ∧
      (∑ u ∈ Z, (m u : ℝ)) =
        ((∑ᶠ u, divisor f (closedBall (0 : ℂ) (13 / 8)) u : ℤ) : ℝ) := by
  classical
  set U := closedBall (0 : ℂ) (61 / 32) with hU
  have hfU : AnalyticOnNhd ℂ f U := hf
  have h0U : (0 : ℂ) ∈ U := mem_closedBall_self (by norm_num)
  have hfin : (divisor f U).support.Finite :=
    (divisor f U).finiteSupport (isCompact_closedBall _ _)
  have horder : ∀ u : U, meromorphicOrderAt f u ≠ ⊤ := by
    intro u
    have h1 : meromorphicOrderAt f 0 ≠ ⊤ := by
      rw [(hfU 0 h0U).meromorphicOrderAt_eq, (hfU 0 h0U).analyticOrderAt_eq_zero.2 h0]
      simp
    exact hfU.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_closedBall _ _).isPreconnected h0U u.2 h1
  obtain ⟨g, hga, hgne, heq⟩ := hfU.meromorphicOn.extract_zeros_poles horder hfin
  set D := divisor f U with hD
  have hDnn : ∀ u, 0 ≤ D u := fun u => hfU.divisor_nonneg u
  set m : ℂ → ℕ := fun u => (D u).toNat with hm
  have hmD : ∀ u, ((m u : ℤ)) = D u := fun u => Int.toNat_of_nonneg (hDnn u)
  set S := hfin.toFinset with hS
  have hprod : (∏ᶠ u, (· - u) ^ D u) = fun z => ∏ u ∈ S, (z - u) ^ m u := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := S)]
    · funext z
      rw [Finset.prod_apply]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [Pi.pow_apply, ← hmD, zpow_natCast]
    · intro u hu
      rw [Function.FactorizedRational.mulSupport] at hu
      simpa [hS] using hu
  have hPan : ∀ T : Finset ℂ, ∀ z, AnalyticAt ℂ (fun z => ∏ u ∈ T, (z - u) ^ m u) z := by
    intro T z
    exact Finset.analyticAt_fun_prod T fun u _ => (analyticAt_id.sub analyticAt_const).pow _
  have heqU : ∀ z ∈ U, f z = (∏ u ∈ S, (z - u) ^ m u) * g z := by
    intro z hz
    have hne : (𝓝[U \ {z}] z).NeBot := by
      have : AccPt z (𝓟 U) := by
        have h2 := (convex_closedBall (0 : ℂ) (61 / 32)).isPreconnected.preperfect_of_nontrivial
          ⟨0, h0U, 1, mem_closedBall_zero_iff.2 (by norm_num), zero_ne_one⟩
        exact h2 z hz
      rwa [accPt_principal_iff_nhdsWithin] at this
    have h1 : f =ᶠ[𝓝[U \ {z}] z] fun z => (∏ u ∈ S, (z - u) ^ m u) * g z := by
      have h3 := mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 heq z hz
      filter_upwards [nhdsWithin_mono z (show U \ {z} ⊆ {z}ᶜ from fun x hx => hx.2) h3,
        self_mem_nhdsWithin] with x h4 h5
      rcases h4 with h4 | h4
      · rw [mem_ofPred_eq, hprod] at h4
        exact h4
      · exact absurd h5.1 h4
    have hle : 𝓝[U \ {z}] z ≤ 𝓝 z := nhdsWithin_le_nhds
    exact tendsto_nhds_unique_of_eventuallyEq ((hfU z hz).continuousAt.mono_left hle)
      (((hPan S z).continuousAt.mul (hga z hz).continuousAt).mono_left hle) h1
  set Z := S.filter fun u => ‖u‖ ≤ 13 / 8 with hZ
  set h : ℂ → ℂ := fun z => (∏ u ∈ S.filter (fun u => ¬‖u‖ ≤ 13 / 8), (z - u) ^ m u) * g z with hh
  have h15 : closedBall (0 : ℂ) (15 / 8) ⊆ U := closedBall_subset_closedBall (by norm_num)
  have hfac : ∀ z ∈ U, f z = (∏ u ∈ Z, (z - u) ^ m u) * h z := by
    intro z hz
    rw [heqU z hz, hh, hZ]
    simp only
    rw [← mul_assoc, Finset.prod_filter_mul_prod_filter_not]
  have hSU : ∀ u ∈ S, u ∈ U := fun u hu =>
    D.supportWithinDomain (by simpa [hS] using hu)
  have hmpos : ∀ u ∈ S, m u ≠ 0 := by
    intro u hu h1
    have h2 : D u ≠ 0 := by simpa [hS] using hu
    exact h2 (by rw [← hmD, h1]; rfl)
  refine ⟨Z, m, h, ?_, ?_, ?_, fun z hz => hfac z (h15 hz), ?_⟩
  · intro u hu
    rw [hZ, Finset.mem_filter] at hu
    refine ⟨hu.2, ?_⟩
    rw [heqU u (hSU u hu.1),
      Finset.prod_eq_zero hu.1 (by rw [sub_self, zero_pow (hmpos u hu.1)]), zero_mul]
  · intro z hz
    exact (hPan _ z).mul (hga z (h15 hz))
  · intro z hz
    have hzU : z ∈ U := closedBall_subset_closedBall (by norm_num) hz
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ (sub_ne_zero.2 ?_))
      (hgne ⟨z, hzU⟩)
    rintro rfl
    exact (Finset.mem_filter.1 hu).2 (mem_closedBall_zero_iff.1 hz)
  · have hsub : closedBall (0 : ℂ) (13 / 8) ⊆ U := closedBall_subset_closedBall (by norm_num)
    have hval : ∀ u, divisor f (closedBall (0 : ℂ) (13 / 8)) u =
        if ‖u‖ ≤ 13 / 8 then D u else 0 := by
      intro u
      split_ifs with hu
      · have hu' : u ∈ closedBall (0 : ℂ) (13 / 8) := mem_closedBall_zero_iff.2 hu
        rw [divisor_apply (hfU.meromorphicOn.mono_set hsub) hu', hD,
          divisor_apply hfU.meromorphicOn (hsub hu')]
      · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _
          (by rwa [mem_closedBall_zero_iff])
    rw [finsum_eq_sum_of_support_subset (s := Z)]
    · push_cast
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [hZ, Finset.mem_filter] at hu
      rw [hval, ite_eq_left hu.2, ← hmD, Int.cast_natCast]
    · intro u hu
      rw [Function.mem_support, hval] at hu
      split_ifs at hu with h1
      · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨by simpa [hS] using hu, h1⟩)
      · exact absurd rfl hu

/-- The local zero count and partial fraction estimate for `(s - 1) ζ(s)`. -/
theorem local_zeros : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ∃ (Z : Finset ℂ) (m : ℂ → ℕ),
    (∀ ρ ∈ Z, zetaE ρ = 0 ∧ ‖ρ - (2 + t * I)‖ ≤ 13 / 8) ∧
    (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ C * Real.log (|t| + 4) ∧
    ∀ s : ℂ, ‖s - (2 + t * I)‖ ≤ 49 / 32 → zetaE s ≠ 0 →
      ‖logDeriv zetaE s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ ≤ C * Real.log (|t| + 4) := by
  obtain ⟨K, hK, hgrow⟩ := zetaE_growth
  set A : ℝ := 1 + 2 * K with hA
  set B : ℝ := Real.log A + Real.log 3 + 2 with hB
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  have hB0 : 2 ≤ B := by
    have := Real.log_nonneg hA1
    have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    linarith
  set c15 : ℝ := Real.log (15 / 13) with hc15
  have hc15p : 0 < c15 := Real.log_pos (by norm_num)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set C1 : ℝ := B / c15 with hC1
  have hC1p : 0 < C1 := div_pos (by linarith) hc15p
  refine ⟨1600 * (2 * (C1 * Real.log 4) + B) + C1, by positivity, fun t => ?_⟩
  set L : ℝ := Real.log (|t| + 4) with hL
  have ht4 : 4 ≤ |t| + 4 := by linarith [abs_nonneg t]
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  set s0 : ℂ := 2 + t * I with hs0
  set f : ℂ → ℂ := fun z => zetaE (s0 + z) with hf
  have hre : ∀ z : ℂ, ‖z‖ ≤ 61 / 32 → 1 / 16 ≤ 2 + z.re ∧ (s0 + z).re = 2 + z.re := by
    intro z hz
    have := (abs_le.1 (abs_re_le_norm z)).1
    refine ⟨by linarith, by simp [hs0]⟩
  have hfan : ∀ z ∈ closedBall (0 : ℂ) (61 / 32), AnalyticAt ℂ f z := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    have h1 : 1 / 16 < (s0 + z).re := by
      have := (abs_le.1 (abs_re_le_norm z)).1
      rw [(hre z hz).2]; linarith
    have h2 : AnalyticAt ℂ zetaE (s0 + z) :=
      DifferentiableOn.analyticAt (s := {w : ℂ | 1 / 16 < w.re})
        (fun w hw => (zetaE_diffAt hw).differentiableWithinAt)
        ((isOpen_lt continuous_const continuous_re).mem_nhds h1)
    exact h2.comp (f := fun z => s0 + z) (analyticAt_const.add analyticAt_id)
  have hf0 : 1 / 3 ≤ ‖f 0‖ := by
    rw [hf]; simp only [add_zero]
    exact zetaE_two_line t
  have hf0ne : f 0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hf0; norm_num at hf0
  set M : ℝ := A * (|t| + 4) ^ 2 with hM
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hA1 (one_le_pow₀ (by linarith))
  have hfM : ∀ z : ℂ, ‖z‖ ≤ 15 / 8 → ‖f z‖ ≤ M := by
    intro z hz
    have h1 := hre z (by linarith)
    have hs : ‖s0 + z‖ ≤ |t| + 4 := by
      have h2 : ‖s0‖ ≤ 2 + |t| := by
        refine (norm_add_le _ _).trans ?_
        simp
      linarith [norm_add_le s0 z]
    have hs1 : ‖s0 + z - 1‖ ≤ 2 * (|t| + 4) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]; linarith [abs_nonneg t]
    refine (hgrow (s0 + z) (by rw [h1.2]; exact h1.1)).trans ?_
    have h3 : ‖s0 + z - 1‖ * ‖s0 + z‖ ≤ 2 * (|t| + 4) * (|t| + 4) :=
      mul_le_mul hs1 hs (norm_nonneg _) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 hK
    rw [hM, hA]
    nlinarith [abs_nonneg t]
  have hlogM : Real.log (M / ‖f 0‖) ≤ B * L := by
    have h1 : M / ‖f 0‖ ≤ 3 * M := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    refine (Real.log_le_log (div_pos (by linarith) (by linarith)) h1).trans ?_
    rw [Real.log_mul (by norm_num) (by linarith), hM,
      Real.log_mul (by linarith) (by positivity), Real.log_pow, ← hL, hB]
    have h2 := Real.log_nonneg hA1
    have h3 := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    push_cast
    nlinarith
  obtain ⟨Z, m, h, hZ, hhan, hhne, hfac, hsum⟩ := factor_zeros hfan hf0ne
  set n : ℝ := ∑ u ∈ Z, (m u : ℝ) with hn
  have hn0 : 0 ≤ n := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hncount : n ≤ C1 * L := by
    have h15 : |(15 / 8 : ℝ)| = 15 / 8 := abs_of_pos (by norm_num)
    have h13 : |(13 / 8 : ℝ)| = 13 / 8 := abs_of_pos (by norm_num)
    have hj := AnalyticOnNhd.sum_divisor_le (c := 0) (r := 13 / 8) (R := 15 / 8) (M := M) (f := f)
      (by rw [h13]; norm_num) (by rw [h13, h15]; norm_num) hM1
      (by rw [h15]; exact fun z hz => hfan z (closedBall_subset_closedBall (by norm_num) hz))
      hf0ne (by
        rw [h15]; intro z hz
        exact hfM z (mem_sphere_zero_iff_norm.1 hz).le)
    rw [h13, ← hsum, show (15 / 8 : ℝ) / (13 / 8) = 15 / 13 by norm_num, ← hc15] at hj
    refine hj.trans ?_
    rw [hC1, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hlogM hc15p.le
  have hZzero : ∀ u ∈ Z, zetaE (s0 + u) = 0 := fun u hu => (hZ u hu).2
  refine ⟨Z.image (fun u => s0 + u), fun ρ => m (ρ - s0), ?_, ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hρ
    exact ⟨hZzero u hu, by rw [add_sub_cancel_left]; exact (hZ u hu).1⟩
  · rw [Finset.sum_image fun _ _ _ _ h => add_left_cancel h]
    simp only [add_sub_cancel_left]
    refine hncount.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    have : 0 ≤ 1600 * (2 * (C1 * Real.log 4) + B) := by positivity
    linarith
  intro s hs hsne
  set w := s - s0 with hw
  have hsw : s0 + w = s := by rw [hw]; ring
  rw [Finset.sum_image fun _ _ _ _ h => add_left_cancel h]
  simp only [add_sub_cancel_left]
  -- bound for the zero-free factor on the sphere
  have hP : ∀ z : ℂ, ‖z‖ = 15 / 8 → ‖h z‖ ≤ M * (4 : ℝ) ^ n := by
    intro z hz
    have h1 : (1 / 4 : ℝ) ^ n ≤ ‖∏ u ∈ Z, (z - u) ^ m u‖ := by
      rw [hn, Real.rpow_sum_of_pos (by norm_num), norm_prod]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun u hu => ?_
      rw [norm_pow, Real.rpow_natCast]
      refine pow_le_pow_left₀ (by norm_num) ?_ _
      have := norm_sub_norm_le z u
      linarith [(hZ u hu).1]
    have h2 : ‖f z‖ = ‖∏ u ∈ Z, (z - u) ^ m u‖ * ‖h z‖ := by
      rw [hfac z (mem_closedBall_zero_iff.2 hz.le), norm_mul]
    have h3 := hfM z hz.le
    rw [h2] at h3
    have h4 := (mul_le_mul_of_nonneg_right h1 (norm_nonneg (h z))).trans h3
    rw [show (1 / 4 : ℝ) = 4⁻¹ by norm_num, Real.inv_rpow (by norm_num),
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)] at h4
    linarith
  have hmax : ∀ z : ℂ, ‖z‖ ≤ 15 / 8 → ‖h z‖ ≤ M * (4 : ℝ) ^ n := by
    intro z hz
    have hcl : closure (ball (0 : ℂ) (15 / 8)) = closedBall 0 (15 / 8) :=
      closure_ball _ (by norm_num)
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) (15 / 8))
      isBounded_ball (DifferentiableOn.diffContOnCl ?_) (fun y hy => ?_) (by
        rw [hcl]; exact mem_closedBall_zero_iff.2 hz)
    · rw [hcl]; exact fun y hy => (hhan y hy).differentiableAt.differentiableWithinAt
    · rw [frontier_ball _ (by norm_num)] at hy
      exact hP y (mem_sphere_zero_iff_norm.1 hy)
  have hh0 : (13 / 8 : ℝ) ^ (-n) * (1 / 3) ≤ ‖h 0‖ := by
    have h1 : ‖∏ u ∈ Z, (0 - u) ^ m u‖ ≤ (13 / 8 : ℝ) ^ n := by
      rw [hn, Real.rpow_sum_of_pos (by norm_num), norm_prod]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun u hu => ?_
      rw [norm_pow, Real.rpow_natCast, zero_sub, norm_neg]
      exact pow_le_pow_left₀ (norm_nonneg _) (hZ u hu).1 _
    have h2 : ‖f 0‖ = ‖∏ u ∈ Z, (0 - u) ^ m u‖ * ‖h 0‖ := by
      rw [hfac 0 (mem_closedBall_self (by norm_num)), norm_mul]
    have h3 := hf0.trans (h2.le.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)))
    rw [Real.rpow_neg (by norm_num), inv_mul_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
    exact h3
  have h13 : ball (0 : ℂ) (13 / 8) ⊆ closedBall 0 (13 / 8) := ball_subset_closedBall
  have h1315 : ball (0 : ℂ) (13 / 8) ⊆ closedBall 0 (15 / 8) :=
    h13.trans (closedBall_subset_closedBall (by norm_num))
  have hlogh : ‖logDeriv h w‖ ≤ 1600 * ((2 * (C1 * Real.log 4) + B) * L) := by
    refine logDeriv_le_of_zeroFree (by positivity) (fun z hz => hhan z (h1315 hz))
      (fun z hz => hhne z (h13 hz)) (fun z hz => ?_) hs
    have hz' : ‖z‖ ≤ 15 / 8 := mem_closedBall_zero_iff.1 (h1315 hz)
    have h1 := Real.log_le_log (norm_pos_iff.2 (hhne z (h13 hz))) (hmax z hz')
    have h2 := Real.log_le_log (by positivity) hh0
    rw [Real.log_mul (by linarith) (by positivity), Real.log_rpow (by norm_num)] at h1
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_rpow (by norm_num),
      one_div, Real.log_inv] at h2
    have h3 : Real.log M + Real.log 3 ≤ B * L := by
      rw [hM, Real.log_mul (by linarith) (by positivity), Real.log_pow, ← hL, hB]
      have := Real.log_nonneg hA1
      have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
      push_cast
      nlinarith
    have h4 : Real.log (13 / 8) ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    have h5 := Real.log_nonneg (show (1 : ℝ) ≤ 13 / 8 by norm_num)
    have h6 : n * Real.log (13 / 8) ≤ n * Real.log 4 := mul_le_mul_of_nonneg_left h4 hn0
    have h7 : n * Real.log 4 ≤ C1 * L * Real.log 4 :=
      mul_le_mul_of_nonneg_right hncount hlog4.le
    nlinarith
  have hwm : w ∈ closedBall (0 : ℂ) (15 / 8) := mem_closedBall_zero_iff.2 (by linarith)
  have hwlt : ‖w‖ < 15 / 8 := by linarith
  have hfw : f w = zetaE s := by rw [hf]; simp only [hsw]
  have hdec : logDeriv f w = (∑ u ∈ Z, (m u : ℂ) / (w - u)) + logDeriv h w := by
    have hev : f =ᶠ[𝓝 w] fun z => (∏ u ∈ Z, (z - u) ^ m u) * h z := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hwlt)] with z hz
      exact hfac z (ball_subset_closedBall hz)
    have hfw0 : f w ≠ 0 := by rwa [hfw]
    rw [hfac w hwm] at hfw0
    have hP0 := left_ne_zero_of_mul hfw0
    have hh0' := right_ne_zero_of_mul hfw0
    have hsub : ∀ u ∈ Z, (w - u) ^ m u ≠ 0 := Finset.prod_ne_zero_iff.1 hP0
    rw [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds, ← logDeriv_apply]
    change logDeriv ((fun z => ∏ u ∈ Z, (z - u) ^ m u) * h) w = _
    rw [logDeriv_mul (f := fun z => ∏ u ∈ Z, (z - u) ^ m u) (g := h) w hP0 hh0' (by fun_prop)
        (hhan w hwm).differentiableAt,
      show (fun z => ∏ u ∈ Z, (z - u) ^ m u) = ∏ u ∈ Z, (fun z => (z - u) ^ m u) from
        funext fun z => by rw [Finset.prod_apply],
      logDeriv_prod (s := Z) (f := fun u z => (z - u) ^ m u) hsub (fun u _ => by fun_prop)]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [logDeriv_fun_pow (by fun_prop), logDeriv_apply, deriv_sub_const, deriv_id'']
    ring
  have hshift : logDeriv f w = logDeriv zetaE s := by
    rw [logDeriv_apply, logDeriv_apply, hfw]
    simp only [hf, deriv_comp_const_add, hsw]
  have hterm : ∑ u ∈ Z, (m u : ℂ) / (s - (s0 + u)) = ∑ u ∈ Z, (m u : ℂ) / (w - u) :=
    Finset.sum_congr rfl fun u _ => by rw [hw, sub_sub]
  rw [← hshift, hdec, hterm, add_sub_cancel_left]
  refine hlogh.trans ?_
  have : 0 ≤ C1 * L := by positivity
  nlinarith

end CoffeySmith
