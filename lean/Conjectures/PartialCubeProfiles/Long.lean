import Conjectures.PartialCubeProfiles.Appr
import Conjectures.PartialCubeProfiles.Ext
import Conjectures.PartialCubeProfiles.Fixed

/-! # The lower bound at a fixed centre, for all later horizons -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal RealInnerProductSpace

namespace PartialCubeProfiles

variable {d : ℕ}

/-- Uniform continuity under small dilations. -/
lemma dil_close {g : Eu d → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ l : ℝ in 𝓝 1, ∀ y, |g (l • y) - g y| ≤ δ := by
  obtain ⟨R₀, hR₀⟩ := hc.isCompact.isBounded.subset_ball 0
  set R := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hg0 : ∀ y, R ≤ ‖y‖ → g y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h => by
    have := hR₀ h; rw [mem_ball_zero_iff] at this; linarith [le_max_left R₀ 1]
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuous_iff.1 (hc.uniformContinuous_of_continuous hg) δ hδ
  filter_upwards [Metric.ball_mem_nhds (1 : ℝ) (show 0 < min (η / (2 * R)) (1 / 2) by positivity)] with l hl y
  rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at hl
  by_cases hy : ‖y‖ ≤ 2 * R
  · have := hu (a := l • y) (b := y) (by
      rw [dist_eq_norm, show l • y - y = (l - 1) • y by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
      calc _ ≤ |l - 1| * (2 * R) := mul_le_mul_of_nonneg_left hy (abs_nonneg _)
        _ < η / (2 * R) * (2 * R) := mul_lt_mul_of_pos_right hl.1 (by positivity)
        _ = η := div_mul_cancel₀ _ (by positivity))
    rw [Real.dist_eq] at this; exact this.le
  · push Not at hy
    have h1 := (abs_lt.1 hl.2).1
    rw [hg0 y (by linarith), hg0 (l • y), sub_zero, abs_zero]
    · exact hδ.le
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]; nlinarith

lemma occT_split (r : ℝ) (x : Site d) (ω : Steps d) (N M : ℕ) (φ : Eu d → ℝ) :
    occT r x ω (N + M) φ = occT r x ω N φ + occT r (x + pos ω N) (shift N ω) M φ := by
  simp only [occT, Finset.sum_range_add, add_div, pos_add, add_assoc]

lemma occT_bdd {r : ℝ} (hr : 0 < r) (x : Site d) (ω : Steps d) (N : ℕ) {φ : Eu d → ℝ} {K m : ℝ} (hK : ∀ y, |φ y| ≤ K)
    (hN : (N : ℝ) ≤ m * r ^ d) : |occT r x ω N φ| ≤ K * m := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  rw [occT, abs_div, abs_of_pos (pow_pos hr d), div_le_iff₀ (by positivity)]
  calc _ ≤ ∑ _k ∈ Finset.range N, K := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => hK _)
    _ = N * K := by simp
    _ ≤ m * r ^ d * K := mul_le_mul_of_nonneg_right hN hK0
    _ = _ := by ring

/-- Little occupation of a ball from any start, for all horizons. -/
lemma quiet [NeZero d] (hd : 3 ≤ d) {H η : ℝ} (hH : 1 ≤ H) (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in atTop, ∀ x : Site d,
    Pr {ω | ∃ M : ℕ, η < occT r x ω M (indicator (Metric.ball 0 H) 1)} ≤ 2 * Real.exp (-(c * r ^ (d - 2))) := by
  have hg : (0 : ℝ) < gC := by norm_num [gC]
  refine ⟨η / (gC * H ^ 2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 20000, eventually_ge_atTop (d : ℝ)] with r h1 h2 x
  have := growth_prob hd h1 h2 x 0 (A := η / (gC * H ^ 2)) (by positivity) hH
  rwa [show gC * (η / (gC * H ^ 2)) * H ^ 2 = η by field_simp] at this

lemma quiet_meas [NeZero d] (r : ℝ) (x : Site d) (φ : Eu d → ℝ) (η : ℝ) : MeasurableSet {ω : Steps d | ∃ M : ℕ, η < occT r x ω M φ} := by
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun M => ((dep_occT r x M φ).comp fun t => η < t).measurableSet

namespace TD

variable (T : TD d)

/-- **The lower bound for a tilt at real scales**, with one event for all later horizons. -/
theorem long [NeZero d] (hd : 3 ≤ d) (Φ : Finset (Eu d → ℝ)) (hΦ : ∀ φ ∈ Φ, Continuous φ ∧ HasCompactSupport φ)
    {ε ξ τ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ) (hτ : T.m < τ) : ∀ᶠ r : ℝ in atTop,
      Real.exp (-((T.E / (2 * d) + ξ) * r ^ (d - 2))) ≤
        Pr {ω | ∀ M : ℕ, τ * r ^ d ≤ M + 1 → ∀ φ ∈ Φ, |occT r 0 ω M φ - ∫ x, φ x * T.u x ^ 2| ≤ ε} := by
  classical
  have hm := T.m_pos
  -- common bounds of the tests
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 < K ∧ ∀ φ ∈ Φ, ∀ x, |φ x| ≤ K := by
    have : ∀ φ : Eu d → ℝ, ∃ K, φ ∈ Φ → 0 ≤ K ∧ ∀ x, |φ x| ≤ K := fun φ => by
      by_cases h : φ ∈ Φ
      · obtain ⟨K, h0, h1⟩ := bdd_of_supp (hΦ φ h).1 (hΦ φ h).2; exact ⟨K, fun _ => ⟨h0, h1⟩⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose K hK using this
    refine ⟨(∑ φ ∈ Φ, |K φ|) + 1, by positivity, fun φ hφ x => ?_⟩
    have := Finset.single_le_sum (f := fun φ => |K φ|) (fun _ _ => abs_nonneg _) hφ
    linarith [(hK φ hφ).2 x, le_abs_self (K φ)]
  obtain ⟨H, hH, hHs⟩ : ∃ H : ℝ, 1 ≤ H ∧ ∀ φ ∈ Φ, tsupport φ ⊆ Metric.ball 0 H := by
    have : ∀ φ : Eu d → ℝ, ∃ R : ℝ, φ ∈ Φ → tsupport φ ⊆ Metric.ball 0 R := fun φ => by
      by_cases h : φ ∈ Φ
      · obtain ⟨R, h1⟩ := (hΦ φ h).2.isCompact.isBounded.subset_ball 0; exact ⟨R, fun _ => h1⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose R hR using this
    refine ⟨(∑ φ ∈ Φ, |R φ|) + 1, by linarith [Finset.sum_nonneg fun φ (_ : φ ∈ Φ) => abs_nonneg (R φ)], fun φ hφ => (hR φ hφ).trans (Metric.ball_subset_ball ?_)⟩
    have := Finset.single_le_sum (f := fun φ => |R φ|) (fun _ _ => abs_nonneg _) hφ
    linarith [le_abs_self (R φ)]
  obtain ⟨c, hc, hq⟩ := quiet (d := d) hd hH (show 0 < ε / (4 * K) by positivity)
  have hpow : Tendsto (fun r : ℝ => r ^ (d - 2)) atTop atTop := tendsto_pow_atTop (by omega)
  have hk : Tendsto (fun r : ℝ => ⌈r⌉₊) atTop atTop := tendsto_nat_ceil_atTop
  have hl : Tendsto (fun r : ℝ => (⌈r⌉₊ : ℝ) / r) atTop (𝓝 1) := by simpa using tendsto_nat_ceil_div_atTop (R := ℝ)
  have hlm : ∀ᶠ r : ℝ in atTop, |((⌈r⌉₊ : ℝ) / r) ^ d - 1| ≤ ε / (4 * (K * T.m)) := by
    have := Metric.tendsto_nhds.1 (hl.pow d) (ε / (4 * (K * T.m))) (by positivity)
    filter_upwards [this] with r hr
    rw [one_pow, Real.dist_eq] at hr; exact hr.le
  have hN : ∀ᶠ r : ℝ in atTop, T.m * (⌈r⌉₊ : ℝ) ^ d ≤ τ * r ^ d - 1 := by
    have h1 : Tendsto (fun r : ℝ => T.m * ((⌈r⌉₊ : ℝ) / r) ^ d + 1 / r ^ d) atTop (𝓝 (T.m * 1 ^ d + 0)) :=
      ((hl.pow d).const_mul _).add (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega)))
    rw [one_pow, mul_one, add_zero] at h1
    filter_upwards [h1.eventually_lt_const hτ, eventually_gt_atTop 0] with r h2 h3
    have h4 := mul_lt_mul_of_pos_right h2 (pow_pos h3 d)
    have h5 : (T.m * ((⌈r⌉₊ : ℝ) / r) ^ d + 1 / r ^ d) * r ^ d = T.m * (⌈r⌉₊ : ℝ) ^ d + 1 := by rw [div_pow]; field_simp
    rw [h5] at h4; linarith
  have hs : ∀ᶠ r : ℝ in atTop, (T.E / (2 * d) + ξ / 2) * (⌈r⌉₊ : ℝ) ^ (d - 2) + Real.log 2 ≤ (T.E / (2 * d) + ξ) * r ^ (d - 2) := by
    have h1 : Tendsto (fun r : ℝ => (T.E / (2 * d) + ξ / 2) * ((⌈r⌉₊ : ℝ) / r) ^ (d - 2) + Real.log 2 / r ^ (d - 2)) atTop
        (𝓝 ((T.E / (2 * d) + ξ / 2) * 1 ^ (d - 2) + 0)) :=
      ((hl.pow (d - 2)).const_mul _).add (tendsto_const_nhds.div_atTop hpow)
    rw [one_pow, mul_one, add_zero] at h1
    filter_upwards [h1.eventually_lt_const (show _ < T.E / (2 * d) + ξ by linarith), eventually_gt_atTop 0] with r h2 h3
    have h4 := mul_lt_mul_of_pos_right h2 (pow_pos h3 (d - 2))
    refine (le_of_eq ?_).trans h4.le
    rw [div_pow]; field_simp
  have hquiet : ∀ᶠ r : ℝ in atTop, 2 * Real.exp (-(c * r ^ (d - 2))) ≤ 1 / 2 := by
    have := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hpow.const_mul_atTop hc))).const_mul 2
    rw [mul_zero] at this
    exact this.eventually_le_const (by norm_num)
  filter_upwards [hk.eventually (T.core hd Φ hΦ (show 0 < ε / 4 by positivity) (half_pos hξ)), hq, hlm, hN, hs, hquiet,
    hl.eventually ((Finset.eventually_all Φ).2 fun φ hφ => dil_close (hΦ φ hφ).1 (hΦ φ hφ).2 (show 0 < ε / (8 * T.m) by positivity)),
    hl.eventually_lt_const (show (1 : ℝ) < 2 by norm_num), eventually_gt_atTop 0,
    (hl.pow d).eventually_lt_const (show (1 : ℝ) ^ d < 2 by norm_num)] with r h1 h2 h3 h4 h5 h6 h7 h8 hr h9
  set k := ⌈r⌉₊ with hkdef
  have hk0 : (0 : ℝ) < k := hr.trans_le (Nat.le_ceil r)
  set N := T.N k
  have hNk := T.N_le k
  let A : Set (Steps d) := {ω | ∀ φ ∈ Φ, |occT k 0 ω N φ - ∫ x, φ x * T.u x ^ 2| ≤ ε / 4}
  let B : Site d → Set (Steps d) := fun x => {ω | ∃ M : ℕ, ε / (4 * K) < occT r x ω M (indicator (Metric.ball 0 H) 1)}
  have dA : Dep N (· ∈ A) := fun ω ω' H => by
    have : ∀ φ, occT k 0 ω N φ = occT k 0 ω' N φ := fun φ => dep_occT (k : ℝ) 0 N φ ω ω' H
    simp only [A, mem_ofPred_eq, this]
  have mA : MeasurableSet A := dA.measurableSet
  have mB : ∀ x, MeasurableSet (B x) := fun x => quiet_meas r x _ _
  let E : Set (Steps d) := {ω | ω ∈ A ∧ shift N ω ∉ B (pos ω N)}
  have mE : MeasurableSet E := by
    have : {ω : Steps d | shift N ω ∉ B (pos ω N)} = ⋃ x : Site d, {ω | pos ω N = x} ∩ (shift N ⁻¹' (B x)ᶜ) := by
      ext ω; simp
    have hS : MeasurableSet {ω : Steps d | shift N ω ∉ B (pos ω N)} := by
      rw [this]
      exact MeasurableSet.iUnion fun x => (((dep_pos (k := N) le_rfl).comp fun y => y = x).measurableSet).inter (measurable_shift N (mB x).compl)
    exact mA.inter hS
  have hE : 1 / 2 * Pr A ≤ Pr E := by
    rw [Pr_splice mE N, Pr_eq_integral mA, ← integral_const_mul]
    refine integral_mono ((integrable_const _).indicator mA |>.const_mul _) ?_ fun ω => ?_
    · have hdE : Dep (d := d) N fun ω => Pr {ω' | splice N ω ω' ∈ E} := fun ω ω' H => by
        have : ∀ ω'', splice N ω ω'' = splice N ω' ω'' := fun ω'' => by
          funext i; simp only [splice]; split_ifs with h
          · exact H i h
          · rfl
        simp only [this]
      exact hdE.integrable
    · beta_reduce
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω, mul_one]
        have e : {ω' : Steps d | splice N ω ω' ∈ E} = (B (pos ω N))ᶜ := by
          ext ω'
          have : (splice N ω ω' ∈ A) = (ω ∈ A) := dA.splice ω ω'
          simp only [E, mem_ofPred_eq, shift_splice, pos_splice_le le_rfl, mem_compl_iff]
          rw [this]; exact ⟨fun h => h.2, fun h => ⟨hω, h⟩⟩
        rw [e, Pr_compl (mB _)]
        have := (h2 (pos ω N)).trans h6
        change Pr (B (pos ω N)) ≤ _ at this
        linarith
      · rw [indicator_of_notMem hω, mul_zero]; exact Pr_nonneg _
  have hsub : E ⊆ {ω | ∀ M : ℕ, τ * r ^ d ≤ M + 1 → ∀ φ ∈ Φ, |occT r 0 ω M φ - ∫ x, φ x * T.u x ^ 2| ≤ ε} := by
    rintro ω ⟨hA, hB⟩ M hM φ hφ
    have hNM : N ≤ M := by
      have : (N : ℝ) ≤ M := by linarith
      exact_mod_cast this
    obtain ⟨M', rfl⟩ := Nat.exists_eq_add_of_le hNM
    have a1 := hA φ hφ
    have a2 : occT r (0 + pos ω N) (shift N ω) M' (indicator (Metric.ball 0 H) 1) ≤ ε / (4 * K) := by
      rw [zero_add]
      by_contra hcon
      exact hB ⟨M', not_le.1 hcon⟩
    have a3 : |occT r (0 + pos ω N) (shift N ω) M' φ| ≤ ε / 4 := by
      have e1 : ∀ y, |φ y| ≤ K * indicator (Metric.ball (0 : Eu d) H) 1 y := fun y => by
        by_cases hy : y ∈ Metric.ball (0 : Eu d) H
        · rw [indicator_of_mem hy, Pi.one_apply, mul_one]; exact hK φ hφ y
        · rw [indicator_of_notMem hy, mul_zero, image_eq_zero_of_notMem_tsupport fun h => hy (hHs φ hφ h), abs_zero]
      have e2 := occT_mono hr (0 + pos ω N) (shift N ω) M' fun y => (abs_le.1 (e1 y)).2
      have e3 := occT_mono hr (0 + pos ω N) (shift N ω) M' fun y => neg_le_of_abs_le (e1 y)
      have e4 : occT r (0 + pos ω N) (shift N ω) M' (fun y => -(K * indicator (Metric.ball (0 : Eu d) H) 1 y)) =
          -(K * occT r (0 + pos ω N) (shift N ω) M' (indicator (Metric.ball (0 : Eu d) H) 1)) := by
        rw [← occT_mul]; simp only [occT, Finset.sum_neg_distrib, neg_div]
      rw [e4] at e3
      rw [occT_mul] at e2
      have e5 := mul_le_mul_of_nonneg_left a2 hK0.le
      have e6 : K * (ε / (4 * K)) = ε / 4 := by field_simp
      rw [abs_le]; constructor <;> linarith
    have a4 : |occT r 0 ω N φ - occT k 0 ω N φ| ≤ ε / 2 := by
      set l := (k : ℝ) / r
      have hl0 : 0 < l := by positivity
      rw [occT_scale hr hk0]
      have e1 : occT k 0 ω N (fun y => φ (l • y)) = occT k 0 ω N φ + occT k 0 ω N fun y => φ (l • y) - φ y := by
        rw [← occT_add]; congr 1; funext y; ring
      have e2 := occT_bdd hk0 0 ω N (hK φ hφ) hNk
      have e3 := occT_bdd hk0 0 ω N (h7 φ hφ) hNk
      have e4 : ε / (8 * T.m) * T.m = ε / 8 := by field_simp
      rw [e4] at e3
      rw [e1, show l ^ d * (occT k 0 ω N φ + occT k 0 ω N fun y => φ (l • y) - φ y) - occT k 0 ω N φ =
        (l ^ d - 1) * occT k 0 ω N φ + l ^ d * occT k 0 ω N fun y => φ (l • y) - φ y by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hl0 d)]
      have e5 := mul_le_mul h3 e2 (abs_nonneg _) (by positivity)
      have e6 : ε / (4 * (K * T.m)) * (K * T.m) = ε / 4 := by field_simp
      rw [e6] at e5
      have e7 := mul_le_mul h9.le e3 (abs_nonneg _) (by norm_num)
      linarith
    rw [occT_split]
    have : occT r 0 ω N φ + occT r (0 + pos ω N) (shift N ω) M' φ - ∫ x, φ x * T.u x ^ 2 =
      (occT r 0 ω N φ - occT k 0 ω N φ) + (occT k 0 ω N φ - ∫ x, φ x * T.u x ^ 2) + occT r (0 + pos ω N) (shift N ω) M' φ := by ring
    rw [this]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add a4 a1)) a3).trans (by linarith))
  refine le_trans ?_ (hE.trans (Pr_mono hsub))
  have h10 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  refine le_trans ?_ h10
  rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

end TD

/-- Close occupation tests and finitely many constraints force the statistics. -/
lemma force_occ [NeZero d] (hd : 3 ≤ d) {q : ℝ} (hq : 0 ≤ q) {h : Eu d → ℝ} {D : ℝ} (hh : Hom h D) {O : Set (Stat d)} (hO : IsOpen O)
    (hsub : prof h ∈ O) : ∃ (n : ℕ) (P : ℕ → ℝ → Site d → Steps d → ℕ → Prop), (∀ j, ∃ q' > q, Good q' (P j)) ∧
      ∀ r : ℝ, (n : ℝ) ≤ r → ∀ x ω (N : ℕ), (∀ j ≤ n, P j r x ω N) →
        (∀ j ≤ n, |occT r x ω N (te d j) - ∫ y, te d j y * h y ^ 2| ≤ 1 / ((n : ℝ) + 1)) → gam0 r x ω N ∈ O := by
  obtain ⟨F, hFc, hF, hlim⟩ := family hd hq
  have hT : Good (d := d) (q + 1) fun _ _ _ _ => True :=
    ⟨fun _ _ _ => dep_const _ _, ⟨0, le_rfl, Eventually.of_forall fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩,
      0, le_rfl, Eventually.of_forall fun _ _ => by simp [Pr]⟩
  obtain ⟨P, hPr⟩ := (hFc.insert fun _ _ _ _ => True).exists_eq_range (insert_nonempty _ _)
  have hPF : ∀ j, P j = (fun _ _ _ _ => True) ∨ P j ∈ F := fun j => by
    have : P j ∈ insert (fun _ _ _ _ => True) F := hPr ▸ ⟨j, rfl⟩
    exact this
  by_contra hcon
  push Not at hcon
  choose r hr x ω N hP hE hgam using fun n => hcon n P fun j => (hPF j).elim (fun h => ⟨q + 1, by simp, h ▸ hT⟩) (hF _)
  obtain ⟨h', hp, h1, h2⟩ := hlim ℕ (hyperfilter ℕ) r x ω N ∞
    (tendsto_atTop_mono hr tendsto_natCast_atTop_atTop |>.mono_left Nat.hyperfilter_le_atTop)
    (by
      intro Q hQ
      obtain ⟨j, rfl⟩ : Q ∈ range P := hPr ▸ mem_insert_of_mem _ hQ
      exact Nat.hyperfilter_le_atTop ((eventually_ge_atTop j).mono fun n hn => hP n j hn))
    fun c hc => absurd hc not_top_lt
  have h3 : Tendsto (fun n => gam0 (r n) (x n) (ω n) (N n)) (hyperfilter ℕ) (𝓝 (prof h')) := gam0_tendsto h1 h2
  have h4 : prof h' = prof h := prof_congr (sq_ext hd hp.hom hh fun j => by
    refine tendsto_nhds_unique (h1 _ (te_spec j).1 (te_spec j).2) ?_
    refine Tendsto.mono_left ?_ Nat.hyperfilter_le_atTop
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ tendsto_one_div_add_atTop_nhds_zero_nat)
    filter_upwards [eventually_ge_atTop j] with n hn
    rw [Real.dist_eq]; exact hE n j hn)
  rw [h4] at h3
  obtain ⟨n, hn⟩ := (h3.eventually (hO.mem_nhds hsub)).exists
  exact hgam n hn

/-- **The lower bound at a fixed centre.** The probability that the statistics lie in a given neighbourhood of a profile
of cost at most `a` at all horizons after a deterministic time `τ r^d` with `τ` below the allowed mass. -/
theorem fixed_lower [NeZero d] (hd : 3 ≤ d) {a : ℝ} {b : ℝ≥0∞} (hb : 0 < b) {h : Eu d → ℝ} (hp : Prof h (2 * d * a) b)
    {O : Set (Stat d)} (hO : IsOpen O) (hsub : prof h ∈ O) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ τ : ℝ, 0 < τ ∧ ENNReal.ofReal τ < b ∧ ∀ᶠ r : ℝ in atTop, Real.exp (-((a + ξ) * r ^ (d - 2))) ≤
      Pr {ω | ∀ M : ℕ, τ * r ^ d ≤ M + 1 → gam0 r 0 ω M ∈ O} := by
  classical
  have hd0 := d_pos (d := d)
  have ha : 0 ≤ a := by
    have := hp.hom.nonneg; by_contra hcon; push Not at hcon; nlinarith
  obtain ⟨n, P, hP, hf⟩ := force_occ hd (q := a + ξ) (by positivity) hp.hom hO hsub
  let Φ := (Finset.range (n + 1)).image (te d)
  have hΦ : ∀ φ ∈ Φ, Continuous φ ∧ HasCompactSupport φ := fun φ hφ => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hφ; exact te_spec j
  set ε := 1 / (2 * ((n : ℝ) + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨T, t1, t2, t3⟩ := approx hd hp hb Φ hΦ hε0 (show 0 < d * ξ / 2 by positivity)
  obtain ⟨τ, h1, h2⟩ : ∃ τ : ℝ, T.m < τ ∧ ENNReal.ofReal τ < b := by
    have : Tendsto (fun t : ℝ => ENNReal.ofReal t) (𝓝[>] T.m) (𝓝 (ENNReal.ofReal T.m)) :=
      (ENNReal.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds
    obtain ⟨τ, h1, h2⟩ := ((this.eventually_lt_const t3).and self_mem_nhdsWithin).exists
    exact ⟨τ, h2, h1⟩
  refine ⟨τ, T.m_pos.trans h1, h2, ?_⟩
  choose Q hQ hG using hP
  choose C hC hpr using fun j => (hG j).prob
  have hpow : Tendsto (fun r : ℝ => r ^ (d - 2)) atTop atTop := tendsto_pow_atTop (by omega)
  have l1 : Tendsto (fun r : ℝ => (∑ j ∈ Finset.range (n + 1), C j * Real.exp (-((Q j - (a + ξ)) * r ^ (d - 2)))) +
      Real.exp (-(ξ / 4 * r ^ (d - 2)))) atTop (𝓝 ((∑ j ∈ Finset.range (n + 1), C j * 0) + 0)) := by
    refine Tendsto.add (tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)) (Real.tendsto_exp_atBot.comp ?_)
    · exact tendsto_neg_atTop_atBot.comp (hpow.const_mul_atTop (sub_pos.2 (hQ j)))
    · exact tendsto_neg_atTop_atBot.comp (hpow.const_mul_atTop (by positivity))
  simp only [mul_zero, Finset.sum_const_zero, add_zero] at l1
  filter_upwards [T.long hd Φ hΦ hε0 (show 0 < ξ / 2 by positivity) h1, eventually_ge_atTop (n : ℝ),
    (Finset.eventually_all (Finset.range (n + 1))).2 fun j _ => hpr j, l1.eventually_le_const zero_lt_one, eventually_gt_atTop 0] with r a1 a2 a3 a4 a5
  set s := r ^ (d - 2)
  have hs : 0 < s := by positivity
  set E := {ω : Steps d | ∀ M : ℕ, τ * r ^ d ≤ M + 1 → ∀ φ ∈ Φ, |occT r 0 ω M φ - ∫ x, φ x * T.u x ^ 2| ≤ ε}
  have h3 : E ⊆ {ω | ∀ M : ℕ, τ * r ^ d ≤ M + 1 → gam0 r 0 ω M ∈ O} ∪ ⋃ j ∈ Finset.range (n + 1), {ω | ∃ N, ¬ P j r 0 ω N} := by
    intro ω hω
    by_cases hj : ∃ j ∈ Finset.range (n + 1), ∃ N, ¬ P j r 0 ω N
    · right; simpa only [mem_iUnion, mem_ofPred_eq, exists_prop] using hj
    · left
      intro M hM
      push Not at hj
      refine hf r a2 0 ω M (fun j hj' => hj j (Finset.mem_range.2 (by omega)) M) fun j hj' => ?_
      have b1 := hω M hM (te d j) (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩)
      have b2 := t1 (te d j) (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩)
      refine (abs_sub_le _ (∫ x, te d j x * T.u x ^ 2) _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
      rw [hε]; field_simp; norm_num
  have h4 := (Pr_mono h3).trans ((Pr_union _ _).trans (add_le_add_right ((Pr_biUnion _ _).trans (Finset.sum_le_sum fun j hj => a3 j hj 0)) _))
  have h5 : Real.exp (-((a + 3 * ξ / 4) * s)) ≤ Pr E := by
    refine le_trans (Real.exp_le_exp.2 ?_) a1
    have : T.E / (2 * d) ≤ a + ξ / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    have := mul_le_mul_of_nonneg_right this hs.le
    nlinarith
  have h6 : ∑ j ∈ Finset.range (n + 1), C j * Real.exp (-(Q j * s)) =
      Real.exp (-((a + ξ) * s)) * ∑ j ∈ Finset.range (n + 1), C j * Real.exp (-((Q j - (a + ξ)) * s)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have h7 : Real.exp (-((a + ξ) * s)) = Real.exp (-((a + 3 * ξ / 4) * s)) * Real.exp (-(ξ / 4 * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h6, h7] at h4
  rw [h7]
  set X := Real.exp (-((a + 3 * ξ / 4) * s))
  set e := Real.exp (-(ξ / 4 * s))
  set S := ∑ j ∈ Finset.range (n + 1), C j * Real.exp (-((Q j - (a + ξ)) * s))
  have hX : 0 < X := Real.exp_pos _
  have he : 0 < e := Real.exp_pos _
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => mul_nonneg (hC j) (Real.exp_pos _).le
  have e1 : X * e * S ≤ X * S := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hX.le (by linarith)) hS
  have e2 : X * (S + e) ≤ X := mul_le_of_le_one_right hX.le a4
  nlinarith

end PartialCubeProfiles
