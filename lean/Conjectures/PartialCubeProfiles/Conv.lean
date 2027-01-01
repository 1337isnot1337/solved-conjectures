import Conjectures.PartialCubeProfiles.Win

/-! # Convergence of the statistics of profiles -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ}

lemma WG.const_mul {h : Eu d → ℝ} {G : Eu d → Eu d} (H : WG h G) (c : ℝ) : WG (fun x => c * h x) fun x => c • G x := by
  intro i φ hφ hc
  have := H i φ hφ hc
  have e1 : ∀ x, c * h x * pd i φ x = c * (h x * pd i φ x) := fun x => by ring
  have e2 : ∀ x, (c • G x) i * φ x = c * (G x i * φ x) := fun x => by simp [mul_assoc]
  simp only [e1, e2, integral_const_mul, this, mul_neg]

lemma Hom.const_mul {h : Eu d → ℝ} {D : ℝ} (H : Hom h D) (c : ℝ) : Hom (fun x => c * h x) (c ^ 2 * D) := by
  obtain ⟨h1, G, h2, h3, h4⟩ := H
  refine ⟨h1.const_mul c, fun x => c • G x, h2.const_smul c, h3.const_mul c, ?_⟩
  have e : ∀ x, ‖c • G x‖ ^ 2 = c ^ 2 * ‖G x‖ ^ 2 := fun x => by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [e, integral_const_mul]
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

lemma Prof.const_mul {h : Eu d → ℝ} {D : ℝ} {b : ℝ≥0∞} (H : Prof h D b) {c : ℝ} (hc : 0 ≤ c) :
    Prof (fun x => c * h x) (c ^ 2 * D) (ENNReal.ofReal (c ^ 2) * b) := by
  refine ⟨H.meas.const_mul c, fun x => mul_nonneg hc (H.nonneg x), H.hom.const_mul c, ?_⟩
  have e : ∀ x, ENNReal.ofReal ((c * h x) ^ 2) = ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (h x ^ 2) := fun x => by
    rw [mul_pow, ENNReal.ofReal_mul (by positivity)]
  simp only [e]
  rw [lintegral_const_mul _ (H.meas.pow_const 2).ennreal_ofReal]
  exact mul_le_mul_right H.mass _

/-- For profiles of bounded energy the countable occupation tests control all statistics. -/
theorem prof_tendsto [NeZero d] (hd : 3 ≤ d) {ι : Type*} {L : Filter ι} {u : ι → Eu d → ℝ} {h : Eu d → ℝ} {D D' : ℝ}
    (hu : ∀ᶠ i in L, Prof (u i) D ∞) (hh : Hom h D')
    (ht : ∀ j, Tendsto (fun i => ∫ x, te d j x * u i x ^ 2) L (𝓝 (∫ x, te d j x * h x ^ 2))) :
    Tendsto (fun i => prof (u i)) L (𝓝 (prof h)) := by
  classical
  have hd0 := d_pos (d := d)
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun g hg => ?_
  obtain ⟨i₀, hi₀⟩ := (hu.filter_mono hg).exists
  have hD : 0 ≤ D := hi₀.hom.nonneg
  let v : ι → Eu d → ℝ := fun i => if Prof (u i) D ∞ then u i else u i₀
  have hv : ∀ i, Prof (v i) (2 * d * (D / (2 * d))) ∞ := fun i => by
    rw [show 2 * d * (D / (2 * d)) = D by field_simp]
    simp only [v]; split_ifs with h'
    · exact h'
    · exact hi₀
  have hvu : ∀ᶠ i in g, v i = u i := (hu.filter_mono hg).mono fun i hi => by simp only [v, hi, ite_true]
  obtain ⟨h', hp, hl⟩ := prof_limit hd g (A := D / (2 * d)) hv (fun c hc => Eventually.of_forall fun _ => le_of_lt hc) (by positivity)
    (b := ∞) fun c hc => absurd hc not_top_lt
  have hl' : Tendsto (fun i => prof (u i)) g (𝓝 (prof h')) := hl.congr' (hvu.mono fun i hi => by simp only [hi])
  have e : prof h' = prof h := prof_congr (sq_ext hd hp.hom hh fun j =>
    tendsto_nhds_unique (tendsto_pi_nhds.1 hl' (none, tj d j)) ((ht j).mono_left hg))
  rw [← e]; exact hl'

/-- The statistics depend continuously on the amplitude at one. -/
lemma prof_amp [NeZero d] (hd : 3 ≤ d) {h : Eu d → ℝ} {D : ℝ} {b : ℝ≥0∞} (hp : Prof h D b) :
    Tendsto (fun c : ℝ => prof fun x => c * h x) (𝓝 1) (𝓝 (prof h)) := by
  refine prof_tendsto hd (D := 4 * D) ?_ hp.hom fun j => ?_
  · filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)] with c hc
    exact (hp.const_mul hc.1.le).mono (mul_le_mul_of_nonneg_right (by nlinarith [hc.1, hc.2]) hp.hom.nonneg) le_top
  · have e : ∀ c : ℝ, ∫ x, te d j x * (c * h x) ^ 2 = c ^ 2 * ∫ x, te d j x * h x ^ 2 := fun c => by
      rw [← integral_const_mul]; congr 1; funext x; ring
    simp only [e]
    have : Tendsto (fun c : ℝ => c ^ 2 * ∫ x, te d j x * h x ^ 2) (𝓝 1) (𝓝 (1 ^ 2 * ∫ x, te d j x * h x ^ 2)) :=
      (Continuous.tendsto (by fun_prop) 1)
    simpa using this

/-! ### The scale -/

/-- The scale `(log n)^(1/(d-2))`. -/
noncomputable def rad (d n : ℕ) : ℝ := scl d (Real.log n)

lemma log_nat_tendsto : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma rad_tendsto (hd : 3 ≤ d) : Tendsto (rad d) atTop atTop := (scl_tendsto hd).comp log_nat_tendsto

lemma log2_tendsto : Tendsto (Nat.log 2) atTop atTop :=
  tendsto_atTop.2 fun b => by
    filter_upwards [eventually_ge_atTop (2 ^ b)] with n hn
    exact Nat.le_log_of_pow_le one_lt_two hn

lemma rad_ratio (hd : 3 ≤ d) : Tendsto (fun n => rad d n / dy d (Nat.log 2 n)) atTop (𝓝 1) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : Tendsto (fun n : ℕ => Real.log n / (Nat.log 2 n * Real.log 2)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ => 1 + 1 / (Nat.log 2 n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp log2_tendsto))
    rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [log2_tendsto.eventually_gt_atTop 0, eventually_gt_atTop 0] with n h3 h4
      have h5 : (0 : ℝ) < Nat.log 2 n := by exact_mod_cast h3
      rw [le_div_iff₀ (by positivity), one_mul, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 h4.ne')
    · filter_upwards [log2_tendsto.eventually_gt_atTop 0, eventually_gt_atTop 0] with n h3 h4
      have h5 : (0 : ℝ) < Nat.log 2 n := by exact_mod_cast h3
      rw [div_le_iff₀ (by positivity)]
      have h6 : Real.log n ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by exact_mod_cast h4) (by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two n).le)
      refine h6.trans (le_of_eq ?_)
      push_cast; field_simp
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : Tendsto (fun n : ℕ => (Real.log n / (Nat.log 2 n * Real.log 2)) ^ (1 / ((d : ℝ) - 2))) atTop (𝓝 (1 ^ (1 / ((d : ℝ) - 2)))) :=
    h1.rpow_const (Or.inl one_ne_zero)
  rw [Real.one_rpow] at h2
  refine h2.congr fun n => ?_
  rw [rad, dy, scl, scl, Real.div_rpow (Real.log_natCast_nonneg n) (by positivity)]

end PartialCubeProfiles
