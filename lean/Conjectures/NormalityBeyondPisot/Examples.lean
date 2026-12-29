import Conjectures.NormalityBeyondPisot.ErgodicComponents
import Conjectures.NormalityBeyondPisot.SelfSimilar
import Conjectures.BugeaudCantorSelfNormal
import Conjectures.PisotRajchmanNormality.Homogeneous

/-!
# The Cantor probability in base three halves, and other examples

The Cantor probability satisfies the hypotheses of both general theorems. The file also contains
the reading of equidistribution as frequencies in intervals, the case of an integer base, the
difference between the greedy orbit of `4/5` in base `3/2` and the fractional parts, and the point
mass at zero, which shows that positive entropy cannot be omitted.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory Real
open PisotRajchmanNormality
open BugeaudCantorSelfNormal (shift measurable_shift map_shift pre codeLaw_pre code code_eq_pt code_split code_mem psum
  cantorLaw cantorLaw_cantorSet weights_half cantor_maps cantor_injective ae_code_notMem ssLaw measurable_code)
open scoped ENNReal

namespace NormalityBeyondPisot

/-! ### Arithmetic -/

lemma irrational_log_three_div : Irrational (log 3 / log (3 / 2)) := by
  rintro ⟨q, hq⟩
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h32 : 0 < log (3 / 2) := log_pos (by norm_num)
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have hq0 : 0 < q := by
    have : (0 : ℝ) < q := by rw [hq]; positivity
    exact_mod_cast this
  -- `3 ^ d = (3 / 2) ^ n` for the numerator `n` and the denominator `d`
  obtain ⟨n, hn⟩ : ∃ n : ℕ, q.num = n := ⟨q.num.toNat, (Int.toNat_of_nonneg (Rat.num_nonneg.2 hq0.le)).symm⟩
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have h4 : (q.den : ℝ) * log 3 = n * log (3 / 2) := by
    have h5 : (q : ℝ) = n / q.den := by
      rw [Rat.cast_def, hn]; norm_cast
    rw [h5, eq_div_iff h32.ne'] at hq
    field_simp at hq
    linarith
  rw [← log_pow, ← log_pow] at h4
  have h6 : (3 : ℝ) ^ q.den = (3 / 2) ^ n := log_injOn_pos (by simp) (mem_Ioi.2 (by positivity)) h4
  rw [div_pow, eq_div_iff (by positivity)] at h6
  have h7 : 3 ^ q.den * 2 ^ n = 3 ^ n := by exact_mod_cast h6
  have hn0 : n ≠ 0 := fun h => by
    rw [h] at hn; exact (Rat.num_pos.2 hq0).ne' (by simpa using hn)
  have h8 : 2 ∣ 3 ^ n := h7 ▸ Dvd.dvd.mul_left (dvd_pow_self 2 hn0) _
  exact absurd (Nat.prime_two.dvd_of_dvd_pow h8) (by norm_num)

/-! ### The Cantor probability as a self-similar measure -/

lemma cantorLaw_eq : cantorLaw = (codeLaw fun _ : Fin 2 => (1 / 2 : ℝ)).map (pt (fun _ => 1 / 3) ![0, 2 / 3]) := by
  rw [cantorLaw, ssLaw, code_eq_pt]

lemma cantorLaw_selfSimilar : IsSelfSimilar cantorLaw (fun _ : Fin 2 => 1 / 2) (fun _ => 1 / 3) ![0, 2 / 3] := by
  rw [cantorLaw_eq]
  exact isSelfSimilar_map_pt _ weights_half (fun _ => by norm_num) fun _ => by
    rw [abs_of_pos (by norm_num)]; norm_num

lemma ae_cantor_code_ne (x : ℝ) : ∀ᵐ z ∂(codeLaw fun _ : Fin 2 => (1 / 2 : ℝ)), code (1 / 3) ![0, 2 / 3] z ≠ x := by
  filter_upwards [ae_code_notMem (r := 1 / 3) weights_half (by norm_num) (by norm_num) le_rfl cantor_injective
    (countable_singleton x)] with z hz
  exact hz

instance : NullSingletonClass cantorLaw := ⟨fun x => by
  rw [cantorLaw, ssLaw, Measure.map_apply (measurable_code _ _) (measurableSet_singleton x)]
  exact measure_eq_zero_iff_ae_notMem.2 (ae_cantor_code_ne x)⟩

/-- **The Cantor probability in base `3/2`.** For independent fair choices between the ternary
digits `0` and `2` the greedy orbit in base `3/2` is almost surely distributed as the Rényi–Parry
probability, also after a `C¹` change of coordinates. -/
theorem cantor_three_halves {f : ℝ ≃ ℝ} (hf : ContDiff ℝ 1 f) (hf' : ContDiff ℝ 1 f.symm) :
    ∀ᵐ x ∂cantorLaw, Equidistributes (fun k => (greedy (3 / 2))^[k] (f x)) (parry (3 / 2)) := by
  refine self_similar_equidistribution (by norm_num) cantorLaw_selfSimilar ⟨0, ?_⟩ hf hf'
  have e : log |(1 / 3 : ℝ)| / log (3 / 2) = -(log 3 / log (3 / 2)) := by
    rw [log_abs, one_div, log_inv, neg_div]
  rw [e]
  exact irrational_log_three_div.neg

lemma fin_two_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

/-! ### The Cantor probability as a source of positive entropy -/

lemma cantor_code_step (z : Code 2) : code (1 / 3) ![0, 2 / 3] z
    = (![0, 2 / 3] : Fin 2 → ℝ) (z 0) + 1 / 3 * code (1 / 3) ![0, 2 / 3] (shift 1 z) := by
  rw [code_split (by norm_num) (by norm_num) _ z 1]
  simp [psum, pre]

/-- The ternary map is the shift on the codes. -/
lemma ae_cantor_orbit : ∀ᵐ z ∂(codeLaw fun _ : Fin 2 => (1 / 2 : ℝ)), ∀ i : ℕ,
    (greedy 3)^[i] (code (1 / 3) ![0, 2 / 3] z) = code (1 / 3) ![0, 2 / 3] (shift i z) := by
  have h1 : ∀ᵐ z ∂(codeLaw fun _ : Fin 2 => (1 / 2 : ℝ)), ∀ i : ℕ, code (1 / 3) ![0, 2 / 3] (shift i z) ≠ 1 :=
    ae_all_iff.2 fun i => (measurePreserving_shift weights_half i).quasiMeasurePreserving.ae (ae_cantor_code_ne 1)
  filter_upwards [h1] with z hz i
  induction i with
  | zero =>
    have : shift 0 z = z := by ext1 k; simp [shift]
    rw [this]; rfl
  | succ i ih =>
    have e : shift (i + 1) z = shift 1 (shift i z) := by ext1 k; simp only [shift, add_assoc]
    rw [Function.iterate_succ_apply', ih, e, cantor_code_step (shift i z), greedy_eq_fract]
    have h2 := code_mem (r := 1 / 3) (by norm_num) (by norm_num) _ cantor_maps (shift 1 (shift i z))
    have h3 : code (1 / 3) ![0, 2 / 3] (shift 1 (shift i z)) < 1 := lt_of_le_of_ne h2.2 (e ▸ hz (i + 1))
    set y := code (1 / 3) ![0, 2 / 3] (shift 1 (shift i z)) with hy
    rcases fin_two_cases (shift i z 0) with h | h
    · have e2 : 3 * ((![0, 2 / 3] : Fin 2 → ℝ) (shift i z 0) + 1 / 3 * y) = y := by rw [h]; simp
      rw [e2]; exact Int.fract_eq_self.2 ⟨h2.1, h3⟩
    · have e2 : 3 * ((![0, 2 / 3] : Fin 2 → ℝ) (shift i z 0) + 1 / 3 * y) = y + (2 : ℕ) := by
        rw [h]; simp; ring
      rw [e2, Int.fract_add_natCast]; exact Int.fract_eq_self.2 ⟨h2.1, h3⟩

lemma cantorLaw_unit : cantorLaw (Ico (0 : ℝ) 1)ᶜ = 0 := by
  change ∀ᵐ x ∂cantorLaw, x ∈ Ico (0 : ℝ) 1
  rw [cantorLaw, ssLaw]
  refine (ae_map_iff (measurable_code _ _).aemeasurable measurableSet_Ico).2 ?_
  filter_upwards [ae_cantor_code_ne 1] with z hz
  have h := code_mem (r := 1 / 3) (by norm_num) (by norm_num) _ cantor_maps z
  exact ⟨h.1, lt_of_le_of_ne h.2 hz⟩

/-- The Cantor probability is ergodic for the ternary map. -/
theorem cantorLaw_ergodic : Ergodic (greedy 3) cantorLaw := by
  have hP := weights_half.isProbabilityMeasure_code
  have hc : Measurable (code (1 / 3) ![0, 2 / 3]) := measurable_code _ _
  have hstep : (fun z => greedy 3 (code (1 / 3) ![0, 2 / 3] z))
      =ᵐ[codeLaw fun _ : Fin 2 => (1 / 2 : ℝ)] fun z => code (1 / 3) ![0, 2 / 3] (shift 1 z) := by
    filter_upwards [ae_cantor_orbit] with z hz
    exact hz 1
  have hmp : MeasurePreserving (greedy 3) cantorLaw cantorLaw := by
    refine ⟨measurable_greedy 3, ?_⟩
    rw [cantorLaw, ssLaw, Measure.map_map (measurable_greedy 3) hc]
    refine (Measure.map_congr hstep).trans ?_
    have h1 := Measure.map_map (μ := codeLaw fun _ : Fin 2 => (1 / 2 : ℝ)) hc (measurable_shift 1)
    rw [map_shift weights_half] at h1
    exact h1.symm
  refine Ergodic.of_preimage_eq hmp fun A hA hinv => ?_
  -- the coded set is invariant under the shift
  set g : Code 2 → ℂ := fun z => A.indicator (fun _ => 1) (code (1 / 3) ![0, 2 / 3] z) with hg
  have hgm : Measurable g := (measurable_const.indicator hA).comp hc
  have h1 := (cocycle_rigidity weights_half (c := fun _ => 1) (fun _ => by simp) hgm (C := 1) (fun z => by
    simp only [hg, indicator]; split_ifs <;> simp) (by
      filter_upwards [hstep] with z hz
      simp only [hg, one_mul]
      rw [← hz]
      have h2 : greedy 3 (code (1 / 3) ![0, 2 / 3] z) ∈ A ↔ code (1 / 3) ![0, 2 / 3] z ∈ A := by
        rw [← mem_preimage, hinv]
      by_cases h3 : code (1 / 3) ![0, 2 / 3] z ∈ A
      · rw [indicator_of_mem h3, indicator_of_mem (h2.2 h3)]
      · rw [indicator_of_notMem h3, indicator_of_notMem fun h => h3 (h2.1 h)])).1
  obtain ⟨a, ha⟩ := h1
  refine eventuallyConst_pred.2 ?_
  rw [cantorLaw, ssLaw]
  by_cases h : a = 1
  · left
    refine (ae_map_iff hc.aemeasurable hA).2 ?_
    filter_upwards [ha] with z hz
    by_contra hn
    simp only [hg] at hz
    rw [indicator_of_notMem hn, h] at hz
    exact zero_ne_one hz
  · right
    refine (ae_map_iff hc.aemeasurable hA.compl).2 ?_
    filter_upwards [ha] with z hz hn
    simp only [hg] at hz
    rw [indicator_of_mem hn] at hz
    exact h hz.symm

/-- The Cantor probability has entropy at least `log 2` for the ternary map. -/
theorem cantorLaw_entropy : ENNReal.ofReal (log 2) ≤ ksEntropy (greedy 3) cantorLaw := by
  have hP := weights_half.isProbabilityMeasure_code
  have hQ := cantorLaw_cantorSet.1
  have hc : Measurable (code (1 / 3) ![0, 2 / 3]) := measurable_code _ _
  set E : ℝ → Fin 2 := fun x => if x < 1 / 2 then 0 else 1 with hE
  have hEm : Measurable E := Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hE0 : ∀ z, E (code (1 / 3) ![0, 2 / 3] z) = z 0 := fun z => by
    have h2 := code_mem (r := 1 / 3) (by norm_num) (by norm_num) _ cantor_maps (shift 1 z)
    rw [cantor_code_step z]
    simp only [hE]
    rcases fin_two_cases (z 0) with h | h
    · rw [h]
      refine ite_eq_left ?_
      simp only [Matrix.cons_val_zero, zero_add]; linarith [h2.2]
    · rw [h]
      refine ite_eq_right ?_
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith [h2.1]
  have hH : ∀ n : ℕ, H cantorLaw ⊥ (block (greedy 3) E n) = n * log 2 := by
    intro n
    have hbm : Measurable (block (greedy 3) E n) := measurable_block (measurable_greedy 3) hEm n
    have h1 : ∀ w : Fin n → Fin 2, cantorLaw.real (block (greedy 3) E n ⁻¹' {w}) = (1 / 2) ^ n := by
      intro w
      have h2 : cantorLaw (block (greedy 3) E n ⁻¹' {w}) = codeLaw (fun _ : Fin 2 => (1 / 2 : ℝ)) {z | pre n z = w} := by
        rw [cantorLaw, ssLaw, Measure.map_apply hc (hbm (measurableSet_singleton w))]
        refine measure_congr ?_
        filter_upwards [ae_cantor_orbit] with z hz
        refine propext ?_
        have h3 : block (greedy 3) E n (code (1 / 3) ![0, 2 / 3] z) = pre n z := by
          ext1 i; rw [block, hz, hE0]; rfl
        change block (greedy 3) E n (code (1 / 3) ![0, 2 / 3] z) = w ↔ pre n z = w
        rw [h3]
      rw [measureReal_def, h2, codeLaw_pre weights_half, ENNReal.toReal_ofReal (by positivity)]
      simp
    rw [H]
    simp only [cp_bot (hbm (measurableSet_singleton _)), h1, integral_const, probReal_univ, one_smul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    rw [negMulLog, log_pow, one_div, log_inv]
    push_cast
    have : ((2 : ℝ) ^ n) * (2⁻¹) ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination (n * log 2) * this
  refine le_trans ?_ (le_iSup₂_of_le 2 E (le_iSup_of_le hEm le_rfl))
  refine le_iInf fun n => ?_
  rw [hH, mul_div_cancel_left₀ _ (by positivity)]

/-- The Cantor probability in base `3/2`, from the theorem on sources of positive entropy. -/
theorem cantor_three_halves_of_entropy {f : ℝ ≃ ℝ} (hf : ContDiff ℝ 1 f) (hf' : ContDiff ℝ 1 f.symm) :
    ∀ᵐ x ∂cantorLaw, Equidistributes (fun k => (greedy (3 / 2))^[k] (f x)) (parry (3 / 2)) := by
  have hQ := cantorLaw_cantorSet.1
  exact host_equidistribution (a := 3) (by norm_num) (by norm_num) irrational_log_three_div cantorLaw_unit
    cantorLaw_ergodic ((ENNReal.ofReal_pos.2 (log_pos (by norm_num))).trans_le cantorLaw_entropy) hf hf'

/-! ### Remarks -/

/-- Equidistribution gives the frequency of every interval. -/
theorem frequency_of_equidistributes {b : ℝ} (hb : 1 < b) {x : ℕ → ℝ} (h : Equidistributes x (parry b)) (u v : ℝ) :
    Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter fun k => x k ∈ Ico u v).card : ℝ) / N) atTop
      (𝓝 ((parry b).real (Ico u v))) := by
  classical
  have hP := isProbabilityMeasure_parry hb
  have hac : parry b ≪ volume := (parry_absolutelyContinuous).trans Measure.restrict_le_self.absolutelyContinuous
  have h0 : parry b {u, v} = 0 := hac (((countable_singleton v).insert u).measure_zero _)
  have h1 := h.tendsto_of_ae_continuousAt (F := (Ico u v).indicator 1) (measurable_one.indicator measurableSet_Ico) (by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy
      refine continuousOn_const.continuousAt_indicator fun hf => hy ?_
      by_cases huv : u < v
      · rwa [frontier_Ico huv] at hf
      · rw [Ico_eq_empty huv, frontier_empty] at hf; exact absurd hf (notMem_empty _)) (C := 1) fun y => by
        by_cases hy : y ∈ Ico u v <;> simp [hy]
  rw [integral_indicator_one measurableSet_Ico] at h1
  refine h1.congr fun N => ?_
  simp only [PisotRajchmanNormality.avg, indicator_apply, Pi.one_apply, Finset.sum_boole, smul_eq_mul]
  rw [div_eq_inv_mul]

/-- For an integer base the Rényi–Parry probability is Lebesgue measure. -/
theorem parry_natCast (n : ℕ) : parry n = volume.restrict (Ico (0 : ℝ) 1) := by
  have h1 : ∀ j : ℕ, (greedy (n : ℝ))^[j + 1] 1 = 0 := fun j => by
    induction j with
    | zero => simp [greedy]
    | succ j ih => rw [Function.iterate_succ_apply', ih]; simp [greedy]
  have h2 : parryDensity (n : ℝ) = (Ico (0 : ℝ) 1).indicator 1 := by
    ext1 x
    rw [parryDensity, tsum_eq_single 0]
    · simp
    · intro j hj
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [Nat.succ_eq_add_one, h1, Ico_self, indicator_empty]; simp
  have h3 : ∫ y in Icc (0 : ℝ) 1, parryDensity n y = 1 := by
    rw [h2, integral_indicator_one measurableSet_Ico, measureReal_restrict_apply measurableSet_Ico,
      inter_eq_left.2 Ico_subset_Icc_self, Real.volume_real_Ico_of_le zero_le_one, sub_zero]
  rw [parry]
  simp only [h3, div_one]
  have h4 : (fun x => ENNReal.ofReal (parryDensity n x)) = (Ico (0 : ℝ) 1).indicator 1 := by
    ext1 x; rw [h2]; by_cases hx : x ∈ Ico (0 : ℝ) 1 <;> simp [hx]
  rw [h4, withDensity_indicator_one measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
    inter_eq_left.2 Ico_subset_Icc_self]

/-- In base `3/2` the second iterate of `4/5` is `3/10`, while the fractional part of
`(3/2)² · 4/5` is `4/5`. -/
theorem greedy_ne_fract : (greedy (3 / 2))^[2] (4 / 5) = 3 / 10 ∧ Int.fract ((3 / 2 : ℝ) ^ 2 * (4 / 5)) = 4 / 5 := by
  have h1 : greedy (3 / 2) (4 / 5) = 1 / 5 := by
    have : ⌊(3 / 2 : ℝ) * (4 / 5)⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
    rw [greedy, this]; norm_num
  have h2 : greedy (3 / 2) (1 / 5) = 3 / 10 := by
    have : ⌊(3 / 2 : ℝ) * (1 / 5)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
    rw [greedy, this]; norm_num
  refine ⟨by rw [Function.iterate_succ_apply, Function.iterate_one, h1, h2], ?_⟩
  have : ⌊(3 / 2 : ℝ) ^ 2 * (4 / 5)⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
  rw [Int.fract, this]; norm_num

/-- **Positive entropy cannot be omitted.** The point mass at zero is ergodic for every greedy map,
and the orbit of zero is not distributed as the Rényi–Parry probability. -/
theorem dirac_zero_counterexample (a : ℝ) {b : ℝ} (hb : 1 < b) :
    Ergodic (greedy a) (Measure.dirac 0) ∧
      ¬ ∀ᵐ x ∂(Measure.dirac (0 : ℝ)), Equidistributes (fun k => (greedy b)^[k] x) (parry b) := by
  have h0 : ∀ c : ℝ, greedy c 0 = 0 := fun c => by simp [greedy]
  have hP := isProbabilityMeasure_parry hb
  have hmp : MeasurePreserving (greedy a) (Measure.dirac 0) (Measure.dirac 0) :=
    ⟨measurable_greedy a, by rw [Measure.map_dirac' (measurable_greedy a), h0]⟩
  refine ⟨Ergodic.of_preimage_eq hmp fun A hA _ => ?_, fun h => ?_⟩
  · refine eventuallyConst_pred.2 ?_
    by_cases h : (0 : ℝ) ∈ A
    · exact Or.inl ((ae_dirac_iff hA).2 h)
    · exact Or.inr ((ae_dirac_iff hA.compl).2 h)
  · have hac : parry b ≪ volume := (parry_absolutelyContinuous).trans Measure.restrict_le_self.absolutelyContinuous
    have hinv : MeasurePreserving (greedy b) (Measure.dirac 0) (Measure.dirac 0) :=
      ⟨measurable_greedy b, by rw [Measure.map_dirac' (measurable_greedy b), h0]⟩
    have h3 := eq_parry_of_equidistributes hb hinv h
    have h4 : parry b {0} = 0 := hac (by simp)
    rw [← h3, Measure.dirac_apply' _ (measurableSet_singleton _)] at h4
    simp at h4

end NormalityBeyondPisot
