import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Independence.Basic
import Conjectures.DiscriminantsAndCapacity.Consequences

/-!
# The capacity defined by the logarithmic energy

The logarithmic capacity of `E` is the supremum of `exp (∬ log |z - w| dμ dμ)` over the
probability measures `μ` on `E`. We prove that it agrees with the transfinite diameter `capacity`
for compact sets (Fekete and Szegő).
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction

namespace DiscriminantsAndCapacity

noncomputable section

/-- The logarithmic capacity: the supremum of `exp (∬ log ‖z - w‖ dμ dμ)` over the probability
measures `μ` with `μ Eᶜ = 0` and finite logarithmic energy, and `0` if there is no such measure.
Finite energy means that the diagonal is a null set of `μ × μ` and the kernel is integrable. The
condition on the diagonal is needed because `Real.log 0 = 0`. -/
def logCapacity (E : Set ℂ) : ℝ :=
  sSup {x : ℝ | ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧
    (μ.prod μ) {p | p.1 = p.2} = 0 ∧
    Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) (μ.prod μ) ∧
    x = Real.exp (∫ p, Real.log ‖p.1 - p.2‖ ∂(μ.prod μ))}

lemma log_pairProduct {n : ℕ} {w : Fin n → ℂ} (hw : ∀ i j, i ≠ j → w i ≠ w j) :
    Real.log (pairProduct w) = ∑ i, ∑ j ∈ univ.erase i, Real.log ‖w i - w j‖ := by
  have h : ∀ i, ∀ j ∈ univ.erase i, ‖w i - w j‖ ≠ 0 := fun i j hj =>
    norm_ne_zero_iff.2 (sub_ne_zero.2 (hw i j (Finset.ne_of_mem_erase hj).symm))
  unfold pairProduct
  rw [Real.log_prod fun i _ => Finset.prod_ne_zero_iff.2 (h i)]
  exact Finset.sum_congr rfl fun i _ => Real.log_prod (h i)

/-- The energy of a measure is bounded by the diameters `d_n`: integrate `log ∏ |w_i - w_j|` over
the product measure. -/
lemma exp_energy_le {E : Set ℂ} (hE : IsCompact E) (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hμ : μ Eᶜ = 0) (hd : (μ.prod μ) {p | p.1 = p.2} = 0)
    (hi : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) (μ.prod μ)) {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (∫ p, Real.log ‖p.1 - p.2‖ ∂(μ.prod μ)) ≤ diameter E n := by
  set P : Measure (Fin n → ℂ) := Measure.pi fun _ => μ with hP
  have hmp : ∀ i j : Fin n, i ≠ j →
      MeasurePreserving (fun w : Fin n → ℂ => (w i, w j)) P (μ.prod μ) := by
    intro i j hij
    refine ⟨by fun_prop, ?_⟩
    have h1 : iIndepFun (fun (i : Fin n) (w : Fin n → ℂ) => w i) P :=
      iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).1
      (h1.indepFun hij)
    rw [h2, (measurePreserving_eval (fun _ => μ) i).map_eq,
      (measurePreserving_eval (fun _ => μ) j).map_eq]
  have hae1 : ∀ᵐ w ∂P, ∀ i, w i ∈ E := by
    refine ae_all_iff.2 fun i => ?_
    have : ∀ᵐ z ∂μ, z ∈ E := hμ
    exact (measurePreserving_eval (fun _ => μ) i).quasiMeasurePreserving.ae this
  have hae2 : ∀ᵐ w ∂P, ∀ i j, i ≠ j → w i ≠ w j := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun w h => absurd hij h
    · have h : ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2 := by
        rw [ae_iff]; simpa using hd
      filter_upwards [(hmp i j hij).quasiMeasurePreserving.ae h] with w hw _ using hw
  obtain ⟨w₀, hw₀E, hw₀⟩ := (hae1.and hae2).exists
  have hpos : 0 < discriminant E n :=
    (pairProduct_pos fun i j h => not_imp_not.1 (hw₀ i j) h).trans_le (pairProduct_le hE _ hw₀E)
  have hint : ∀ i, ∀ j ∈ univ.erase i,
      Integrable (fun w : Fin n → ℂ => Real.log ‖w i - w j‖) P := fun i j hj =>
    (hmp i j (Finset.ne_of_mem_erase hj).symm).integrable_comp_of_integrable hi
  have hval : ∀ i, ∀ j ∈ univ.erase i, ∫ w, Real.log ‖w i - w j‖ ∂P =
      ∫ p, Real.log ‖p.1 - p.2‖ ∂(μ.prod μ) := by
    intro i j hj
    have h := hmp i j (Finset.ne_of_mem_erase hj).symm
    rw [← h.map_eq, integral_map h.measurable.aemeasurable
      (by rw [h.map_eq]; exact hi.aestronglyMeasurable)]
  set I := ∫ p, Real.log ‖p.1 - p.2‖ ∂(μ.prod μ) with hI
  have hsum : ∫ w, ∑ i, ∑ j ∈ univ.erase i, Real.log ‖w i - w j‖ ∂P =
      ((n * (n - 1) : ℕ) : ℝ) * I := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ (hint i)]
    rw [Finset.sum_congr rfl fun i _ => (integral_finsetSum _ (hint i)).trans
      (Finset.sum_congr rfl (hval i))]
    simp [Finset.card_erase_of_mem, mul_assoc]
  have hle : ((n * (n - 1) : ℕ) : ℝ) * I ≤ Real.log (discriminant E n) := by
    rw [← hsum]
    have h1 : ∫ _w, Real.log (discriminant E n) ∂P = Real.log (discriminant E n) := by simp
    rw [← h1]
    refine integral_mono_ae (integrable_finsetSum _ fun i _ => integrable_finsetSum _ (hint i))
      (integrable_const _) ?_
    filter_upwards [hae1, hae2] with w h1 h2
    rw [← log_pairProduct h2]
    exact Real.log_le_log (pairProduct_pos fun i j h => not_imp_not.1 (h2 i j) h)
      (pairProduct_le hE w h1)
  have h0 : n * (n - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  refine le_of_pow_le_pow_left₀ h0 (diameter_nonneg E n) ?_
  rw [diameter_pow E hn, ← Real.exp_nat_mul]
  exact (Real.exp_le_exp.2 hle).trans (Real.exp_log hpos).le

/-- The kernel `log |z - w|`, truncated from above at `log D` and from below at `log ε`. -/
def kernel (D ε : ℝ) (p : ℂ × ℂ) : ℝ := Real.log (max (min ‖p.1 - p.2‖ D) ε)

lemma continuous_kernel (D : ℝ) {ε : ℝ} (hε : 0 < ε) : Continuous (kernel D ε) := by
  unfold kernel
  exact Continuous.log (by fun_prop) fun p => (hε.trans_le (le_max_right _ _)).ne'

lemma le_kernel (D : ℝ) {ε : ℝ} (hε : 0 < ε) (p : ℂ × ℂ) : Real.log ε ≤ kernel D ε p :=
  Real.log_le_log hε (le_max_right _ _)

lemma kernel_le {D ε : ℝ} (hε : 0 < ε) (hεD : ε ≤ D) (p : ℂ × ℂ) :
    kernel D ε p ≤ Real.log D :=
  Real.log_le_log (hε.trans_le (le_max_right _ _)) (max_le (min_le_right _ _) hεD)

/-- The truncated kernel as a bounded continuous function. -/
def kernelBCF (D : ℝ) {ε : ℝ} (hε : 0 < ε) (hεD : ε ≤ D) : ℂ × ℂ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (kernel D ε) (continuous_kernel D hε)
    (max |Real.log ε| |Real.log D|)
    fun p => abs_le_max_abs_abs (le_kernel D hε p) (kernel_le hε hεD p)

/-- The uniform probability measure on the points `w 0, …, w n`. -/
def uniformMeasure {n : ℕ} (w : Fin (n + 1) → ℂ) : Measure ℂ :=
  ((n + 1 : ℕ) : ENNReal)⁻¹ • ∑ i, Measure.dirac (w i)

instance {n : ℕ} (w : Fin (n + 1) → ℂ) : IsProbabilityMeasure (uniformMeasure w) := by
  constructor
  simp only [uniformMeasure, Measure.smul_apply, Measure.finsetSum_apply, measure_univ, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)

lemma integral_uniformMeasure {n : ℕ} (w : Fin (n + 1) → ℂ) (g : ℂ → ℝ) :
    ∫ z, g z ∂(uniformMeasure w) = ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i, g (w i) := by
  rw [uniformMeasure, integral_smul_measure, integral_finsetSum_measure fun i _ =>
    integrable_dirac (by simp), ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  simp

/-- The truncated energy of the uniform measure on Fekete points. -/
lemma le_integral_uniformMeasure {E : Set ℂ} {n : ℕ} (hn : 1 ≤ n) (hκ : 0 < capacity E)
    {w : Fin (n + 1) → ℂ} (hw : pairProduct w = discriminant E (n + 1)) (hwE : ∀ i, w i ∈ E)
    {D ε : ℝ} (hε : 0 < ε) (hεD : ε ≤ D) (hD : ∀ x ∈ E, ∀ y ∈ E, ‖x - y‖ ≤ D) :
    ((n + 1 : ℕ) : ℝ)⁻¹ * Real.log ε + (1 - ((n + 1 : ℕ) : ℝ)⁻¹) * Real.log (capacity E) ≤
      ∫ p, kernel D ε p ∂((uniformMeasure w).prod (uniformMeasure w)) := by
  have hΔ : 0 < pairProduct w := by
    rw [hw]
    exact (by positivity : 0 < capacity E ^ ((n + 1) * (n + 1 - 1))).trans_le
      (capacity_pow_le E (by omega))
  have hne : ∀ i j, i ≠ j → w i ≠ w j := by
    intro i j hij h
    refine hΔ.ne' (Finset.prod_eq_zero (mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hij.symm, mem_univ j⟩) ?_))
    rw [h, sub_self, norm_zero]
  have hlog : (((n + 1) * n : ℕ) : ℝ) * Real.log (capacity E) ≤ Real.log (pairProduct w) := by
    rw [← Real.log_pow, hw]
    exact Real.log_le_log (by positivity) (capacity_pow_le E (n := n + 1) (by omega))
  rw [log_pairProduct hne] at hlog
  have hsum : (n + 1 : ℕ) * Real.log ε + (((n + 1) * n : ℕ) : ℝ) * Real.log (capacity E) ≤
      ∑ i, ∑ j, kernel D ε (w i, w j) := by
    calc _ ≤ ∑ _i : Fin (n + 1), Real.log ε +
          ∑ i, ∑ j ∈ univ.erase i, Real.log ‖w i - w j‖ := by
          refine add_le_add (le_of_eq (by simp)) hlog
      _ = ∑ i, (Real.log ε + ∑ j ∈ univ.erase i, Real.log ‖w i - w j‖) :=
          Finset.sum_add_distrib.symm
      _ ≤ _ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.add_sum_erase _ _ (mem_univ i)]
          refine add_le_add (le_kernel D hε _) (Finset.sum_le_sum fun j hj => ?_)
          refine Real.log_le_log (norm_pos_iff.2 (sub_ne_zero.2
            (hne i j (Finset.ne_of_mem_erase hj).symm))) ?_
          rw [min_eq_left (hD _ (hwE i) _ (hwE j))]
          exact le_max_left _ _
  rw [integral_prod (kernel D ε) ((kernelBCF D hε hεD).integrable _)]
  simp only [integral_uniformMeasure]
  rw [← Finset.mul_sum]
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hN.le))
    (inv_nonneg.2 hN.le)
  refine le_trans (le_of_eq ?_) h
  push_cast
  field_simp
  ring

/-- If the capacity is positive, there is a probability measure on `E` whose truncated energies
are all at least `log (capacity E)`. It is a weak limit of the uniform measures on Fekete
points. -/
lemma exists_limit_measure {E : Set ℂ} (hE : IsCompact E) (hκ : 0 < capacity E) {D : ℝ}
    (hD : ∀ x ∈ E, ∀ y ∈ E, ‖x - y‖ ≤ D) :
    ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ D →
      Real.log (capacity E) ≤ ∫ p, kernel D ε p ∂(μ.prod μ) := by
  have hne : E.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    subst h
    have h1 := capacity_pow_le (∅ : Set ℂ) (n := 2) le_rfl
    have h2 : discriminant (∅ : Set ℂ) 2 ≤ 0 :=
      discriminant_le le_rfl fun w hw => absurd (hw 0) (by simp)
    exact absurd (h1.trans h2) (not_le.2 (by positivity))
  choose w hwE hw using fun n : ℕ => exists_pairProduct_eq hE hne (n + 1)
  let ν : ℕ → ProbabilityMeasure ℂ := fun n => ⟨uniformMeasure (w n), inferInstance⟩
  have hK : IsCompact {μ : ProbabilityMeasure ℂ | ∀ _n : ℕ, μ Eᶜ ≤ 0} :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le (u := fun _ => 0)
      (K := fun _ => E) tendsto_const_nhds (fun _ => hE) (Or.inl inferInstance)
  have hνE : ∀ n, ν n ∈ {μ : ProbabilityMeasure ℂ | ∀ _n : ℕ, μ Eᶜ ≤ 0} := by
    intro n _
    refine le_of_eq ((ProbabilityMeasure.null_iff_toMeasure_null _ _).2 ?_)
    change uniformMeasure (w n) Eᶜ = 0
    simp [uniformMeasure, hE.isClosed.measurableSet.compl, hwE]
  obtain ⟨μ, hμE, hμ⟩ := hK.ultrafilter_le_nhds' ((hyperfilter ℕ).map ν)
    (Filter.mem_map.2 (Filter.univ_mem' hνE))
  have hμ' : Tendsto ν (hyperfilter ℕ) (𝓝 μ) := hμ
  refine ⟨μ, inferInstance, (ProbabilityMeasure.null_iff_toMeasure_null _ _).1
    (le_antisymm (hμE 0) zero_le), fun ε hε hεD => ?_⟩
  have hprod : Tendsto (fun n => (ν n).prod (ν n)) (hyperfilter ℕ) (𝓝 (μ.prod μ)) :=
    (ProbabilityMeasure.continuous_prod.tendsto (μ, μ)).comp (hμ'.prodMk_nhds hμ')
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hprod (kernelBCF D hε hεD)
  have h2 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ * Real.log ε +
      (1 - ((n + 1 : ℕ) : ℝ)⁻¹) * Real.log (capacity E)) (hyperfilter ℕ)
      (𝓝 (0 * Real.log ε + (1 - 0) * Real.log (capacity E))) := by
    have h3 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact ((h3.mul_const _).add ((h3.const_sub 1).mul_const _)).mono_left Nat.hyperfilter_le_atTop
  rw [zero_mul, zero_add, sub_zero, one_mul] at h2
  refine le_of_tendsto_of_tendsto h2 h1 (Nat.hyperfilter_le_atTop ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact le_integral_uniformMeasure hn hκ (hw n) (hwE n) hε hεD hD

/-- **Fekete and Szegő.** For a compact set the logarithmic capacity, defined by the energy, is
the transfinite diameter `capacity E`. -/
theorem logCapacity_eq {E : Set ℂ} (hE : IsCompact E) : logCapacity E = capacity E := by
  apply le_antisymm
  · refine Real.sSup_le ?_ (capacity_nonneg E)
    rintro x ⟨μ, hμ, hμE, hd, hi, rfl⟩
    refine le_csInf ⟨_, 2, le_rfl, rfl⟩ ?_
    rintro y ⟨n, hn, rfl⟩
    exact exp_energy_le hE μ hμE hd hi hn
  rcases (capacity_nonneg E).eq_or_lt with h0 | hκ
  · rw [← h0]
    refine Real.sSup_nonneg ?_
    rintro x ⟨μ, -, -, -, -, rfl⟩
    exact (Real.exp_pos _).le
  obtain ⟨D, hD1, hD⟩ : ∃ D : ℝ, 1 ≤ D ∧ ∀ x ∈ E, ∀ y ∈ E, ‖x - y‖ ≤ D := by
    obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hE.isBounded
    refine ⟨max 1 D, le_max_left _ _, fun x hx y hy => ?_⟩
    rw [← dist_eq_norm]
    exact (hD hx hy).trans (le_max_right _ _)
  obtain ⟨μ, hμ, hμE, hlow⟩ := exists_limit_measure hE hκ hD
  set f : ℂ × ℂ → ℝ := fun p => Real.log ‖p.1 - p.2‖ with hf
  let ε : ℕ → ℝ := fun j => Real.exp (-j)
  have hε : ∀ j, 0 < ε j := fun j => Real.exp_pos _
  have hε1 : ∀ j, ε j ≤ 1 := fun j => Real.exp_le_one_iff.2 (by simp)
  have hεD : ∀ j, ε j ≤ D := fun j => (hε1 j).trans hD1
  let g : ℕ → ℂ × ℂ → ℝ := fun j => kernel D (ε j)
  have hgi : ∀ j, Integrable (g j) (μ.prod μ) := fun j =>
    (kernelBCF D (hε j) (hεD j)).integrable _
  have hD0 : 0 ≤ Real.log D := Real.log_nonneg hD1
  set c := Real.log D - Real.log (capacity E) with hc
  have hbound : ∀ j, ∫⁻ p, ENNReal.ofReal (Real.log D - g j p) ∂(μ.prod μ) ≤ ENNReal.ofReal c := by
    intro j
    have hi : Integrable (fun p => Real.log D - g j p) (μ.prod μ) :=
      (integrable_const _).sub (hgi j)
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun p => sub_nonneg.2 (kernel_le (hε j) (hεD j) p)),
      integral_sub (integrable_const _) (hgi j)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hlow (ε j) (hε j) (hεD j)
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  have hdm : MeasurableSet {p : ℂ × ℂ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  -- the diagonal is a null set
  have hdiag : (μ.prod μ) {p | p.1 = p.2} = 0 := by
    have h1 : ∀ j : ℕ, (j : ENNReal) * (μ.prod μ) {p | p.1 = p.2} ≤ ENNReal.ofReal c := by
      intro j
      refine le_trans ?_ (hbound j)
      rw [← setLIntegral_const]
      refine (setLIntegral_mono' hdm fun p hp => ?_).trans (setLIntegral_le_lintegral _ _)
      have hp' : p.1 = p.2 := hp
      have : g j p = -j := by
        simp only [g, kernel, hp', sub_self, norm_zero]
        rw [min_eq_left (by linarith), max_eq_right (hε j).le, Real.log_exp]
      rw [this, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    by_contra hne
    have h2 : Tendsto (fun j : ℕ => (j : ENNReal) * (μ.prod μ) {p | p.1 = p.2}) atTop
        (𝓝 (⊤ * (μ.prod μ) {p | p.1 = p.2})) :=
      ENNReal.Tendsto.mul_const ENNReal.tendsto_nat_nhds_top (Or.inl ENNReal.top_ne_zero)
    rw [ENNReal.top_mul hne] at h2
    exact absurd (le_of_tendsto' h2 h1) (not_le.2 ENNReal.ofReal_lt_top)
  have haeE : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ E ∧ p.2 ∈ E := by
    have h : ∀ᵐ z ∂μ, z ∈ E := hμE
    exact (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)
  have hae : ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2 := by
    rw [ae_iff]; simpa using hdiag
  have hgf : ∀ᵐ p ∂(μ.prod μ), 0 < ‖p.1 - p.2‖ ∧ ‖p.1 - p.2‖ ≤ D := by
    filter_upwards [haeE, hae] with p h1 h2
    exact ⟨norm_pos_iff.2 (sub_ne_zero.2 h2), hD _ h1.1 _ h1.2⟩
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hlim : ∀ᵐ p ∂(μ.prod μ), Tendsto (fun j => g j p) atTop (𝓝 (f p)) := by
    filter_upwards [hgf] with p hp
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hε0.eventually_le_const hp.1] with j hj
    simp only [f, g, kernel]
    rw [min_eq_left hp.2, max_eq_left hj]
  have hfm : Measurable f := by
    simp only [hf]; fun_prop
  have hfD : ∀ᵐ p ∂(μ.prod μ), 0 ≤ Real.log D - f p := by
    filter_upwards [hgf] with p hp
    exact sub_nonneg.2 (Real.log_le_log hp.1 hp.2)
  have hfi : Integrable f (μ.prod μ) := by
    have h1 : Integrable (fun p => Real.log D - f p) (μ.prod μ) := by
      refine ⟨(measurable_const.sub hfm).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hfD]
      calc _ = ∫⁻ p, liminf (fun j => ENNReal.ofReal (Real.log D - g j p)) atTop ∂(μ.prod μ) := by
            refine lintegral_congr_ae ?_
            filter_upwards [hlim] with p hp
            exact ((ENNReal.continuous_ofReal.tendsto _).comp (hp.const_sub _)).liminf_eq.symm
        _ ≤ liminf (fun j => ∫⁻ p, ENNReal.ofReal (Real.log D - g j p) ∂(μ.prod μ)) atTop :=
            lintegral_liminf_le fun j => ENNReal.measurable_ofReal.comp
              (measurable_const.sub (continuous_kernel D (hε j)).measurable)
        _ ≤ ENNReal.ofReal c := by
            refine (liminf_le_liminf (Filter.Eventually.of_forall hbound)).trans (by simp)
        _ < ⊤ := ENNReal.ofReal_lt_top
    exact ((integrable_const (Real.log D)).sub h1).congr
      (Filter.Eventually.of_forall fun p => sub_sub_cancel _ _)
  have hI : Real.log (capacity E) ≤ ∫ p, f p ∂(μ.prod μ) := by
    have h1 : Tendsto (fun j => ∫ p, g j p ∂(μ.prod μ)) atTop (𝓝 (∫ p, f p ∂(μ.prod μ))) := by
      refine tendsto_integral_of_dominated_convergence (fun p => |f p| + Real.log D)
        (fun j => (hgi j).aestronglyMeasurable) (hfi.abs.add (integrable_const _)) (fun j => ?_)
        hlim
      filter_upwards [hgf] with p hp
      have h2 : f p ≤ g j p := by
        simp only [f, g, kernel]
        rw [min_eq_left hp.2]
        exact Real.log_le_log hp.1 (le_max_left _ _)
      have h3 : g j p ≤ Real.log D := kernel_le (hε j) (hεD j) p
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [neg_abs_le (f p), abs_nonneg (f p)]
    exact ge_of_tendsto' h1 fun j => hlow (ε j) (hε j) (hεD j)
  calc capacity E = Real.exp (Real.log (capacity E)) := (Real.exp_log hκ).symm
    _ ≤ Real.exp (∫ p, f p ∂(μ.prod μ)) := Real.exp_le_exp.2 hI
    _ ≤ logCapacity E := by
      refine le_csSup ⟨diameter E 2, ?_⟩ ⟨μ, hμ, hμE, hdiag, hfi, rfl⟩
      rintro x ⟨μ', hμ', h1, h2, h3, rfl⟩
      exact exp_energy_le hE μ' h1 h2 h3 le_rfl

end

end DiscriminantsAndCapacity
