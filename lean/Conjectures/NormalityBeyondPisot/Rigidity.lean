import Conjectures.PisotRajchmanNormality.SelfSim
import Conjectures.BugeaudCantorSelfNormal.SelfSimilar
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Dynamics.Ergodic.Function

/-!
# Cocycles over a Bernoulli shift

A bounded function on the code space that is multiplied by a unimodular function of the first
letter under the shift is almost surely constant, and it vanishes unless the multiplier is one at
every letter.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open PisotRajchmanNormality
open BugeaudCantorSelfNormal (shift shift_splice measurable_shift map_shift)
open scoped ENNReal

namespace NormalityBeyondPisot

variable {K : ℕ}

/-- The σ-algebra of the first `n` letters. -/
def prefixes (K : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (Code K)) where
  seq n := MeasurableSpace.comap (fun z (i : Fin n) => z i.1) inferInstance
  mono' n n' h := by
    have h1 : Measurable[MeasurableSpace.comap (fun (z : Code K) (i : Fin n') => z i.1) inferInstance]
        fun (z : Code K) (i : Fin n) => z i.1 :=
      (measurable_pi_iff.2 fun i : Fin n => measurable_pi_apply (Fin.castLE h i)).comp
        (comap_measurable (fun (z : Code K) (i : Fin n') => z i.1))
    exact h1.comap_le
  le' n := Measurable.comap_le (measurable_pi_iff.2 fun i => measurable_pi_apply _)

lemma iSup_prefixes : ⨆ n, prefixes K n = (inferInstance : MeasurableSpace (Code K)) := by
  refine le_antisymm (iSup_le fun n => (prefixes K).le n) ?_
  refine iSup_le fun i => ?_
  have h1 : Measurable[prefixes K (i + 1)] fun z : Code K => z i :=
    (measurable_pi_apply (⟨i, Nat.lt_succ_self i⟩ : Fin (i + 1))).comp
      (comap_measurable (fun (z : Code K) (j : Fin (i + 1)) => z j.1))
  exact h1.comap_le.trans (le_iSup (fun n => (prefixes K : ℕ → MeasurableSpace (Code K)) n) (i + 1))

/-- The product of the multipliers of the first `n` letters. -/
noncomputable def cocycle (c : Fin K → ℂ) (n : ℕ) (z : Code K) : ℂ := ∏ i ∈ Finset.range n, c (z i)

lemma measurable_cocycle (c : Fin K → ℂ) (n : ℕ) : Measurable[prefixes K n] (cocycle c n) := by
  have h1 : Measurable fun w : Fin n → Fin K => ∏ i : Fin n, c (w i) := measurable_of_countable _
  have e : cocycle c n = (fun w : Fin n → Fin K => ∏ i : Fin n, c (w i)) ∘ fun (z : Code K) (i : Fin n) => z i.1 := by
    ext z; simp only [cocycle, Function.comp_apply]; exact Finset.prod_range fun i => c (z i)
  rw [e]
  exact h1.comp (comap_measurable _)

lemma norm_cocycle {c : Fin K → ℂ} (hc : ∀ j, ‖c j‖ = 1) (n : ℕ) (z : Code K) : ‖cocycle c n z‖ = 1 := by
  rw [cocycle, norm_prod]; exact Finset.prod_eq_one fun i _ => hc _

variable {p : Fin K → ℝ} (hp : Weights p)
include hp

lemma measurePreserving_shift (n : ℕ) : MeasurePreserving (shift n) (codeLaw p) (codeLaw p) :=
  ⟨measurable_shift n, map_shift hp n⟩

variable {c : Fin K → ℂ} (hc : ∀ j, ‖c j‖ = 1) {g : Code K → ℂ} (hg : Measurable g) {C : ℝ}
  (hgC : ∀ z, ‖g z‖ ≤ C) (hcoc : ∀ᵐ z ∂(codeLaw p), g (shift 1 z) = c (z 0) * g z)
include hc hcoc

omit hc in
lemma iterate_cocycle (n : ℕ) : ∀ᵐ z ∂(codeLaw p), g (shift n z) = cocycle c n z * g z := by
  induction n with
  | zero =>
    refine Eventually.of_forall fun z => ?_
    have : shift 0 z = z := by ext i; simp [shift]
    rw [this]; simp [cocycle]
  | succ n ih =>
    filter_upwards [ih, (measurePreserving_shift hp n).quasiMeasurePreserving.ae hcoc] with z h1 h2
    have e : shift (n + 1) z = shift 1 (shift n z) := by
      ext i; simp only [shift]; congr 2; omega
    have e0 : shift n z 0 = z n := rfl
    rw [e, h2, h1, e0, cocycle, cocycle, Finset.prod_range_succ]; ring

include hg hgC in
/-- The conditional expectation given a prefix. -/
lemma condExp_prefix (n : ℕ) : (fun z => (starRingEnd ℂ) (cocycle c n z) * ∫ y, g y ∂(codeLaw p))
    =ᵐ[codeLaw p] (codeLaw p)[g | prefixes K n] := by
  have h1 := hp.isProbabilityMeasure_code
  have hgi : Integrable g (codeLaw p) := Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hgC)
  have hcm : Measurable[prefixes K n] fun z => (starRingEnd ℂ) (cocycle c n z) :=
    Complex.continuous_conj.measurable.comp (measurable_cocycle c n)
  have hcm' : Measurable fun z => (starRingEnd ℂ) (cocycle c n z) := hcm.mono ((prefixes K).le n) le_rfl
  have hn : ∀ z, ‖(starRingEnd ℂ) (cocycle c n z)‖ = 1 := fun z => by rw [RCLike.norm_conj, norm_cocycle hc]
  have hi : Integrable (fun z => (starRingEnd ℂ) (cocycle c n z) * ∫ y, g y ∂(codeLaw p)) (codeLaw p) :=
    Integrable.of_bound (hcm'.mul_const _).aestronglyMeasurable (‖∫ y, g y ∂(codeLaw p)‖)
      (Eventually.of_forall fun z => by rw [norm_mul, hn, one_mul])
  refine ae_eq_condExp_of_forall_setIntegral_eq ((prefixes K).le n) hgi (fun s _ _ => hi.integrableOn)
    (fun s hs _ => ?_) (hcm.mul_const _).aestronglyMeasurable
  have hs' := (prefixes K).le n _ hs
  obtain ⟨S, -, rfl⟩ := hs
  rw [← integral_indicator hs', ← integral_indicator hs']
  set A := (fun (z : Code K) (i : Fin n) => z i.1) ⁻¹' S with hA
  have hAs : ∀ z z' : Code K, splice z n z' ∈ A ↔ z ∈ A := fun z z' => by
    have : (fun i : Fin n => splice z n z' i.1) = fun i : Fin n => z i.1 := funext fun i => splice_lt i.2
    simp only [hA, mem_preimage, this]
  have hCs : ∀ z z' : Code K, cocycle c n (splice z n z') = cocycle c n z := fun z z' =>
    Finset.prod_congr rfl fun i hi => by rw [splice_lt (Finset.mem_range.1 hi)]
  -- replace the function by its value after `n` letters
  have e1 : ∫ z, A.indicator g z ∂(codeLaw p)
      = ∫ z, A.indicator (fun z => (starRingEnd ℂ) (cocycle c n z)) z * g (shift n z) ∂(codeLaw p) := by
    refine integral_congr_ae ?_
    filter_upwards [iterate_cocycle hp hcoc n] with z hz
    by_cases hzA : z ∈ A
    · rw [indicator_of_mem hzA, indicator_of_mem hzA, hz, ← mul_assoc, Complex.conj_mul', norm_cocycle hc]
      simp
    · rw [indicator_of_notMem hzA, indicator_of_notMem hzA, zero_mul]
  have hm1 : Measurable fun z => A.indicator (fun z => (starRingEnd ℂ) (cocycle c n z)) z * g (shift n z) :=
    (hcm'.indicator hs').mul (hg.comp (measurable_shift n))
  have e2 : ∫ z, A.indicator (fun z => (starRingEnd ℂ) (cocycle c n z)) z * g (shift n z) ∂(codeLaw p)
      = ∫ q, A.indicator (fun z => (starRingEnd ℂ) (cocycle c n z)) q.1 * g q.2 ∂((codeLaw p).prod (codeLaw p)) := by
    conv_lhs => rw [← map_splice hp n]
    rw [integral_map (measurable_splice n).aemeasurable hm1.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    by_cases hq : q.1 ∈ A
    · have hq' := (hAs q.1 q.2).2 hq
      simp only [indicator_of_mem hq, indicator_of_mem hq', shift_splice, hCs]
    · have hq' := fun h => hq ((hAs q.1 q.2).1 h)
      simp only [indicator_of_notMem hq, indicator_of_notMem hq', shift_splice]
  rw [e1, e2, integral_prod_mul, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [indicator]
  split_ifs <;> simp

include hg hgC in
/-- **Rigidity of cocycles.** -/
theorem cocycle_rigidity : (∃ a : ℂ, ∀ᵐ z ∂(codeLaw p), g z = a) ∧
    ((∀ᵐ z ∂(codeLaw p), g z = 0) ∨ ∀ j, c j = 1) := by
  have h1 := hp.isProbabilityMeasure_code
  have hgi : Integrable g (codeLaw p) := Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hgC)
  have hsm : ∀ {u : Code K → ℝ}, Measurable u → StronglyMeasurable[⨆ n, prefixes K n] u := fun hu => by
    rw [iSup_prefixes]; exact hu.stronglyMeasurable
  have hre := (Complex.reCLM.integrable_comp hgi).tendsto_ae_condExp (ℱ := prefixes K)
    (hsm (Complex.measurable_re.comp hg))
  have him := (Complex.imCLM.integrable_comp hgi).tendsto_ae_condExp (ℱ := prefixes K)
    (hsm (Complex.measurable_im.comp hg))
  have hall := ae_all_iff.2 fun n => condExp_prefix hp hc hg hgC hcoc n
  have hall1 := ae_all_iff.2 fun n => Complex.reCLM.comp_condExp_comm (m := prefixes K n) hgi
  have hall2 := ae_all_iff.2 fun n => Complex.imCLM.comp_condExp_comm (m := prefixes K n) hgi
  have hlim' : ∀ᵐ z ∂(codeLaw p), Tendsto (fun n => (starRingEnd ℂ) (cocycle c n z) * ∫ y, g y ∂(codeLaw p))
      atTop (𝓝 (g z)) := by
    filter_upwards [hre, him, hall, hall1, hall2] with z h2 h3 h4 h5 h6
    have h7 := ((Complex.continuous_ofReal.tendsto _).comp h2).add
      (((Complex.continuous_ofReal.tendsto _).comp h3).mul_const Complex.I)
    have e : ((Complex.reCLM (g z) : ℝ) : ℂ) + ((Complex.imCLM (g z) : ℝ) : ℂ) * Complex.I = g z :=
      Complex.re_add_im (g z)
    refine (e ▸ h7).congr fun n => ?_
    simp only [Function.comp_apply]
    have h8 := h5 n
    have h9 := h6 n
    simp only [Function.comp_apply] at h8 h9
    change (((codeLaw p)[Complex.reCLM ∘ g | prefixes K n] z : ℝ) : ℂ)
      + (((codeLaw p)[Complex.imCLM ∘ g | prefixes K n] z : ℝ) : ℂ) * Complex.I = _
    rw [← h8, ← h9, h4 n]
    exact Complex.re_add_im _
  by_cases h0 : ∫ y, g y ∂(codeLaw p) = 0
  · have h2 : ∀ᵐ z ∂(codeLaw p), g z = 0 := by
      filter_upwards [hlim'] with z hz
      simp only [h0, mul_zero] at hz
      exact tendsto_nhds_unique hz tendsto_const_nhds
    exact ⟨⟨0, h2⟩, Or.inl h2⟩
  have hone : ∀ j, c j = 1 := by
    -- consecutive multipliers tend to one
    have h2 : ∀ᵐ z ∂(codeLaw p), Tendsto (fun n => ‖c (z n) - 1‖) atTop (𝓝 0) := by
      filter_upwards [hlim'] with z hz
      have h3 := ((hz.comp (tendsto_add_atTop_nat 1)).sub hz).norm
      rw [sub_self, norm_zero] at h3
      have h4 := h3.div_const ‖∫ y, g y ∂(codeLaw p)‖
      rw [zero_div] at h4
      refine h4.congr fun n => ?_
      simp only [Function.comp_apply]
      rw [← sub_mul, norm_mul, mul_div_assoc, div_self (norm_ne_zero_iff.2 h0), mul_one, ← map_sub, RCLike.norm_conj,
        cocycle, cocycle, Finset.prod_range_succ, ← mul_sub_one, norm_mul]
      have := norm_cocycle hc n z
      rw [cocycle] at this
      rw [this, one_mul]
    have h3 : Tendsto (fun n => ∫ z, ‖c (z n) - 1‖ ∂(codeLaw p)) atTop (𝓝 (∫ _, (0 : ℝ) ∂(codeLaw p))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 2) (fun n => ?_) (integrable_const _)
        (fun n => Eventually.of_forall fun z => ?_) h2
      · exact ((measurable_of_countable fun j => ‖c j - 1‖).comp (measurable_pi_apply n)).aestronglyMeasurable
      · rw [norm_norm]
        refine (norm_sub_le _ _).trans ?_
        rw [hc, norm_one]; norm_num
    have h4 : ∀ n, ∫ z, ‖c (z n) - 1‖ ∂(codeLaw p) = ∑ j, p j * ‖c j - 1‖ := fun n => by
      have h5 := hp.isProbabilityMeasure
      have h6 : MeasurePreserving (fun z : Code K => z n) (codeLaw p) (letterLaw p) :=
        measurePreserving_eval_infinitePi (fun _ => letterLaw p) n
      have h7 := integral_letterLaw hp fun j => ‖c j - 1‖
      rw [← h6.map_eq, integral_map h6.aemeasurable (measurable_of_countable _).aestronglyMeasurable] at h7
      simpa using h7
    simp only [h4, integral_zero] at h3
    have h5 := tendsto_nhds_unique h3 tendsto_const_nhds
    intro j
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hp.pos j).le (norm_nonneg _)).1 h5.symm j
      (Finset.mem_univ j)
    rcases mul_eq_zero.1 h6 with h7 | h7
    · exact absurd h7 (hp.pos j).ne'
    · exact sub_eq_zero.1 (norm_eq_zero.1 h7)
  refine ⟨⟨∫ y, g y ∂(codeLaw p), ?_⟩, Or.inr hone⟩
  filter_upwards [hlim'] with z hz
  simp only [cocycle, hone, Finset.prod_const_one, map_one, one_mul] at hz
  exact (tendsto_nhds_unique hz tendsto_const_nhds)

end NormalityBeyondPisot
