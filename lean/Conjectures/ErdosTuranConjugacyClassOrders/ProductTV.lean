import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Total variation between finite products of laws on `ℕ`
-/

open MeasureTheory

namespace ErdosTuranConjugacyClassOrders

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma map_update (ρ : ι → Measure ℕ) [∀ i, IsProbabilityMeasure (ρ i)] (a : ι) (m : Measure ℕ)
    [IsProbabilityMeasure m] :
    ((Measure.pi ρ).prod m).map (fun q : (ι → ℕ) × ℕ => Function.update q.1 a q.2) =
      Measure.pi (Function.update ρ a m) := by
  have hprob : ∀ i, IsProbabilityMeasure (Function.update ρ a m i) := fun i => by
    by_cases h : i = a
    · subst h; simpa
    · simpa [Function.update_of_ne h] using inferInstanceAs (IsProbabilityMeasure (ρ i))
  refine (Measure.pi_eq fun s _ => ?_).symm
  have hm : Measurable (fun q : (ι → ℕ) × ℕ => Function.update q.1 a q.2) := by
    rw [measurable_pi_iff]
    intro i
    by_cases h : i = a
    · subst h; simpa using measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply i).comp measurable_fst
  rw [Measure.map_apply hm (MeasurableSet.univ_pi fun _ => .of_discrete)]
  have e : (fun q : (ι → ℕ) × ℕ => Function.update q.1 a q.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (Function.update s a Set.univ)) ×ˢ s a := by
    ext ⟨f, x⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h a⟩
      by_cases hi : i = a
      · subst hi; simp
      · simpa [Function.update_of_ne hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = a
      · subst hi; simpa
      · simpa [Function.update_of_ne hi] using h1 i
  rw [e, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase Finset.univ (fun i => Function.update ρ a m i (s i))
      (Finset.mem_univ a)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
    Function.update_of_ne (Finset.ne_of_mem_erase hi)]

lemma pi_update_tv (ρ : ι → Measure ℕ) [∀ i, IsProbabilityMeasure (ρ i)] (a : ι)
    (m m' : Measure ℕ) [IsProbabilityMeasure m] [IsProbabilityMeasure m'] {d : ℝ}
    (hd : ∀ E : Set ℕ, |m.real E - m'.real E| ≤ d) (E : Set (ι → ℕ)) :
    |(Measure.pi (Function.update ρ a m)).real E -
      (Measure.pi (Function.update ρ a m')).real E| ≤ d := by
  have hm : Measurable (fun q : (ι → ℕ) × ℕ => Function.update q.1 a q.2) := by
    rw [measurable_pi_iff]
    intro i
    by_cases h : i = a
    · subst h; simpa using measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply i).comp measurable_fst
  have hE : MeasurableSet E := (Set.to_countable E).measurableSet
  have key : ∀ (k : Measure ℕ) [IsProbabilityMeasure k],
      (Measure.pi (Function.update ρ a k)).real E =
        ∫ f, k.real {x | Function.update f a x ∈ E} ∂(Measure.pi ρ) ∧
      Integrable (fun f => k.real {x | Function.update f a x ∈ E}) (Measure.pi ρ) := by
    intro k _
    have hmeas : Measurable fun f : ι → ℕ => k.real {x | Function.update f a x ∈ E} :=
      measurable_of_countable _
    constructor
    · rw [← map_update, map_measureReal_apply hm hE, measureReal_def,
        Measure.prod_apply (hm hE), integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun _ => measureReal_nonneg) hmeas.aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun f => ?_
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rfl
    · refine Integrable.of_bound (C := 1) hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun f => ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  obtain ⟨h1, h2⟩ := key m
  obtain ⟨h3, h4⟩ := key m'
  rw [h1, h3, ← integral_sub h2 h4, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := d)
    (Filter.Eventually.of_forall fun f => hd _)).trans ?_
  simp

/-- The total variation distance of two finite products is at most the sum of the distances of
the factors. -/
theorem pi_tv (μ ν : ι → Measure ℕ) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] (d : ι → ℝ)
    (hd : ∀ i, ∀ E : Set ℕ, |(μ i).real E - (ν i).real E| ≤ d i) (E : Set (ι → ℕ)) :
    |(Measure.pi μ).real E - (Measure.pi ν).real E| ≤ ∑ i, d i := by
  let ρ : Finset ι → ι → Measure ℕ := fun s i => if i ∈ s then μ i else ν i
  have hρ : ∀ s i, IsProbabilityMeasure (ρ s i) := fun s i => by
    simp only [ρ]; split_ifs <;> infer_instance
  have h : ∀ s : Finset ι, |(Measure.pi (ρ s)).real E - (Measure.pi ν).real E| ≤ ∑ i ∈ s, d i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [ρ]
    | insert a s ha ih =>
      have e1 : ρ (insert a s) = Function.update (ρ s) a (μ a) := by
        funext i
        by_cases hi : i = a
        · subst hi; simp [ρ]
        · simp [ρ, hi]
      have e2 : ρ s = Function.update (ρ s) a (ν a) := by
        funext i
        by_cases hi : i = a
        · subst hi; simp [ρ, ha]
        · simp [Function.update_of_ne hi]
      have h1 := pi_update_tv (ρ s) a (μ a) (ν a) (hd a) E
      rw [← e1, ← e2] at h1
      rw [Finset.sum_insert ha]
      calc _ ≤ _ := abs_sub_le _ ((Measure.pi (ρ s)).real E) _
        _ ≤ _ := add_le_add h1 ih
  have h2 := h Finset.univ
  have e : ρ Finset.univ = μ := by funext i; simp [ρ]
  rwa [e] at h2

end

end ErdosTuranConjugacyClassOrders
