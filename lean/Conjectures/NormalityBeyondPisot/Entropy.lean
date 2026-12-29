import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Conditional entropy of finite observables

For a probability `P`, a sub-σ-algebra `m` and an observable `W` with values in a finite type,
`H P m W` is the conditional entropy of `W` given `m`, in nats. We prove the chain rule,
monotonicity in the conditioning, the continuity along increasing σ-algebras, and a comparison
with arbitrary weights.
-/

open MeasureTheory Filter Topology Set Real
open scoped ENNReal

namespace NormalityBeyondPisot

variable {Ω : Type*} {m m' : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The conditional probability of the event `E` given `m`. -/
noncomputable def cp (P : Measure Ω) (m : MeasurableSpace Ω) (E : Set Ω) : Ω → ℝ :=
  P[E.indicator (fun _ => (1 : ℝ)) | m]

/-- The conditional entropy, in nats, of the finite observable `W` given `m`. -/
noncomputable def H {ι : Type*} [Fintype ι] (P : Measure Ω) (m : MeasurableSpace Ω) (W : Ω → ι) :
    ℝ :=
  ∫ ω, ∑ i, negMulLog (cp P m (W ⁻¹' {i}) ω) ∂P

section cp

variable [IsProbabilityMeasure P] {E F : Set Ω}

omit [IsProbabilityMeasure P] in
lemma stronglyMeasurable_cp : StronglyMeasurable[m] (cp P m E) := stronglyMeasurable_condExp

omit [IsProbabilityMeasure P] in
lemma measurable_cp (hm : m ≤ mΩ) : Measurable (cp P m E) :=
  (stronglyMeasurable_cp.mono hm).measurable

lemma integrable_ind (hE : MeasurableSet E) : Integrable (E.indicator fun _ => (1 : ℝ)) P :=
  (integrable_const _).indicator hE

omit [IsProbabilityMeasure P] in
lemma integral_ind (hE : MeasurableSet E) :
    ∫ ω, E.indicator (fun _ => (1 : ℝ)) ω ∂P = P.real E := by
  rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]

omit [IsProbabilityMeasure P] in
lemma integrable_cp : Integrable (cp P m E) P := integrable_condExp

omit [IsProbabilityMeasure P] in
lemma cp_nonneg : ∀ᵐ ω ∂P, 0 ≤ cp P m E ω :=
  condExp_nonneg (Eventually.of_forall fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)

lemma cp_mono (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    ∀ᵐ ω ∂P, cp P m E ω ≤ cp P m F ω :=
  condExp_mono (integrable_ind hE) (integrable_ind hF)
    (Eventually.of_forall fun _ => indicator_le_indicator_of_subset h (fun _ => zero_le_one) _)

lemma cp_univ (hm : m ≤ mΩ) : cp P m univ = fun _ => 1 := by
  rw [cp, indicator_univ, condExp_const hm]

lemma cp_le_one (hm : m ≤ mΩ) (hE : MeasurableSet E) : ∀ᵐ ω ∂P, cp P m E ω ≤ 1 := by
  filter_upwards [cp_mono (m := m) hE .univ (subset_univ E)] with ω h
  rwa [cp_univ hm] at h

lemma cp_biUnion {ι : Type*} (s : Finset ι) {A : ι → Set Ω} (hA : ∀ i ∈ s, MeasurableSet (A i))
    (hd : (s : Set ι).PairwiseDisjoint A) :
    ∀ᵐ ω ∂P, cp P m (⋃ i ∈ s, A i) ω = ∑ i ∈ s, cp P m (A i) ω := by
  have h := condExp_finsetSum (μ := P) (s := s) (f := fun i => (A i).indicator fun _ => (1 : ℝ))
    (fun i hi => integrable_ind (hA i hi)) m
  have h2 : (⋃ i ∈ s, A i).indicator (fun _ => (1 : ℝ))
      = ∑ i ∈ s, (A i).indicator fun _ => (1 : ℝ) := by
    ext ω
    rw [Finset.sum_apply]
    by_cases h : ω ∈ ⋃ i ∈ s, A i
    · obtain ⟨i, hi, hω⟩ := mem_iUnion₂.1 h
      rw [indicator_of_mem h, Finset.sum_eq_single_of_mem i hi fun j hj hij =>
        indicator_of_notMem (fun h' => disjoint_left.1 (hd hj hi hij) h' hω) _, indicator_of_mem hω]
    · rw [indicator_of_notMem h]
      exact (Finset.sum_eq_zero fun i hi =>
        indicator_of_notMem (fun h' => h (mem_iUnion₂.2 ⟨i, hi, h'⟩)) _).symm
  filter_upwards [h] with ω hω
  rw [cp, h2, hω, Finset.sum_apply]; rfl

/-- The defining property, with a bounded weight. -/
lemma integral_mul_cp (hm : m ≤ mΩ) (hE : MeasurableSet E) {φ : Ω → ℝ}
    (hφ : StronglyMeasurable[m] φ) (hi : Integrable φ P) :
    ∫ ω, φ ω * cp P m E ω ∂P = ∫ ω, φ ω * E.indicator (fun _ => (1 : ℝ)) ω ∂P := by
  have h1 : Integrable (φ * E.indicator fun _ => (1 : ℝ)) P := by
    have : φ * E.indicator (fun _ => (1 : ℝ)) = E.indicator φ := by
      ext ω; by_cases h : ω ∈ E <;> simp [h]
    rw [this]; exact hi.indicator hE
  have h2 := condExp_mul_of_aestronglyMeasurable_left hφ.aestronglyMeasurable h1 (integrable_ind hE)
  calc ∫ ω, φ ω * cp P m E ω ∂P
      = ∫ ω, (P[φ * E.indicator fun _ => (1 : ℝ) | m]) ω ∂P :=
        integral_congr_ae (h2.mono fun ω h => by rw [h]; rfl)
    _ = _ := by rw [integral_condExp hm]; rfl

lemma integral_cp (hm : m ≤ mΩ) (hE : MeasurableSet E) : ∫ ω, cp P m E ω ∂P = P.real E := by
  rw [cp, integral_condExp hm, integral_ind hE]

lemma cp_bot (hE : MeasurableSet E) : cp P ⊥ E = fun _ => P.real E := by
  rw [cp, condExp_bot, integral_ind hE]

lemma cp_tower (hmm : m ≤ m') (hm' : m' ≤ mΩ) :
    P[cp P m' E | m] =ᵐ[P] cp P m E := condExp_condExp_of_le hmm hm'

/-- The tower property against a weight that is measurable for the smaller σ-algebra. -/
lemma integral_mul_cp_le (hmm : m ≤ m') (hm' : m' ≤ mΩ)
    (hE : MeasurableSet E) {φ : Ω → ℝ} (hφ : StronglyMeasurable[m] φ) (hi : Integrable φ P) :
    ∫ ω, φ ω * cp P m' E ω ∂P = ∫ ω, φ ω * cp P m E ω ∂P := by
  rw [integral_mul_cp hm' hE (hφ.mono hmm) hi, integral_mul_cp (hmm.trans hm') hE hφ hi]

end cp

section H

variable [IsProbabilityMeasure P]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace ι] [MeasurableSpace κ]
  [MeasurableSingletonClass ι] [MeasurableSingletonClass κ] {W : Ω → ι} {V : Ω → κ}

lemma cp_sum (hm : m ≤ mΩ) (hW : Measurable W) : ∀ᵐ ω ∂P, ∑ i, cp P m (W ⁻¹' {i}) ω = 1 := by
  have h := cp_biUnion (P := P) (m := m) (Finset.univ : Finset ι) (A := fun i => W ⁻¹' {i})
    (fun i _ => hW (measurableSet_singleton i)) (fun i _ j _ hij => by
      simp only [Function.onFun, disjoint_left, mem_preimage, mem_singleton_iff]
      exact fun ω h1 h2 => hij (h1.symm.trans h2))
  have h2 : (⋃ i ∈ (Finset.univ : Finset ι), W ⁻¹' {i}) = univ := by ext; simp
  rw [h2, cp_univ hm] at h
  exact h.mono fun ω h => h.symm

lemma cp_prob (hm : m ≤ mΩ) (hW : Measurable W) :
    ∀ᵐ ω ∂P, (∀ i, 0 ≤ cp P m (W ⁻¹' {i}) ω) ∧ (∀ i, cp P m (W ⁻¹' {i}) ω ≤ 1) ∧
      ∑ i, cp P m (W ⁻¹' {i}) ω = 1 := by
  filter_upwards [ae_all_iff.2 fun i => cp_nonneg (P := P) (m := m) (E := W ⁻¹' {i}), 
    ae_all_iff.2 fun i => cp_le_one (P := P) hm (hW (measurableSet_singleton i)),
    cp_sum hm hW] with ω h1 h2 h3 using ⟨h1, h2, h3⟩

lemma negMulLog_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : negMulLog x ∈ Icc (0 : ℝ) 1 :=
  ⟨negMulLog_nonneg h0 h1, (negMulLog_le_one_sub_self h0).trans (by linarith)⟩

lemma integrable_negMulLog {f : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (h : ∀ᵐ ω ∂P, 0 ≤ f ω ∧ f ω ≤ 1) : Integrable (fun ω => negMulLog (f ω)) P := by
  refine Integrable.of_bound (continuous_negMulLog.comp_aestronglyMeasurable hf) 1 ?_
  filter_upwards [h] with ω h
  have := negMulLog_mem h.1 h.2
  rw [Real.norm_of_nonneg this.1]; exact this.2

lemma integrable_term (hm : m ≤ mΩ) (hW : Measurable W) (i : ι) :
    Integrable (fun ω => negMulLog (cp P m (W ⁻¹' {i}) ω)) P :=
  integrable_negMulLog (measurable_cp hm).aestronglyMeasurable
    ((cp_prob hm hW).mono fun _ h => ⟨h.1 i, h.2.1 i⟩)

lemma H_eq_sum (hm : m ≤ mΩ) (hW : Measurable W) :
    H P m W = ∑ i, ∫ ω, negMulLog (cp P m (W ⁻¹' {i}) ω) ∂P :=
  integral_finsetSum _ fun i _ => integrable_term hm hW i

lemma H_nonneg (hm : m ≤ mΩ) (hW : Measurable W) : 0 ≤ H P m W := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [cp_prob (P := P) hm hW] with ω h
  exact Finset.sum_nonneg fun i _ => (negMulLog_mem (h.1 i) (h.2.1 i)).1

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The entropy of a finite distribution is at most the logarithm of the number of values. -/
lemma sum_negMulLog_le_log {p : ι → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    ∑ i, negMulLog (p i) ≤ log (Fintype.card ι) := by
  have hne : Nonempty ι := by
    by_contra h; rw [not_nonempty_iff] at h; simp at h1
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have key : ∀ i, negMulLog (p i) - p i * log (Fintype.card ι) ≤ (Fintype.card ι : ℝ)⁻¹ - p i := by
    intro i
    rcases (h0 i).eq_or_lt with h | h
    · rw [← h]; simp
    · have := Real.log_le_sub_one_of_pos (x := ((Fintype.card ι : ℝ) * p i)⁻¹) (by positivity)
      rw [Real.log_inv, Real.log_mul hc.ne' h.ne'] at this
      have h2 := mul_le_mul_of_nonneg_left this h.le
      have h3 : p i * (((Fintype.card ι : ℝ) * p i)⁻¹ - 1) = (Fintype.card ι : ℝ)⁻¹ - p i := by
        field_simp
      rw [h3] at h2; rw [negMulLog]; linarith
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, h1, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_inv_cancel₀ hc.ne', one_mul] at this
  linarith

lemma H_le_log (hm : m ≤ mΩ) (hW : Measurable W) : H P m W ≤ log (Fintype.card ι) := by
  have h : H P m W ≤ ∫ _, log (Fintype.card ι) ∂P := by
    refine integral_mono_ae (integrable_finsetSum _ fun i _ => integrable_term hm hW i)
      (integrable_const _) ?_
    filter_upwards [cp_prob (P := P) hm hW] with ω h
    exact sum_negMulLog_le_log h.1 h.2.2
  simpa using h

/-- Conditioning reduces entropy. -/
lemma H_anti (hmm : m ≤ m') (hm' : m' ≤ mΩ) (hW : Measurable W) : H P m' W ≤ H P m W := by
  have hm := hmm.trans hm'
  rw [H_eq_sum hm hW, H_eq_sum hm' hW]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := concaveOn_negMulLog.condExp_map_le (μ := P) (f := cp P m' (W ⁻¹' {i})) hm
    continuous_negMulLog.continuousOn.upperSemicontinuousOn cp_nonneg isClosed_Ici integrable_cp
    (integrable_term hm' hW i)
  calc ∫ ω, negMulLog (cp P m' (W ⁻¹' {i}) ω) ∂P
      = ∫ ω, (P[negMulLog ∘ cp P m' (W ⁻¹' {i}) | m]) ω ∂P := by rw [integral_condExp hm]; rfl
    _ ≤ _ := by
      refine integral_mono_ae integrable_condExp (integrable_term hm hW i) ?_
      filter_upwards [h1, cp_tower (P := P) (E := W ⁻¹' {i}) hmm hm'] with ω h2 h3
      rw [Function.comp_apply, h3] at h2; exact h2

omit [MeasurableSpace ι] [MeasurableSpace κ] [MeasurableSingletonClass ι]
  [MeasurableSingletonClass κ] [IsProbabilityMeasure P] in
/-- Relabelling the values does not change the entropy. -/
lemma H_equiv (e : ι ≃ κ) (W : Ω → ι) : H P m (fun ω => e (W ω)) = H P m W := by
  unfold H
  congr 1; ext ω
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 3; ext x; simp

omit [Fintype ι] [MeasurableSingletonClass ι] in
/-- Sets that are measurable for `m` and a finite observable. -/
lemma exists_of_measurableSet_sup {S : Set Ω} (hS : MeasurableSet[m ⊔ MeasurableSpace.comap W ‹_›] S) :
    ∃ A : ι → Set Ω, (∀ i, MeasurableSet[m] (A i)) ∧ ∀ ω, ω ∈ S ↔ ω ∈ A (W ω) := by
  have h : m ⊔ MeasurableSpace.comap W ‹_›
      = MeasurableSpace.comap (fun ω => (ω, W ω)) (@Prod.instMeasurableSpace Ω ι m _) := by
    rw [show @Prod.instMeasurableSpace Ω ι m _ = m.comap Prod.fst ⊔ MeasurableSpace.comap Prod.snd _
      from rfl, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp,
      MeasurableSpace.comap_comp]
    congr 1
    exact MeasurableSpace.comap_id.symm
  rw [h] at hS
  obtain ⟨S', hS', rfl⟩ := hS
  refine ⟨fun i => {ω | (ω, i) ∈ S'}, fun i => ?_, fun ω => Iff.rfl⟩
  exact @measurable_prodMk_right Ω ι m _ i _ hS'

omit [Fintype κ] in
/-- The conditional probabilities after observing `W`. -/
lemma cp_sup (hm : m ≤ mΩ) (hW : Measurable W) (hV : Measurable V) (j : κ) :
    ∀ᵐ ω ∂P, cp P (m ⊔ MeasurableSpace.comap W ‹_›) (V ⁻¹' {j}) ω
      = cp P m ((fun ω => (W ω, V ω)) ⁻¹' {(W ω, j)}) ω / cp P m (W ⁻¹' {W ω}) ω := by
  classical
  have hle : m ⊔ MeasurableSpace.comap W ‹_› ≤ mΩ := sup_le hm hW.comap_le
  set p : ι → Ω → ℝ := fun i => cp P m (W ⁻¹' {i}) with hp
  set q : ι → Ω → ℝ := fun i => cp P m ((fun ω => (W ω, V ω)) ⁻¹' {(i, j)}) with hq
  have hWV : Measurable fun ω => (W ω, V ω) := hW.prodMk hV
  have hms : ∀ i, MeasurableSet (W ⁻¹' {i}) := fun i => hW (measurableSet_singleton i)
  have hpq : ∀ᵐ ω ∂P, ∀ i, 0 ≤ q i ω ∧ q i ω ≤ p i ω := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [cp_nonneg (P := P) (m := m) (E := (fun ω => (W ω, V ω)) ⁻¹' {(i, j)}),
      cp_mono (P := P) (m := m) (hWV (measurableSet_singleton (i, j))) (hms i) (by
        intro ω h; simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq] at h ⊢; exact h.1)]
      with ω h1 h2 using ⟨h1, h2⟩
  have hr : ∀ᵐ ω ∂P, ∀ i, 0 ≤ q i ω / p i ω ∧ q i ω / p i ω ≤ 1 := by
    filter_upwards [hpq] with ω h i
    exact ⟨div_nonneg (h i).1 ((h i).1.trans (h i).2), div_le_one_of_le₀ (h i).2
      ((h i).1.trans (h i).2)⟩
  have hrm : ∀ i, StronglyMeasurable[m] fun ω => q i ω / p i ω := fun i =>
    (stronglyMeasurable_cp.measurable.div stronglyMeasurable_cp.measurable).stronglyMeasurable
  have hri : ∀ i, Integrable (fun ω => q i ω / p i ω) P := fun i =>
    Integrable.of_bound ((hrm i).mono hm).aestronglyMeasurable 1 (hr.mono fun ω h => by
      rw [Real.norm_of_nonneg (h i).1]; exact (h i).2)
  set g : Ω → ℝ := fun ω => ∑ i, (W ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) ω * (q i ω / p i ω)
  have hg : ∀ ω, g ω = q (W ω) ω / p (W ω) ω := by
    intro ω
    simp only [g]
    rw [Finset.sum_eq_single (W ω)]
    · simp
    · intro i _ hi; rw [indicator_of_notMem (by simpa using Ne.symm hi), zero_mul]
    · simp
  have hgi : ∀ i, Integrable
      (fun ω => (W ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) ω * (q i ω / p i ω)) P := by
    intro i
    refine ((hri i).indicator (hms i)).congr (Eventually.of_forall fun ω => ?_)
    by_cases h : ω ∈ W ⁻¹' {i} <;> simp [h]
  have key : g =ᵐ[P] cp P (m ⊔ MeasurableSpace.comap W ‹_›) (V ⁻¹' {j}) := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle
      (integrable_ind (hV (measurableSet_singleton j)))
      (fun S _ _ => (integrable_finsetSum _ fun i _ => hgi i).integrableOn) (fun S hS _ => ?_) ?_
    · obtain ⟨A, hA, hSA⟩ := exists_of_measurableSet_sup hS
      have hSm := hle _ hS
      rw [← integral_indicator hSm, ← integral_indicator hSm]
      have e1 : S.indicator g = fun ω => ∑ i, ((A i).indicator (fun ω => q i ω / p i ω) ω)
          * (W ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) ω := by
        ext ω
        rw [Finset.sum_eq_single (W ω) (fun i _ hi => by
          rw [indicator_of_notMem (s := W ⁻¹' {i}) (by simpa using Ne.symm hi), mul_zero]) (by simp)]
        by_cases h : ω ∈ S
        · rw [indicator_of_mem h, indicator_of_mem ((hSA ω).1 h), hg]; simp
        · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h ((hSA ω).2 h'))]; simp
      have e2 : S.indicator ((V ⁻¹' {j}).indicator fun _ => (1 : ℝ)) = fun ω => ∑ i,
          ((A i).indicator (fun _ => (1 : ℝ)) ω)
          * ((fun ω => (W ω, V ω)) ⁻¹' {(i, j)}).indicator (fun _ => (1 : ℝ)) ω := by
        ext ω
        rw [Finset.sum_eq_single (W ω) (fun i _ hi => by
          rw [indicator_of_notMem (s := (fun ω => (W ω, V ω)) ⁻¹' {(i, j)})
            (by simp [Ne.symm hi]), mul_zero]) (by simp)]
        by_cases h : ω ∈ S
        · rw [indicator_of_mem h, indicator_of_mem ((hSA ω).1 h), one_mul]
          by_cases hj : V ω = j <;> simp [indicator, hj]
        · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h ((hSA ω).2 h'))]; simp
      have hAm : ∀ i, StronglyMeasurable[m] ((A i).indicator fun ω => q i ω / p i ω) :=
        fun i => (hrm i).indicator (hA i)
      have hAi : ∀ i, Integrable ((A i).indicator fun ω => q i ω / p i ω) P :=
        fun i => (hri i).indicator (hm _ (hA i))
      have hA1 : ∀ i, StronglyMeasurable[m] ((A i).indicator fun _ => (1 : ℝ)) :=
        fun i => stronglyMeasurable_const.indicator (hA i)
      have aux : ∀ {φ : Ω → ℝ} {E : Set Ω}, Integrable φ P → MeasurableSet E →
          Integrable (fun ω => φ ω * E.indicator (fun _ => (1 : ℝ)) ω) P := by
        intro φ E hφ hE
        refine (hφ.indicator hE).congr (Eventually.of_forall fun ω => ?_)
        by_cases h : ω ∈ E <;> simp [h]
      rw [e1, e2, integral_finsetSum _ fun i _ => aux (hAi i) (hms i),
        integral_finsetSum _ fun i _ => aux (integrable_ind (hm _ (hA i)))
          (hWV (measurableSet_singleton (i, j)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_mul_cp hm (hms i) (hAm i) (hAi i),
        ← integral_mul_cp hm (hWV (measurableSet_singleton (i, j))) (hA1 i)
          (integrable_ind (hm _ (hA i)))]
      refine integral_congr_ae ?_
      filter_upwards [hpq] with ω h
      by_cases hω : ω ∈ A i
      · rw [indicator_of_mem hω, indicator_of_mem hω, one_mul]
        change q i ω / p i ω * p i ω = q i ω
        rcases eq_or_ne (p i ω) 0 with h0 | h0
        · rw [h0, mul_zero]; exact (le_antisymm (h0 ▸ (h i).2) (h i).1).symm
        · exact div_mul_cancel₀ _ h0
      · simp [hω]
    · refine Measurable.aestronglyMeasurable ?_
      refine Finset.measurable_sum _ fun i _ => Measurable.mul ?_ ?_
      · exact measurable_const.indicator
          ((le_sup_right : _ ≤ m ⊔ MeasurableSpace.comap W ‹_›) _ ⟨{i}, measurableSet_singleton i, rfl⟩)
      · exact (hrm i).measurable.mono le_sup_left le_rfl
  filter_upwards [key] with ω h
  rw [← h, hg]

/-- **Chain rule.** -/
theorem H_prod (hm : m ≤ mΩ) (hW : Measurable W) (hV : Measurable V) :
    H P m (fun ω => (W ω, V ω)) = H P m W + H P (m ⊔ MeasurableSpace.comap W ‹_›) V := by
  classical
  have hle : m ⊔ MeasurableSpace.comap W ‹_› ≤ mΩ := sup_le hm hW.comap_le
  have hWV : Measurable fun ω => (W ω, V ω) := hW.prodMk hV
  have hms : ∀ i, MeasurableSet (W ⁻¹' {i}) := fun i => hW (measurableSet_singleton i)
  set p : ι → Ω → ℝ := fun i => cp P m (W ⁻¹' {i}) with hp
  set q : ι → κ → Ω → ℝ := fun i j => cp P m ((fun ω => (W ω, V ω)) ⁻¹' {(i, j)}) with hq
  have hq0 : ∀ᵐ ω ∂P, ∀ i j, 0 ≤ q i j ω := by
    filter_upwards [cp_prob (P := P) hm hWV] with ω h i j using h.1 (i, j)
  have hqs : ∀ᵐ ω ∂P, ∀ i, ∑ j, q i j ω = p i ω := by
    refine ae_all_iff.2 fun i => ?_
    have h := cp_biUnion (P := P) (m := m) (Finset.univ : Finset κ)
      (A := fun j => (fun ω => (W ω, V ω)) ⁻¹' {(i, j)})
      (fun j _ => hWV (measurableSet_singleton _)) (fun a _ b _ hab => by
        simp only [Function.onFun, disjoint_left, mem_preimage, mem_singleton_iff, Prod.mk.injEq]
        exact fun ω h1 h2 => hab (h1.2.symm.trans h2.2))
    have h2 : (⋃ j ∈ (Finset.univ : Finset κ), (fun ω => (W ω, V ω)) ⁻¹' {(i, j)}) = W ⁻¹' {i} := by
      ext; simp
    rw [h2] at h
    exact h.mono fun ω h => h.symm
  -- the entropy of the second variable as an integral of a function of the first one
  set G : ι → Ω → ℝ := fun i ω => ∑ j, negMulLog (q i j ω / p i ω) with hG
  have hGb : ∀ᵐ ω ∂P, ∀ i, 0 ≤ G i ω ∧ G i ω ≤ Fintype.card κ := by
    filter_upwards [hq0, hqs] with ω h1 h2 i
    have h3 : ∀ j, negMulLog (q i j ω / p i ω) ∈ Icc (0 : ℝ) 1 := fun j => by
      have hj : q i j ω ≤ p i ω := by
        rw [← h2 i]; exact Finset.single_le_sum (fun j _ => h1 i j) (Finset.mem_univ j)
      exact negMulLog_mem (div_nonneg (h1 i j) ((h1 i j).trans hj))
        (div_le_one_of_le₀ hj ((h1 i j).trans hj))
    refine ⟨Finset.sum_nonneg fun j _ => (h3 j).1, ?_⟩
    calc G i ω ≤ ∑ _j : κ, (1 : ℝ) := Finset.sum_le_sum fun j _ => (h3 j).2
      _ = _ := by simp
  have hGm : ∀ i, StronglyMeasurable[m] (G i) := fun i => by
    refine Measurable.stronglyMeasurable ?_
    refine Finset.measurable_sum _ fun j _ => continuous_negMulLog.measurable.comp ?_
    exact stronglyMeasurable_cp.measurable.div stronglyMeasurable_cp.measurable
  have hGi : ∀ i, Integrable (G i) P := fun i =>
    Integrable.of_bound ((hGm i).mono hm).aestronglyMeasurable (Fintype.card κ)
      (hGb.mono fun ω h => by rw [Real.norm_of_nonneg (h i).1]; exact (h i).2)
  have h1 : H P (m ⊔ MeasurableSpace.comap W ‹_›) V
      = ∑ i, ∫ ω, G i ω * p i ω ∂P := by
    have e : H P (m ⊔ MeasurableSpace.comap W ‹_›) V
        = ∫ ω, ∑ i, G i ω * (W ⁻¹' {i}).indicator (fun _ => (1 : ℝ)) ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 fun j => cp_sup (P := P) hm hW hV j] with ω h
      rw [Finset.sum_eq_single (W ω) (fun i _ hi => by
        rw [indicator_of_notMem (s := W ⁻¹' {i}) (by simpa using Ne.symm hi), mul_zero]) (by simp)]
      simp only [h, mem_preimage, mem_singleton_iff, indicator_of_mem, mul_one, G, q, p]
    rw [e, integral_finsetSum _ fun i _ => ?_]
    · exact Finset.sum_congr rfl fun i _ => (integral_mul_cp hm (hms i) (hGm i) (hGi i)).symm
    · refine ((hGi i).indicator (hms i)).congr (Eventually.of_forall fun ω => ?_)
      by_cases h : ω ∈ W ⁻¹' {i} <;> simp [h]
  have hpi : ∀ i, Integrable (fun ω => G i ω * p i ω) P := fun i => by
    refine Integrable.of_bound (((hGm i).mono hm).mul (stronglyMeasurable_cp.mono hm)).aestronglyMeasurable
      (Fintype.card κ) ?_
    filter_upwards [hGb, cp_prob (P := P) hm hW] with ω h h'
    rw [Real.norm_of_nonneg (mul_nonneg (h i).1 (h'.1 i))]
    calc G i ω * p i ω ≤ Fintype.card κ * 1 :=
          mul_le_mul (h i).2 (h'.2.1 i) (h'.1 i) (Nat.cast_nonneg _)
      _ = _ := mul_one _
  rw [h1, ← integral_finsetSum _ fun i _ => hpi i, H, H, ← integral_add
    (integrable_finsetSum _ fun i _ => integrable_term hm hW i)
    (integrable_finsetSum _ fun i _ => hpi i)]
  refine integral_congr_ae ?_
  filter_upwards [hq0, hqs] with ω h1 h2
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ∑ j, negMulLog (q i j ω) = negMulLog (p i ω) + (∑ j, negMulLog (q i j ω / p i ω)) * p i ω
  rcases eq_or_ne (p i ω) 0 with h0 | h0
  · have : ∀ j, q i j ω = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h1 i j).1 ((h2 i).trans h0) j (Finset.mem_univ j)
    simp [this, h0]
  · have : ∀ j, negMulLog (q i j ω)
        = q i j ω / p i ω * negMulLog (p i ω) + p i ω * negMulLog (q i j ω / p i ω) := fun j => by
      rw [← negMulLog_mul, mul_div_cancel₀ _ h0]
    simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, h2 i,
      div_self h0, one_mul, ← Finset.mul_sum]
    ring

lemma H_le_prod (hm : m ≤ mΩ) (hW : Measurable W) (hV : Measurable V) :
    H P m W ≤ H P m (fun ω => (W ω, V ω)) := by
  rw [H_prod hm hW hV]
  linarith [H_nonneg (P := P) (sup_le hm hW.comap_le) hV]

omit [MeasurableSpace ι] [MeasurableSpace κ] [MeasurableSingletonClass ι]
  [MeasurableSingletonClass κ] [IsProbabilityMeasure P] in
lemma H_swap (W : Ω → ι) (V : Ω → κ) :
    H P m (fun ω => (W ω, V ω)) = H P m (fun ω => (V ω, W ω)) :=
  H_equiv (Equiv.prodComm κ ι) (fun ω => (V ω, W ω))

lemma H_prod_le (hm : m ≤ mΩ) (hW : Measurable W) (hV : Measurable V) :
    H P m (fun ω => (W ω, V ω)) ≤ H P m W + H P m V := by
  rw [H_prod hm hW hV]
  gcongr
  exact H_anti le_sup_left (sup_le hm hW.comap_le) hV

/-- An observable that is known given `m` has no entropy. -/
lemma H_eq_zero (hm : m ≤ mΩ) (hW : Measurable[m] W) : H P m W = 0 := by
  have h : ∀ i, cp P m (W ⁻¹' {i}) = (W ⁻¹' {i}).indicator fun _ => (1 : ℝ) := fun i =>
    condExp_of_stronglyMeasurable hm
      (stronglyMeasurable_const.indicator (hW (measurableSet_singleton i)))
      (integrable_ind (hm _ (hW (measurableSet_singleton i))))
  rw [H]
  simp only [h]
  refine (integral_congr_ae (g := fun _ => 0) (Eventually.of_forall fun ω => ?_)).trans (by simp)
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : ω ∈ W ⁻¹' {i} <;> simp [hi]

/-- A function of `W` has at most the entropy of `W`; the function may depend on what is known. -/
lemma H_le_of_measurable (hm : m ≤ mΩ) (hW : Measurable W) (hV : Measurable V)
    (h : Measurable[m ⊔ MeasurableSpace.comap W ‹_›] V) : H P m V ≤ H P m W := by
  have h1 := H_prod (P := P) hm hW hV
  rw [H_eq_zero (sup_le hm hW.comap_le) h, add_zero] at h1
  rw [← h1, H_swap]
  exact H_le_prod hm hV hW

lemma H_comp_le (hm : m ≤ mΩ) (hW : Measurable W) (f : ι → κ) :
    H P m (fun ω => f (W ω)) ≤ H P m W := by
  have hf : Measurable f := measurable_of_countable f
  refine H_le_of_measurable hm hW (hf.comp hW) ?_
  exact hf.comp ((comap_measurable W).mono le_sup_right le_rfl)

/-- The price of not conditioning on a finite observable. -/
lemma H_le_add (hm : m ≤ mΩ) (hW : Measurable W) (hV : Measurable V) :
    H P m V ≤ H P m W + H P (m ⊔ MeasurableSpace.comap W ‹_›) V := by
  rw [← H_prod hm hW hV, H_swap]; exact H_le_prod hm hV hW

/-- Continuity of the conditional entropy along an increasing sequence of σ-algebras. -/
theorem tendsto_H (ℱ : Filtration ℕ mΩ) (hW : Measurable W) :
    Tendsto (fun n => H P (ℱ n) W) atTop (𝓝 (H P (⨆ n, ℱ n) W)) := by
  have hle : ⨆ n, (ℱ n : MeasurableSpace Ω) ≤ mΩ := iSup_le fun n => ℱ.le n
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun _ => (Fintype.card ι : ℝ)) (fun n => ?_)
    (integrable_const _) (fun n => ?_) ?_
  · exact (Finset.measurable_sum _ fun i _ =>
      continuous_negMulLog.measurable.comp (measurable_cp (ℱ.le n))).aestronglyMeasurable
  · filter_upwards [cp_prob (P := P) (ℱ.le n) hW] with ω h
    have h3 := fun i => negMulLog_mem (h.1 i) (h.2.1 i)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => (h3 i).1)]
    calc _ ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => (h3 i).2
      _ = _ := by simp
  · filter_upwards [ae_all_iff.2 fun i => tendsto_ae_condExp (μ := P) (ℱ := ℱ)
      ((W ⁻¹' {i}).indicator fun _ => (1 : ℝ))] with ω h
    exact tendsto_finsetSum _ fun i _ => (continuous_negMulLog.tendsto _).comp (h i)

omit [IsProbabilityMeasure P] in
/-- The tower property for a nonnegative weight that need not be bounded. -/
lemma integral_mul_cp_of_nonneg [IsProbabilityMeasure P] (hmm : m ≤ m') (hm' : m' ≤ mΩ) {E : Set Ω}
    (hE : MeasurableSet E) {φ : Ω → ℝ} (hφ : Measurable[m] φ) (h0 : ∀ ω, 0 ≤ φ ω)
    (hi : Integrable (fun ω => φ ω * cp P m E ω) P) :
    Integrable (fun ω => φ ω * cp P m' E ω) P ∧
      ∫ ω, φ ω * cp P m' E ω ∂P = ∫ ω, φ ω * cp P m E ω ∂P := by
  have hm := hmm.trans hm'
  have key : ∀ m₁ : MeasurableSpace Ω, m₁ ≤ mΩ → ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => min (φ ω) n * cp P m₁ E ω) atTop (𝓝 (φ ω * cp P m₁ E ω)) := fun m₁ _ =>
    Eventually.of_forall fun ω => tendsto_const_nhds.congr' (by
      obtain ⟨n, hn⟩ := exists_nat_ge (φ ω)
      filter_upwards [eventually_ge_atTop n] with k hk
      rw [min_eq_left (hn.trans (by exact_mod_cast hk))])
  have hφn : ∀ n : ℕ, StronglyMeasurable[m] fun ω => min (φ ω) n := fun n =>
    (hφ.min measurable_const).stronglyMeasurable
  have hφi : ∀ n : ℕ, Integrable (fun ω => min (φ ω) n) P := fun n =>
    Integrable.of_bound ((hφn n).mono hm).aestronglyMeasurable n (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (le_min (h0 ω) (Nat.cast_nonneg _))]; exact min_le_right _ _)
  have he : ∀ n : ℕ, ∫ ω, min (φ ω) n * cp P m' E ω ∂P = ∫ ω, min (φ ω) n * cp P m E ω ∂P :=
    fun n => integral_mul_cp_le hmm hm' hE (hφn n) (hφi n)
  have hni : ∀ m₁ : MeasurableSpace Ω, m₁ ≤ mΩ → ∀ n : ℕ,
      Integrable (fun ω => min (φ ω) n * cp P m₁ E ω) P := fun m₁ h₁ n => by
    refine Integrable.of_bound (((hφn n).mono hm).aestronglyMeasurable.mul
      (measurable_cp h₁).aestronglyMeasurable) n ?_
    filter_upwards [cp_nonneg (P := P) (m := m₁) (E := E), cp_le_one (P := P) h₁ hE] with ω h1 h2
    have h3 : 0 ≤ min (φ ω) n := le_min (h0 ω) (Nat.cast_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg h3 h1)]
    calc _ ≤ (n : ℝ) * 1 := mul_le_mul (min_le_right _ _) h2 h1 (Nat.cast_nonneg _)
      _ = n := mul_one _
  have hmono : ∀ m₁ : MeasurableSpace Ω, ∀ᵐ ω ∂P,
      Monotone fun n : ℕ => min (φ ω) n * cp P m₁ E ω := fun m₁ => by
    filter_upwards [cp_nonneg (P := P) (m := m₁) (E := E)] with ω h1 a b hab
    exact mul_le_mul_of_nonneg_right (min_le_min le_rfl (by exact_mod_cast hab)) h1
  have hlim := integral_tendsto_of_tendsto_of_monotone (hni m hm) hi (hmono m) (key m hm)
  have hint : Integrable (fun ω => φ ω * cp P m' E ω) P := by
    refine ⟨((hφ.mono hm le_rfl).mul (measurable_cp hm')).aestronglyMeasurable, ?_⟩
    have h1 : ∫⁻ ω, ‖φ ω * cp P m' E ω‖ₑ ∂P
        ≤ liminf (fun n : ℕ => ∫⁻ ω, ‖min (φ ω) n * cp P m' E ω‖ₑ ∂P) atTop := by
      refine le_trans (le_of_eq (lintegral_congr_ae ?_))
        (lintegral_liminf_le' fun n => (hni m' hm' n).aestronglyMeasurable.enorm)
      filter_upwards [key m' hm'] with ω h using h.enorm.liminf_eq.symm
    refine h1.trans_lt (lt_of_le_of_lt (liminf_le_of_le
      (a := ENNReal.ofReal (∫ ω, φ ω * cp P m E ω ∂P)) (by isBoundedDefault) fun b hb => ?_) ENNReal.ofReal_lt_top)
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    have hnn : 0 ≤ᵐ[P] fun ω => min (φ ω) n * cp P m' E ω := by
      filter_upwards [cp_nonneg (P := P) (m := m') (E := E)] with ω h
      exact mul_nonneg (le_min (h0 ω) (Nat.cast_nonneg _)) h
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hni m' hm' n)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_congr_ae (hnn.mono fun ω h => Real.norm_of_nonneg h), he n]
    refine integral_mono_ae (hni m hm n) hi ?_
    filter_upwards [cp_nonneg (P := P) (m := m) (E := E)] with ω h1
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) h1
  refine ⟨hint, tendsto_nhds_unique
    (integral_tendsto_of_tendsto_of_monotone (hni m' hm') hint (hmono m') (key m' hm')) ?_⟩
  simp only [he]; exact hlim

/-- Conditional probabilities pull back under a measure preserving map. -/
lemma cp_comap {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {S : Ω' → Ω} (hS : MeasurePreserving S P' P) (hm : m ≤ mΩ) {E : Set Ω} (hE : MeasurableSet E) :
    cp P' (m.comap S) (S ⁻¹' E) =ᵐ[P'] fun ω => cp P m E (S ω) := by
  have hle : m.comap S ≤ mΩ' := (MeasurableSpace.comap_mono hm).trans hS.measurable.comap_le
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hle (integrable_ind (hS.measurable hE))
    (fun s _ _ => (hS.integrable_comp_of_integrable integrable_cp).integrableOn) ?_ ?_
  · rintro _ ⟨A, hA, rfl⟩ -
    have h1 : ∀ {g : Ω → ℝ}, AEStronglyMeasurable g P →
        ∫ ω in S ⁻¹' A, g (S ω) ∂P' = ∫ ω in A, g ω ∂P := fun hg => by
      rw [← hS.map_eq] at hg ⊢
      exact (setIntegral_map (hm _ hA) hg hS.measurable.aemeasurable).symm
    rw [h1 (measurable_cp hm).aestronglyMeasurable]
    refine (setIntegral_condExp hm (integrable_ind hE) hA).trans ?_
    exact (h1 (integrable_ind hE).aestronglyMeasurable).symm
  · exact (stronglyMeasurable_cp.comp_measurable (comap_measurable S)).aestronglyMeasurable

/-- Entropy is unchanged when everything is composed with a measure preserving map. -/
lemma H_comap {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {S : Ω' → Ω} (hS : MeasurePreserving S P' P) (hm : m ≤ mΩ) (hW : Measurable W) :
    H P' (m.comap S) (fun ω => W (S ω)) = H P m W := by
  have key : ∀ i, cp P' (m.comap S) ((fun ω => W (S ω)) ⁻¹' {i})
      =ᵐ[P'] fun ω => cp P m (W ⁻¹' {i}) (S ω) := fun i =>
    cp_comap hS hm (hW (measurableSet_singleton i))
  rw [H, H, ← hS.map_eq, integral_map hS.measurable.aemeasurable]
  · refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 key] with ω h
    simp only [h, hS.map_eq]
  · rw [hS.map_eq]
    exact (Finset.measurable_sum _ fun i _ =>
      continuous_negMulLog.measurable.comp (measurable_cp hm)).aestronglyMeasurable

end H

end NormalityBeyondPisot
