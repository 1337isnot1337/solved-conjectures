import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Random codes, stopped prefixes and conditional averages

The code space is `ℕ → Fin m` with the product of a letter law. For a stopping rule `τ` the code
is split into its first `τ` letters and an independent tail. `condAvg τ F` averages `F` over the
tail.
-/

open MeasureTheory Filter Topology Finset Set
open scoped ENNReal

namespace PisotRajchmanNormality

variable {m : ℕ}

/-- The code space. -/
abbrev Code (m : ℕ) : Type := ℕ → Fin m

/-- The law of one letter. -/
noncomputable def letterLaw (p : Fin m → ℝ) : Measure (Fin m) :=
  ∑ j, ENNReal.ofReal (p j) • Measure.dirac j

/-- The law of independent letters. -/
noncomputable def codeLaw (p : Fin m → ℝ) : Measure (Code m) :=
  Measure.infinitePi fun _ => letterLaw p

/-- A probability vector with positive entries. -/
structure Weights (p : Fin m → ℝ) : Prop where
  pos : ∀ j, 0 < p j
  sum : ∑ j, p j = 1

lemma Weights.isProbabilityMeasure {p : Fin m → ℝ} (hp : Weights p) :
    IsProbabilityMeasure (letterLaw p) := by
  constructor
  simp only [letterLaw, Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => (hp.pos j).le, hp.sum, ENNReal.ofReal_one]

lemma Weights.isProbabilityMeasure_code {p : Fin m → ℝ} (hp : Weights p) :
    IsProbabilityMeasure (codeLaw p) := by
  have := hp.isProbabilityMeasure
  unfold codeLaw; infer_instance

lemma integral_letterLaw {p : Fin m → ℝ} (hp : Weights p) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : Fin m → E) :
    ∫ j, f j ∂(letterLaw p) = ∑ j, p j • f j := by
  rw [letterLaw, integral_finsetSum_measure]
  · refine sum_congr rfl fun j _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp.pos j).le]
  · intro j _
    have := hp.isProbabilityMeasure
    exact (Integrable.of_finite (μ := Measure.dirac j)).smul_measure ENNReal.ofReal_ne_top

/-- The first `n` letters of `ω` followed by the letters of `ω'`. -/
def splice (ω : Code m) (n : ℕ) (ω' : Code m) : Code m := fun i => if i < n then ω i else ω' (i - n)

lemma splice_lt {ω ω' : Code m} {n i : ℕ} (h : i < n) : splice ω n ω' i = ω i := ite_eq_left h

lemma splice_add (ω ω' : Code m) (n i : ℕ) : splice ω n ω' (n + i) = ω' i := by
  unfold splice; rw [ite_eq_right (by omega)]; congr 1; omega

lemma measurable_splice (n : ℕ) :
    Measurable fun z : Code m × Code m => splice z.1 n z.2 := by
  refine Measurable.of_eval fun i => ?_
  unfold splice
  by_cases h : i < n
  · simp only [h, ite_true]; fun_prop
  · simp only [h, ite_false]; fun_prop

section

variable {p : Fin m → ℝ} (hp : Weights p)
include hp

/-- Splicing two independent codes at a fixed time gives a code with the same law. -/
lemma map_splice (n : ℕ) :
    ((codeLaw p).prod (codeLaw p)).map (fun z => splice z.1 n z.2) = codeLaw p := by
  classical
  have h0 := hp.isProbabilityMeasure
  have h1 := hp.isProbabilityMeasure_code
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (measurable_splice n) (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  set s1 := s.filter (· < n)
  set s2 := s.filter (¬ · < n)
  have hinj : Set.InjOn (fun i => i - n) (s2 : Set ℕ) := by
    intro i hi j hj hij
    have := (Finset.mem_filter.1 hi).2; have := (Finset.mem_filter.1 hj).2
    simp only at hij; omega
  have h2 : (fun z : Code m × Code m => splice z.1 n z.2) ⁻¹' (Set.pi s t)
      = (Set.pi s1 t) ×ˢ (Set.pi (s2.image fun i => i - n) fun i => t (i + n)) := by
    ext ⟨ω, ω'⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_image, s1, s2,
      Finset.mem_filter]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · have := h i hi.1; rwa [splice_lt hi.2] at this
      · rintro _ ⟨i, hi, rfl⟩
        have := h i hi.1
        have h3 : i - n + n = i := by omega
        rw [h3]
        unfold splice at this
        rwa [ite_eq_right hi.2] at this
    · rintro ⟨h3, h4⟩ i hi
      unfold splice
      split_ifs with hin
      · exact h3 i ⟨hi, hin⟩
      · have := h4 (i - n) ⟨i, ⟨hi, hin⟩, rfl⟩
        rwa [show i - n + n = i by omega] at this
  rw [h2, Measure.prod_prod, codeLaw, Measure.infinitePi_pi _ fun i _ => ht i,
    Measure.infinitePi_pi _ fun i _ => ht _, prod_image hinj]
  have h5 : ∏ x ∈ s2, letterLaw p (t (x - n + n)) = ∏ x ∈ s2, letterLaw p (t x) :=
    prod_congr rfl fun i hi => by
      have := (Finset.mem_filter.1 hi).2
      rw [show i - n + n = i by omega]
  rw [h5]
  exact prod_filter_mul_prod_filter_not s (· < n) fun x => letterLaw p (t x)

end

/-- `H` depends only on the first `τ ω` letters of `ω`. -/
def Determined {β : Type*} (τ : Code m → ℕ) (H : Code m → β) : Prop :=
  ∀ ω ω', (∀ i < τ ω, ω i = ω' i) → H ω' = H ω

/-- A stopping rule: whether to stop at time `n` is decided by the first `n` letters. -/
def Stopping (τ : Code m → ℕ) : Prop := Determined τ τ

lemma Determined.mono {β : Type*} {σ τ : Code m → ℕ} {H : Code m → β} (h : Determined σ H)
    (hle : ∀ ω, σ ω ≤ τ ω) : Determined τ H :=
  fun ω ω' hω => h ω ω' fun i hi => hω i (hi.trans_le (hle ω))

lemma Determined.splice {β : Type*} {τ : Code m → ℕ} {H : Code m → β} (h : Determined τ H)
    (ω ω' : Code m) : H (splice ω (τ ω) ω') = H ω :=
  h _ _ fun _ hi => (splice_lt hi).symm

/-- Events decided by finitely many letters are measurable. -/
lemma measurableSet_of_prefix {A : Set (Code m)} (n : ℕ)
    (h : ∀ ω ω', (∀ i < n, ω i = ω' i) → ω ∈ A → ω' ∈ A) : MeasurableSet A := by
  let f : Code m → (Fin n → Fin m) := fun ω i => ω i
  have hf : Measurable f := Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)
  have : A = f ⁻¹' (f '' A) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image f A) ?_
    rintro ω' ⟨ω, hω, hωω'⟩
    exact h ω ω' (fun i hi => congrFun hωω' ⟨i, hi⟩) hω
  rw [this]
  exact hf (Set.toFinite _).measurableSet

lemma Determined.measurable {β : Type*} [MeasurableSpace β] {τ : Code m → ℕ} (hτ : Stopping τ)
    {H : Code m → β} (h : Determined τ H) : Measurable H := by
  intro B _
  have : H ⁻¹' B = ⋃ n, {ω | τ ω = n ∧ H ω ∈ B} := by ext ω; simp
  rw [this]
  refine MeasurableSet.iUnion fun n => measurableSet_of_prefix n ?_
  rintro ω ω' hω ⟨h1, h2⟩
  subst h1
  exact ⟨hτ ω ω' hω, by rw [h ω ω' hω]; exact h2⟩

lemma measurable_splice_stopping {τ : Code m → ℕ} (hτ : Stopping τ) :
    Measurable fun z : Code m × Code m => splice z.1 (τ z.1) z.2 := by
  have h1 : Measurable τ := Determined.measurable hτ hτ
  have h2 : Measurable fun x : ℕ × (Code m × Code m) => splice x.2.1 x.1 x.2.2 :=
    measurable_from_prod_countable_right fun n => measurable_splice n
  exact h2.comp ((h1.comp measurable_fst).prodMk measurable_id)

/-- The average of `F` over the tail after the stopped prefix. -/
noncomputable def condAvg (p : Fin m → ℝ) (τ : Code m → ℕ) (F : Code m → ℂ) (ω : Code m) : ℂ :=
  ∫ ω', F (splice ω (τ ω) ω') ∂(codeLaw p)

lemma determined_condAvg {p : Fin m → ℝ} {τ : Code m → ℕ} (hτ : Stopping τ) (F : Code m → ℂ) :
    Determined τ (condAvg p τ F) := by
  intro ω ω' h
  unfold condAvg
  rw [hτ ω ω' h]
  congr 1; ext η; congr 1; ext i
  unfold splice
  split_ifs with hi
  · rw [h i hi]
  · rfl

section

variable {p : Fin m → ℝ} (hp : Weights p)
include hp

/-- Splicing at a stopping rule preserves the law. -/
lemma map_splice_stopping {τ : Code m → ℕ} (hτ : Stopping τ) :
    ((codeLaw p).prod (codeLaw p)).map (fun z => splice z.1 (τ z.1) z.2) = codeLaw p := by
  have h1 := hp.isProbabilityMeasure_code
  have hτm : Measurable τ := Determined.measurable hτ hτ
  have hpre : ∀ n (z : Code m × Code m), τ (splice z.1 n z.2) = n → τ z.1 = n := by
    intro n z h2
    conv_rhs => rw [← h2]
    refine hτ _ _ fun i hi => ?_
    rw [h2] at hi; exact splice_lt hi
  ext A hA
  rw [Measure.map_apply (measurable_splice_stopping hτ) hA]
  have e1 : (fun z : Code m × Code m => splice z.1 (τ z.1) z.2) ⁻¹' A
      = ⋃ n, (fun z : Code m × Code m => splice z.1 n z.2) ⁻¹' ({ω | τ ω = n} ∩ A) := by
    ext ⟨ω, ω'⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h; exact ⟨τ ω, hτ.splice ω ω', h⟩
    · rintro ⟨n, h2, h3⟩
      rwa [hpre n (ω, ω') h2]
  have e2 : A = ⋃ n, ({ω | τ ω = n} ∩ A) := by ext ω; simp
  have hm : ∀ n, MeasurableSet ({ω | τ ω = n} ∩ A) := fun n =>
    (hτm (measurableSet_singleton n)).inter hA
  have hd : Pairwise (Function.onFun Disjoint fun n => {ω | τ ω = n} ∩ A) := fun i j hij =>
    Set.disjoint_left.2 fun ω h2 h3 => hij (h2.1.symm.trans h3.1)
  conv_rhs => rw [e2, measure_iUnion hd hm]
  rw [e1, measure_iUnion (fun i j hij => Set.disjoint_left.2 fun z h2 h3 =>
    hij ((hpre i z h2.1).symm.trans (hpre j z h3.1))) fun n => measurable_splice n (hm n)]
  refine tsum_congr fun n => ?_
  rw [← Measure.map_apply (measurable_splice n) (hm n), map_splice hp]

lemma integral_condAvg {τ : Code m → ℕ} (hτ : Stopping τ) {F : Code m → ℂ} (hF : Measurable F)
    {C : ℝ} (hC : ∀ ω, ‖F ω‖ ≤ C) : ∫ ω, condAvg p τ F ω ∂(codeLaw p) = ∫ ω, F ω ∂(codeLaw p) := by
  have h1 := hp.isProbabilityMeasure_code
  conv_rhs => rw [← map_splice_stopping hp hτ]
  rw [integral_map (measurable_splice_stopping hτ).aemeasurable hF.aestronglyMeasurable,
    integral_prod]
  · rfl
  · exact Integrable.of_bound (hF.comp (measurable_splice_stopping hτ)).aestronglyMeasurable C
      (ae_of_all _ fun z => hC _)

omit hp in
lemma condAvg_mul {τ : Code m → ℕ} {H : Code m → ℂ} (hH : Determined τ H) (F : Code m → ℂ)
    (ω : Code m) : condAvg p τ (fun ω => H ω * F ω) ω = H ω * condAvg p τ F ω := by
  unfold condAvg
  simp only [hH.splice]
  rw [integral_const_mul]

lemma norm_condAvg_le {τ : Code m → ℕ} {F : Code m → ℂ} {C : ℝ} (hC : ∀ ω, ‖F ω‖ ≤ C)
    (ω : Code m) : ‖condAvg p τ F ω‖ ≤ C := by
  have h1 := hp.isProbabilityMeasure_code
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun ω' => hC _)).trans (by simp)

/-- Differences of averages over nested prefixes are orthogonal to functions of the shorter
prefix. -/
lemma integral_mul_condAvg_sub {σ τ : Code m → ℕ} (hσ : Stopping σ) (hτ : Stopping τ)
    (hle : ∀ ω, σ ω ≤ τ ω) {H F : Code m → ℂ} (hH : Determined σ H) {C : ℝ}
    (hHC : ∀ ω, ‖H ω‖ ≤ C) (hF : Measurable F) {C' : ℝ} (hC : ∀ ω, ‖F ω‖ ≤ C') :
    ∫ ω, H ω * (condAvg p τ F ω - condAvg p σ F ω) ∂(codeLaw p) = 0 := by
  have h1 := hp.isProbabilityMeasure_code
  have hHm : Measurable H := hH.measurable hσ
  have hb : ∀ ω, ‖H ω * F ω‖ ≤ C * C' := fun ω => by
    rw [norm_mul]
    exact mul_le_mul (hHC _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hHC ω))
  have key : ∀ ρ : Code m → ℕ, Stopping ρ → Determined ρ H →
      ∫ ω, H ω * condAvg p ρ F ω ∂(codeLaw p) = ∫ ω, H ω * F ω ∂(codeLaw p) := by
    intro ρ hρ hHρ
    rw [← integral_condAvg hp hρ (F := fun ω => H ω * F ω) (hHm.mul hF) hb]
    exact integral_congr_ae (ae_of_all _ fun ω => (condAvg_mul hHρ F ω).symm)
  have hint : ∀ ρ : Code m → ℕ, Stopping ρ →
      Integrable (fun ω => H ω * condAvg p ρ F ω) (codeLaw p) := fun ρ hρ =>
    Integrable.of_bound (hHm.mul ((determined_condAvg hρ F).measurable hρ)).aestronglyMeasurable
      (C * C') (ae_of_all _ fun ω => by
        rw [norm_mul]
        exact mul_le_mul (hHC _) (norm_condAvg_le hp hC _) (norm_nonneg _)
          ((norm_nonneg _).trans (hHC ω)))
  simp only [mul_sub]
  rw [integral_sub (hint τ hτ) (hint σ hσ), key τ hτ (hH.mono hle), key σ hσ hH, sub_self]

end

end PisotRajchmanNormality
