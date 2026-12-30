import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Probability tools for product measures over countable alphabets
-/

namespace ErdosNathansonSimultaneousOrders

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {ι X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] [Nonempty X]

set_option linter.unusedSectionVars false

/-- The event `E` only depends on the coordinates in `S`. -/
def Depends (E : Set (ι → X)) (S : Finset ι) : Prop :=
  ∀ ω ω' : ι → X, (∀ i ∈ S, ω i = ω' i) → ω ∈ E → ω' ∈ E

lemma Depends.mono {E : Set (ι → X)} {S T : Finset ι} (h : Depends E S) (hST : S ⊆ T) :
    Depends E T :=
  fun ω ω' hω => h ω ω' (fun i hi => hω i (hST hi))

lemma Depends.eq_preimage {E : Set (ι → X)} {S : Finset ι} (h : Depends E S) :
    E = (fun ω (i : S) => ω i) ⁻¹' ((fun ω (i : S) => ω i) '' E) := by
  refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
  rintro ω ⟨ω', hω', he⟩
  exact h ω' ω (fun i hi => congrFun he ⟨i, hi⟩) hω'

lemma Depends.measurableSet {E : Set (ι → X)} {S : Finset ι} (h : Depends E S) :
    MeasurableSet E := by
  rw [h.eq_preimage]
  exact (Measurable.of_eval fun i : S => measurable_pi_apply (i : ι))
    (Set.to_countable _).measurableSet

variable (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)]

lemma integral_mul_of_depends (f g : (ι → X) → ℝ) (S T : Finset ι) (hST : Disjoint S T)
    (hf : ∀ ω ω' : ι → X, (∀ i ∈ S, ω i = ω' i) → f ω = f ω')
    (hg : ∀ ω ω' : ι → X, (∀ i ∈ T, ω i = ω' i) → g ω = g ω') :
    ∫ ω, f ω * g ω ∂Measure.infinitePi ν =
      (∫ ω, f ω ∂Measure.infinitePi ν) * ∫ ω, g ω ∂Measure.infinitePi ν := by
  classical
  have hind : iIndepFun (fun i (ω : ι → X) => ω i) (Measure.infinitePi ν) :=
    iIndepFun_infinitePi (P := ν) (X := fun _ x => x) (fun _ => measurable_id)
  have h2 := hind.indepFun_finset S T hST (fun i => measurable_pi_apply i)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let ext : (U : Finset ι) → (U → X) → ι → X := fun U v i => if h : i ∈ U then v ⟨i, h⟩ else x₀
  have hf' : ∀ ω, f ω = (f ∘ ext S) (fun i : S => ω i) := fun ω =>
    hf _ _ (fun i hi => by simp [ext, hi])
  have hg' : ∀ ω, g ω = (g ∘ ext T) (fun i : T => ω i) := fun ω =>
    hg _ _ (fun i hi => by simp [ext, hi])
  have h3 := h2.comp (φ := f ∘ ext S) (ψ := g ∘ ext T) (measurable_of_countable _)
    (measurable_of_countable _)
  have h4 := h3.integral_fun_mul_eq_mul_integral
    (by
      refine Measurable.aestronglyMeasurable ?_
      exact (measurable_of_countable (f ∘ ext S)).comp
        (Measurable.of_eval fun i : S => measurable_pi_apply (i : ι)))
    (by
      refine Measurable.aestronglyMeasurable ?_
      exact (measurable_of_countable (g ∘ ext T)).comp
        (Measurable.of_eval fun i : T => measurable_pi_apply (i : ι)))
  simp only [Function.comp_apply] at h4 hf' hg'
  simp only [← hf', ← hg'] at h4
  exact h4

/-- Events depending on disjoint blocks of coordinates are independent. -/
lemma measure_iInter_of_depends {κ : Type*} (I : Finset κ) (E : κ → Set (ι → X))
    (S : κ → Finset ι) (hE : ∀ k ∈ I, Depends (E k) (S k))
    (hS : (I : Set κ).PairwiseDisjoint S) :
    Measure.infinitePi ν (⋂ k ∈ I, E k) = ∏ k ∈ I, Measure.infinitePi ν (E k) := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a I ha ih =>
    have hEa := hE a (Finset.mem_insert_self _ _)
    have hdep : Depends (⋂ k ∈ I, E k) (I.biUnion S) := by
      intro ω ω' hω hmem
      simp only [Set.mem_iInter] at hmem ⊢
      intro k hk
      exact hE k (Finset.mem_insert_of_mem hk) ω ω'
        (fun i hi => hω i (Finset.mem_biUnion.2 ⟨k, hk, hi⟩)) (hmem k hk)
    have hdisj : Disjoint (S a) (I.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      intro k hk
      exact hS (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hk)
        (fun h => ha (h ▸ hk))
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      ← ih (fun k hk => hE k (Finset.mem_insert_of_mem hk))
        (hS.subset (by simp))]
    set A := E a
    set B := ⋂ k ∈ I, E k
    have hAm : MeasurableSet A := hEa.measurableSet
    have hBm : MeasurableSet B := hdep.measurableSet
    have h1 := integral_mul_of_depends ν (A.indicator 1) (B.indicator 1) (S a) (I.biUnion S)
      hdisj
      (fun ω ω' h => by
        have : ω ∈ A ↔ ω' ∈ A :=
          ⟨hEa ω ω' h, hEa ω' ω (fun i hi => (h i hi).symm)⟩
        by_cases hA : ω ∈ A <;> simp [hA, ← this])
      (fun ω ω' h => by
        have : ω ∈ B ↔ ω' ∈ B :=
          ⟨hdep ω ω' h, hdep ω' ω (fun i hi => (h i hi).symm)⟩
        by_cases hB : ω ∈ B <;> simp [hB, ← this])
    have h2 : (fun ω => A.indicator (1 : (ι → X) → ℝ) ω * B.indicator 1 ω) =
        (A ∩ B).indicator 1 := by
      ext ω
      by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [hA, hB]
    rw [h2, integral_indicator_one hAm, integral_indicator_one hBm,
      integral_indicator_one (hAm.inter hBm)] at h1
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
    exact h1

/-- Lower tail for the number of independent events which occur. -/
lemma measure_few_le {κ : Type*} (I : Finset κ) (E : κ → Set (ι → X))
    (S : κ → Finset ι) (hE : ∀ k ∈ I, Depends (E k) (S k))
    (hS : (I : Set κ).PairwiseDisjoint S) (p : ℝ)
    (hp : ∀ k ∈ I, p ≤ (Measure.infinitePi ν).real (E k)) [∀ k ω, Decidable (ω ∈ E k)] :
    (Measure.infinitePi ν).real {ω | ((I.filter fun k => ω ∈ E k).card : ℝ) < I.card * p / 2}
      ≤ Real.exp (-(I.card * p / 8)) := by
  classical
  set μ := Measure.infinitePi ν
  rcases le_or_gt p 0 with hp0 | hp0
  · have : (I.card : ℝ) * p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hp0
    refine le_trans measureReal_le_one (Real.one_le_exp (by linarith))
  set c : ℝ := 1 - Real.exp (-1) with hc
  have he : Real.exp (-1) < 0.3678794412 := Real.exp_neg_one_lt_d9
  have he0 := Real.exp_pos (-1)
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  let f : κ → (ι → X) → ℝ := fun k ω => if ω ∈ E k then Real.exp (-1) else 1
  have hfdep : ∀ k ∈ I, ∀ ω ω' : ι → X, (∀ i ∈ S k, ω i = ω' i) → f k ω = f k ω' := by
    intro k hk ω ω' h
    have : ω ∈ E k ↔ ω' ∈ E k :=
      ⟨hE k hk ω ω' h, hE k hk ω' ω (fun i hi => (h i hi).symm)⟩
    simp only [f, this]
  have hprod : ∀ J ⊆ I, ∫ ω, ∏ k ∈ J, f k ω ∂μ = ∏ k ∈ J, ∫ ω, f k ω ∂μ := by
    intro J
    induction J using Finset.induction with
    | empty => intro _; simp [μ]
    | insert a J ha ih =>
      intro hJ
      have hJI : J ⊆ I := (Finset.subset_insert _ _).trans hJ
      have haI : a ∈ I := hJ (Finset.mem_insert_self _ _)
      simp only [Finset.prod_insert ha]
      rw [← ih hJI]
      refine integral_mul_of_depends ν _ _ (S a) (J.biUnion S) ?_ (hfdep a haI) ?_
      · rw [Finset.disjoint_biUnion_right]
        intro k hk
        exact hS haI (hJI hk) (fun h => ha (h ▸ hk))
      · intro ω ω' h
        exact Finset.prod_congr rfl fun k hk =>
          hfdep k (hJI hk) ω ω' (fun i hi => h i (Finset.mem_biUnion.2 ⟨k, hk, hi⟩))
  have hfint : ∀ k ∈ I, ∫ ω, f k ω ∂μ ≤ Real.exp (-(c * p)) := by
    intro k hk
    have hm : MeasurableSet (E k) := (hE k hk).measurableSet
    have : f k = fun ω => 1 - c * (E k).indicator 1 ω := by
      ext ω
      by_cases h : ω ∈ E k <;> simp [f, h, hc]
    have hi : Integrable (fun ω => c * (E k).indicator (1 : (ι → X) → ℝ) ω) μ :=
      ((integrable_const (1 : ℝ)).indicator hm).const_mul c
    have hI : ∫ ω, (1 - c * (E k).indicator (1 : (ι → X) → ℝ) ω) ∂μ = 1 - c * μ.real (E k) := by
      rw [integral_sub (integrable_const _) hi, integral_const_mul, integral_indicator_one hm]
      simp
    rw [this, hI]
    have h1 := Real.one_sub_le_exp_neg (c * p)
    have h2 := mul_le_mul_of_nonneg_left (hp k hk) hc0
    linarith
  have hfpos : ∀ k ω, 0 < f k ω := fun k ω => by
    simp only [f]; split <;> positivity
  have hP : ∫ ω, ∏ k ∈ I, f k ω ∂μ ≤ Real.exp (-(c * p)) ^ I.card := by
    rw [hprod I subset_rfl, ← Finset.prod_const]
    exact Finset.prod_le_prod₀
      (fun k _ => integral_nonneg fun ω => (hfpos k ω).le) hfint
  have hval : ∀ ω, ∏ k ∈ I, f k ω = Real.exp (-((I.filter fun k => ω ∈ E k).card : ℝ)) := by
    intro ω
    simp only [f]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
      ← Real.exp_nat_mul, mul_neg_one]
  have hint : Integrable (fun ω => ∏ k ∈ I, f k ω) μ := by
    refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun ω => ?_)
    · refine (Finset.measurable_prod _ fun k hk => ?_).aestronglyMeasurable
      exact Measurable.ite (hE k hk).measurableSet measurable_const measurable_const
    · rw [hval, Real.norm_eq_abs, Real.abs_exp]
      exact Real.exp_le_one_iff.2 (by simp)
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (ae_of_all _ fun ω => (Finset.prod_pos fun k _ => hfpos k ω).le) hint
    (Real.exp (-(I.card * p / 2)))
  have hsub : μ.real {ω | ((I.filter fun k => ω ∈ E k).card : ℝ) < I.card * p / 2} ≤
      μ.real {ω | Real.exp (-(I.card * p / 2)) ≤ ∏ k ∈ I, f k ω} := by
    refine measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hval, Real.exp_le_exp]
    linarith
  have h3 := (mul_le_mul_of_nonneg_left hsub (Real.exp_pos (-(I.card * p / 2))).le).trans
    (hM.trans hP)
  rw [← Real.exp_nat_mul] at h3
  have h4 : μ.real {ω | ((I.filter fun k => ω ∈ E k).card : ℝ) < I.card * p / 2} ≤
      Real.exp (I.card * -(c * p)) / Real.exp (-(I.card * p / 2)) := by
    rw [le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h3
  refine h4.trans ?_
  rw [← Real.exp_sub, Real.exp_le_exp]
  have : 0 ≤ (I.card : ℝ) * p := by positivity
  have hc5 : (5 : ℝ) / 8 ≤ c := by rw [hc]; norm_num at he ⊢; linarith
  nlinarith [mul_le_mul_of_nonneg_right hc5 this]

lemma ENNReal_tsum_pi_prod {A : Type*} (q : A → ℝ≥0∞) (k : ℕ) :
    ∑' f : Fin k → A, ∏ i, q (f i) = (∑' a, q a) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← (Fin.consEquiv fun _ => A).tsum_eq, ENNReal.tsum_prod', pow_succ',
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← ih, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun f => by simp [Fin.consEquiv, Fin.prod_univ_succ]

/-- Probability that `k` events with disjoint supports from a countable family occur together. -/
lemma measure_disjoint_le {A : Type*} [Countable A] (E : A → Set (ι → X)) (S : A → Finset ι)
    (hE : ∀ a, Depends (E a) (S a)) (k : ℕ) :
    Measure.infinitePi ν {ω | ∃ f : Fin k → A,
        Pairwise (fun i j => Disjoint (S (f i)) (S (f j))) ∧ ∀ i, ω ∈ E (f i)}
      ≤ (∑' a, Measure.infinitePi ν (E a)) ^ k := by
  classical
  set μ := Measure.infinitePi ν
  have hsub : {ω | ∃ f : Fin k → A,
        Pairwise (fun i j => Disjoint (S (f i)) (S (f j))) ∧ ∀ i, ω ∈ E (f i)} ⊆
      ⋃ f : Fin k → A, {ω | Pairwise (fun i j => Disjoint (S (f i)) (S (f j)))
        ∧ ∀ i, ω ∈ E (f i)} := by
    rintro ω ⟨f, hf⟩
    exact Set.mem_iUnion.2 ⟨f, hf⟩
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [← ENNReal_tsum_pi_prod]
  refine ENNReal.tsum_le_tsum fun f => ?_
  by_cases hf : Pairwise (fun i j => Disjoint (S (f i)) (S (f j)))
  · have h1 := measure_iInter_of_depends ν Finset.univ (fun i => E (f i)) (fun i => S (f i))
      (fun i _ => hE (f i)) (fun i _ j _ hij => hf hij)
    refine le_trans (measure_mono fun ω hω => ?_) h1.le
    simp only [Set.mem_iInter]
    exact fun i _ => hω.2 i
  · simp [hf]

/-- The law of a coin which shows `true` with probability `t` (clamped to `[0, 1]`). -/
noncomputable def coin (t : ℝ) : Measure Bool :=
  bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one t)

instance (t : ℝ) : IsProbabilityMeasure (coin t) := by unfold coin; infer_instance

lemma coin_true {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : coin t {true} = ENNReal.ofReal t := by
  rw [coin, bernoulliMeasure_apply_of_mem_of_notMem _ (MeasurableSet.singleton _) rfl (by simp),
    Set.projIcc_of_mem _ ⟨h0, h1⟩, ENNReal.ofReal]
  congr 1
  refine NNReal.eq ?_
  change t = max t 0
  exact (max_eq_left h0).symm

lemma coin_false {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : coin t {false} = ENNReal.ofReal (1 - t) := by
  have : ({false} : Set Bool) = {true}ᶜ := by
    ext b; cases b <;> simp
  rw [this, prob_compl_eq_one_sub (MeasurableSet.singleton _), coin_true h0 h1,
    ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one]

/-- The coins with laws `coin (t x)` all show the prescribed faces on a finite set. -/
lemma measure_coins (t : ι → ℝ) (T : Finset ι) (b : ι → Bool) :
    Measure.infinitePi (fun i => coin (t i)) {ω | ∀ x ∈ T, ω x = b x}
      = ∏ x ∈ T, coin (t x) {b x} := by
  have : {ω : ι → Bool | ∀ x ∈ T, ω x = b x} = Set.pi T (fun x => {b x}) := by
    ext ω; simp [Set.pi]
  rw [this, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.singleton _)]

lemma depends_coins (T : Finset ι) (b : ι → Bool) :
    Depends {ω : ι → Bool | ∀ x ∈ T, ω x = b x} T :=
  fun _ _ h hω x hx => (h x hx) ▸ hω x hx

/-- A summable sequence of bad events occurs only finitely often almost surely. -/
lemma ae_eventually_notMem_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : ℕ → Set Ω) (f : ℕ → ℝ) (hf : Summable f) (hle : ∀ᶠ n in Filter.atTop, μ (s n) ≤ ENNReal.ofReal (f n)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in Filter.atTop, ω ∉ s n := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hle
  have hsum : (∑' i, μ (s (i + N))) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' i, ENNReal.ofReal |f (i + N)|) ?_
      (ENNReal.tsum_le_tsum fun i => (hN _ (Nat.le_add_left _ _)).trans
        (ENNReal.ofReal_le_ofReal (le_abs_self _)))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _)
      ((summable_nat_add_iff N).2 hf.abs)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hω
  refine Filter.eventually_atTop.2 ⟨M + N, fun n hn => ?_⟩
  have := hM (n - N) (by omega)
  rwa [show n - N + N = n by omega] at this

/-- The second moment inequality for a finite union of events. -/
lemma sq_sum_le_mul_union {Ω κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (K : Finset κ) (E : κ → Set Ω) (hE : ∀ k ∈ K, MeasurableSet (E k)) :
    (∑ k ∈ K, μ.real (E k)) ^ 2 ≤
      (∑ k ∈ K, ∑ l ∈ K, μ.real (E k ∩ E l)) * μ.real (⋃ k ∈ K, E k) := by
  classical
  set A := ⋃ k ∈ K, E k with hA
  have hAm : MeasurableSet A := K.measurableSet_biUnion hE
  set Y : Ω → ℝ := fun ω => ∑ k ∈ K, (E k).indicator 1 ω with hY
  have hi : ∀ B : Set Ω, MeasurableSet B → Integrable (B.indicator (1 : Ω → ℝ)) μ :=
    fun B hB => (integrable_const (1 : ℝ)).indicator hB
  have h1 : ∫ ω, Y ω ∂μ = ∑ k ∈ K, μ.real (E k) := by
    rw [hY, integral_finsetSum _ (fun k hk => hi _ (hE k hk))]
    exact Finset.sum_congr rfl fun k hk => integral_indicator_one (hE k hk)
  have hsq : (fun ω => Y ω ^ 2) = fun ω => ∑ k ∈ K, ∑ l ∈ K, (E k ∩ E l).indicator 1 ω := by
    ext ω
    rw [sq, hY, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases hk : ω ∈ E k <;> by_cases hl : ω ∈ E l <;> simp [hk, hl]
  have h2i : Integrable (fun ω => Y ω ^ 2) μ := by
    rw [hsq]
    exact integrable_finsetSum _ fun k hk => integrable_finsetSum _ fun l hl =>
      hi _ ((hE k hk).inter (hE l hl))
  have h2 : ∫ ω, Y ω ^ 2 ∂μ = ∑ k ∈ K, ∑ l ∈ K, μ.real (E k ∩ E l) := by
    rw [hsq, integral_finsetSum _ (fun k hk => integrable_finsetSum _ fun l hl =>
      hi _ ((hE k hk).inter (hE l hl)))]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_finsetSum _ (fun l hl => hi _ ((hE k hk).inter (hE l hl)))]
    exact Finset.sum_congr rfl fun l hl => integral_indicator_one ((hE k hk).inter (hE l hl))
  rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ μ.real A) with h0 | h0
  · have : ∑ k ∈ K, μ.real (E k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => le_antisymm ?_ measureReal_nonneg
      rw [h0]
      exact measureReal_mono (Set.subset_biUnion_of_mem (u := E) hk) (measure_ne_top _ _)
    rw [this, ← h0]; simp
  set m := ∑ k ∈ K, μ.real (E k) with hm
  set c := m / μ.real A with hc
  have hYA : ∀ ω, Y ω * A.indicator 1 ω = Y ω := by
    intro ω
    by_cases h : ω ∈ A
    · simp [h]
    · have : Y ω = 0 := Finset.sum_eq_zero fun k hk =>
        Set.indicator_of_notMem (fun hk' => h (Set.mem_biUnion hk hk')) _
      simp [this]
  have h3 : 0 ≤ ∫ ω, (Y ω ^ 2 - 2 * c * Y ω + c ^ 2 * A.indicator 1 ω) ∂μ := by
    refine integral_nonneg fun ω => ?_
    have : Y ω ^ 2 - 2 * c * Y ω + c ^ 2 * A.indicator 1 ω = (Y ω - c * A.indicator 1 ω) ^ 2 := by
      have hAA : A.indicator (1 : Ω → ℝ) ω ^ 2 = A.indicator 1 ω := by
        by_cases h : ω ∈ A <;> simp [h]
      linear_combination 2 * c * hYA ω - c ^ 2 * hAA
    simp only [Pi.zero_apply, this]
    positivity
  have hYi : Integrable Y μ := integrable_finsetSum _ fun k hk => hi _ (hE k hk)
  have hi2 : Integrable (fun ω => 2 * c * Y ω) μ := hYi.const_mul _
  have hi3 : Integrable (fun ω => c ^ 2 * A.indicator 1 ω) μ := (hi A hAm).const_mul _
  have hi12 : Integrable (fun ω => Y ω ^ 2 - 2 * c * Y ω) μ := h2i.sub hi2
  rw [integral_add hi12 hi3, integral_sub h2i hi2, integral_const_mul, integral_const_mul,
    integral_indicator_one hAm, h1, h2] at h3
  have h4 : 2 * c * m - c ^ 2 * μ.real A = m ^ 2 / μ.real A := by
    rw [hc]; field_simp; ring
  have h5 : m ^ 2 / μ.real A ≤ ∑ k ∈ K, ∑ l ∈ K, μ.real (E k ∩ E l) := by linarith
  rwa [div_le_iff₀ h0] at h5

/-- Upper tail for the number of successful coins. -/
lemma measure_many_coins_le (t : ι → ℝ) (h0 : ∀ i, 0 ≤ t i) (h1 : ∀ i, t i ≤ 1) (T : Finset ι)
    (M : ℝ) (hM : ∑ i ∈ T, t i ≤ M) :
    (Measure.infinitePi fun i => coin (t i)).real
        {ω | 2 * M ≤ (T.filter fun i => ω i = true).card} ≤ Real.exp (-(M / 4)) := by
  classical
  set μ := Measure.infinitePi fun i => coin (t i)
  let f : ι → (ι → Bool) → ℝ := fun i ω => if ω i = true then Real.exp 1 else 1
  have hfdep : ∀ i, ∀ ω ω' : ι → Bool, (∀ j ∈ ({i} : Finset ι), ω j = ω' j) → f i ω = f i ω' :=
    fun i ω ω' h => by simp only [f, h i (Finset.mem_singleton_self i)]
  have hprod : ∀ J : Finset ι, ∫ ω, ∏ i ∈ J, f i ω ∂μ = ∏ i ∈ J, ∫ ω, f i ω ∂μ := by
    intro J
    induction J using Finset.induction with
    | empty => simp [μ]
    | insert a J ha ih =>
      simp only [Finset.prod_insert ha]
      rw [← ih]
      refine integral_mul_of_depends (fun i => coin (t i)) _ _ {a} J
        (Finset.disjoint_singleton_left.2 ha) (hfdep a) ?_
      intro ω ω' h
      exact Finset.prod_congr rfl fun i hi => by simp only [f, h i hi]
  have hint : ∀ i, ∫ ω, f i ω ∂μ ≤ Real.exp ((Real.exp 1 - 1) * t i) := by
    intro i
    have hA : {ω : ι → Bool | ω i = true} = {ω | ∀ x ∈ ({i} : Finset ι), ω x = true} := by
      ext; simp
    have hm : MeasurableSet {ω : ι → Bool | ω i = true} := by
      rw [hA]; exact (depends_coins {i} fun _ => true).measurableSet
    have hP : μ.real {ω : ι → Bool | ω i = true} = t i := by
      rw [hA, measureReal_def, measure_coins, Finset.prod_singleton, coin_true (h0 i) (h1 i),
        ENNReal.toReal_ofReal (h0 i)]
    have hf : f i = fun ω => 1 + (Real.exp 1 - 1) * {ω : ι → Bool | ω i = true}.indicator 1 ω := by
      ext ω
      by_cases h : ω i = true <;> simp [f, h]
    have hi : Integrable (fun ω => (Real.exp 1 - 1) *
        {ω : ι → Bool | ω i = true}.indicator (1 : (ι → Bool) → ℝ) ω) μ :=
      ((integrable_const (1 : ℝ)).indicator hm).const_mul _
    have hI : ∫ ω, (1 + (Real.exp 1 - 1) * {ω : ι → Bool | ω i = true}.indicator
        (1 : (ι → Bool) → ℝ) ω) ∂μ = 1 + (Real.exp 1 - 1) * t i := by
      rw [integral_add (integrable_const _) hi, integral_const_mul, integral_indicator_one hm, hP]
      simp
    rw [hf, hI, add_comm]
    exact Real.add_one_le_exp _
  have hfpos : ∀ i ω, 0 < f i ω := fun i ω => by
    simp only [f]; split <;> positivity
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hP : ∫ ω, ∏ i ∈ T, f i ω ∂μ ≤ Real.exp ((Real.exp 1 - 1) * M) := by
    rw [hprod]
    calc ∏ i ∈ T, ∫ ω, f i ω ∂μ ≤ ∏ i ∈ T, Real.exp ((Real.exp 1 - 1) * t i) :=
          Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun ω => (hfpos i ω).le)
            (fun i _ => hint i)
      _ = Real.exp ((Real.exp 1 - 1) * ∑ i ∈ T, t i) := by rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hM (by linarith))
  have hval : ∀ ω, ∏ i ∈ T, f i ω = Real.exp ((T.filter fun i => ω i = true).card) := by
    intro ω
    simp only [f]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, ← Real.exp_nat_mul,
      mul_one]
  have hfi : Integrable (fun ω => ∏ i ∈ T, f i ω) μ := by
    refine Integrable.of_bound (C := Real.exp T.card) ?_ (ae_of_all _ fun ω => ?_)
    · refine (Finset.measurable_prod _ fun i _ => ?_).aestronglyMeasurable
      refine Measurable.ite ?_ measurable_const measurable_const
      exact (measurable_pi_apply (X := fun _ : ι => Bool) i) (MeasurableSet.singleton true)
    · rw [hval, Real.norm_eq_abs, Real.abs_exp]
      exact Real.exp_le_exp.2 (by exact_mod_cast Finset.card_filter_le _ _)
  have hMk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (ae_of_all _ fun ω => (Finset.prod_pos fun i _ => hfpos i ω).le) hfi (Real.exp (2 * M))
  have hsub : μ.real {ω | 2 * M ≤ (T.filter fun i => ω i = true).card} ≤
      μ.real {ω | Real.exp (2 * M) ≤ ∏ i ∈ T, f i ω} := by
    refine measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hval, Real.exp_le_exp]
    exact hω
  have h3 := (mul_le_mul_of_nonneg_left hsub (Real.exp_pos (2 * M)).le).trans (hMk.trans hP)
  have hM0 : 0 ≤ M := (Finset.sum_nonneg fun i _ => h0 i).trans hM
  have h4 : μ.real {ω | 2 * M ≤ (T.filter fun i => ω i = true).card} ≤
      Real.exp ((Real.exp 1 - 1) * M) / Real.exp (2 * M) := by
    rw [le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h3
  refine h4.trans ?_
  rw [← Real.exp_sub, Real.exp_le_exp]
  have := Real.exp_one_lt_d9
  nlinarith

/-- If no `k` members of `V` have pairwise disjoint supports then few points meet all of them. -/
lemma exists_hitting {A : Type*} (V : Set A) (S : A → Finset ℕ) (m k : ℕ)
    (hm : ∀ a ∈ V, (S a).card ≤ m)
    (hk : ¬ ∃ f : Fin k → A, (∀ i, f i ∈ V) ∧ Pairwise fun i j => Disjoint (S (f i)) (S (f j))) :
    ∃ U : Finset ℕ, U.card ≤ k * m ∧ ∀ a ∈ V, (S a).Nonempty → ∃ u ∈ U, u ∈ S a := by
  classical
  by_contra hcon
  push Not at hcon
  have : ∀ n ≤ k, ∃ f : Fin n → A, (∀ i, f i ∈ V) ∧
      Pairwise fun i j => Disjoint (S (f i)) (S (f j)) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ n ih =>
      intro hn
      obtain ⟨f, hfV, hfd⟩ := ih (by omega)
      set U := Finset.univ.biUnion fun i => S (f i) with hU
      have hUc : U.card ≤ k * m := by
        refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_card_nsmul _ _ m fun i _ => hm _ (hfV i)).trans ?_
        simpa using Nat.mul_le_mul_right m (by omega : n ≤ k)
      obtain ⟨a, haV, -, ha⟩ := hcon U hUc
      have hda : ∀ i, Disjoint (S a) (S (f i)) := fun i =>
        Finset.disjoint_left.2 fun u hu hui =>
          ha u (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hui⟩) hu
      refine ⟨Fin.cons a f, fun i => ?_, ?_⟩
      · induction i using Fin.cases with
        | zero => simpa using haV
        | succ i => simpa using hfV i
      · intro i j hij
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact (hij rfl).elim
          | succ j => simpa using hda j
        | succ i =>
          induction j using Fin.cases with
          | zero => simpa using (hda i).symm
          | succ j => simpa using hfd (fun h => hij (by rw [h]))
  exact hk (this k le_rfl)

end ErdosNathansonSimultaneousOrders
