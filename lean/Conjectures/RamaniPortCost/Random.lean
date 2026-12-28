import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.SubGaussian

/-!
# A random subset with many concentrated counts

If finitely many counts are given, each the number of blocks of a disjoint family contained in a
random set, then some set makes all of them close to their expectations.
-/

namespace RamaniPortCost

open Finset MeasureTheory ProbabilityTheory unitInterval

section

variable {E : Type*} [Fintype E] (p : E → I)

/-- The law of a random subset, described by its indicator function. -/
noncomputable def subsetLaw : Measure (E → Bool) :=
  Measure.pi fun e => bernoulliMeasure true false (p e)

instance : IsProbabilityMeasure (subsetLaw p) := by unfold subsetLaw; infer_instance

/-- The event that a block is contained in the random set. -/
def blockEvent (B : Finset E) : Set (E → Bool) := {ω | ∀ e ∈ B, ω e = true}

theorem measurableSet_blockEvent (B : Finset E) : MeasurableSet (blockEvent B) :=
  (Set.toFinite _).measurableSet

theorem subsetLaw_blockEvent (B : Finset E) :
    subsetLaw p (blockEvent B) = ∏ e ∈ B, (toNNReal (p e) : ENNReal) := by
  classical
  have h : blockEvent B = Set.pi Set.univ fun e => if e ∈ B then {true} else Set.univ := by
    ext ω
    simp only [blockEvent, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    refine forall_congr' fun e => ?_
    split_ifs with h <;> simp [h]
  rw [h, subsetLaw, Measure.pi_pi, ← prod_subset (subset_univ B)]
  · refine prod_congr rfl fun e he => ?_
    rw [ite_eq_left he]
    exact bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by simp)
  · intro e _ he
    rw [ite_eq_right he]
    exact measure_univ

theorem blockEvent_real (B : Finset E) :
    (subsetLaw p).real (blockEvent B) = ∏ e ∈ B, (p e : ℝ) := by
  rw [measureReal_def, subsetLaw_blockEvent, ENNReal.toReal_prod]
  rfl

theorem iIndepSet_blockEvent {ι : Type*} (B : ι → Finset E)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) :
    iIndepSet (fun i => blockEvent (B i)) (subsetLaw p) := by
  classical
  rw [iIndepSet_iff_meas_biInter fun i => measurableSet_blockEvent _]
  intro S
  have : ⋂ i ∈ S, blockEvent (B i) = blockEvent (S.biUnion B) := by
    ext ω
    simp only [blockEvent, Set.mem_iInter, Set.mem_ofPred_eq, mem_biUnion]
    exact ⟨fun h e ⟨i, hi, he⟩ => h i hi e he, fun h i hi e he => h e ⟨i, hi, he⟩⟩
  rw [this, subsetLaw_blockEvent, prod_biUnion fun i _ j _ hij => hB hij]
  exact prod_congr rfl fun i _ => (subsetLaw_blockEvent p _).symm

open Classical in
/-- Hoeffding's inequality for one count. -/
theorem count_tail {m : ℕ} (B : Fin m → Finset E)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) {n ε : ℝ} (hn : 0 < n) (hmn : m ≤ n)
    (hε : 0 < ε) :
    (subsetLaw p).real {ω | ε * n ≤ |((univ.filter fun y => ω ∈ blockEvent (B y)).card : ℝ) -
      ∑ y, ∏ e ∈ B y, (p e : ℝ)|} ≤ 2 * Real.exp (-(2 * ε ^ 2 * n)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : ¬ε * n ≤ 0 := not_le.2 (mul_pos hε hn)
    simp [this, (Real.exp_pos _).le]
  set μ := subsetLaw p
  let X : Fin m → (E → Bool) → ℝ := fun y => (blockEvent (B y)).indicator fun _ => 1
  have hXm : ∀ y, Measurable (X y) := fun y =>
    measurable_const.indicator (measurableSet_blockEvent _)
  have hind : iIndepFun X μ := (iIndepSet_blockEvent p B hB).iIndepFun_indicator
  have hmean : ∀ y, μ[X y] = ∏ e ∈ B y, (p e : ℝ) := fun y => by
    rw [← blockEvent_real]
    simp only [X]
    rw [integral_indicator (measurableSet_blockEvent _)]
    simp [measureReal_def, μ]
  have hsub : ∀ y, HasSubgaussianMGF (fun ω => X y ω - μ[X y]) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ :=
    fun y => hasSubgaussianMGF_of_mem_Icc (hXm y).aemeasurable (ae_of_all _ fun ω => by
      simp only [X, Set.indicator_apply]; split_ifs <;> simp)
  have hind' : iIndepFun (fun y ω => X y ω - μ[X y]) μ :=
    hind.comp (fun y (x : ℝ) => x - ∫ ω, X y ω ∂μ) fun y => measurable_id.sub_const _
  have hind'' : iIndepFun (fun y ω => -(X y ω - μ[X y])) μ :=
    hind'.comp (fun _ (x : ℝ) => -x) fun _ => measurable_neg
  have hεn : 0 ≤ ε * n := (mul_pos hε hn).le
  have h1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind' (s := univ) (fun y _ => hsub y) hεn
  have h2 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind'' (s := univ) (fun y _ => (hsub y).neg) hεn
  have hexp : Real.exp (-(ε * n) ^ 2 / (2 * ((∑ _y : Fin m, (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ)))
      ≤ Real.exp (-(2 * ε ^ 2 * n)) := by
    apply Real.exp_le_exp.2
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have : ((∑ _y : Fin m, (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ) = m / 4 := by
      simp; ring
    rw [this, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hmn (by positivity : 0 ≤ ε ^ 2 * n)
    linarith
  have hcount : ∀ ω, ((univ.filter fun y => ω ∈ blockEvent (B y)).card : ℝ) -
      ∑ y, ∏ e ∈ B y, (p e : ℝ) = ∑ y, (X y ω - μ[X y]) := by
    intro ω
    rw [sum_sub_distrib, sum_congr rfl fun y _ => hmean y]
    congr 1
    simp only [X, Set.indicator_apply]
    rw [sum_boole]
  calc _ ≤ μ.real ({ω | ε * n ≤ ∑ y, (X y ω - μ[X y])} ∪ {ω | ε * n ≤ ∑ y, -(X y ω - μ[X y])}) := by
        refine measureReal_mono (fun ω hω => ?_)
        simp only [Set.mem_ofPred_eq, hcount] at hω
        rcases le_abs.1 hω with h | h
        · exact Or.inl h
        · refine Or.inr ?_
          simp only [Set.mem_ofPred_eq, sum_neg_distrib]
          exact h
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

end

open Classical in
/-- Some subset makes all the counts close to their expectations. -/
theorem exists_concentrated {E κ : Type*} [Fintype E] [Fintype κ] (p : E → ℝ)
    (h0 : ∀ e, 0 ≤ p e) (h1 : ∀ e, p e ≤ 1) {n ε : ℝ} (hn : 0 < n) (hε : 0 < ε) (m : κ → ℕ)
    (hm : ∀ k, m k ≤ n) (B : ∀ k, Fin (m k) → Finset E)
    (hB : ∀ k, Pairwise fun i j => Disjoint (B k i) (B k j))
    (hsmall : 2 * Fintype.card κ * Real.exp (-(2 * ε ^ 2 * n)) < 1) :
    ∃ F : Finset E, ∀ k, |((univ.filter fun y => B k y ⊆ F).card : ℝ) -
      ∑ y, ∏ e ∈ B k y, p e| < ε * n := by
  let q : E → I := fun e => ⟨p e, h0 e, h1 e⟩
  let bad : κ → Set (E → Bool) := fun k => {ω | ε * n ≤
    |((univ.filter fun y => ω ∈ blockEvent (B k y)).card : ℝ) - ∑ y, ∏ e ∈ B k y, (q e : ℝ)|}
  have hbad : (subsetLaw q).real (⋃ k, bad k) < 1 := by
    refine (measureReal_iUnion_fintype_le _).trans_lt ?_
    refine (sum_le_sum fun k _ => count_tail q (B k) (hB k) hn (hm k) hε).trans_lt ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    linarith
  obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ ⋃ k, bad k := by
    by_contra hall
    push Not at hall
    rw [Set.eq_univ_of_forall hall] at hbad
    simp at hbad
  refine ⟨univ.filter fun e => ω e = true, fun k => ?_⟩
  have h : ω ∉ bad k := fun h => hω (Set.mem_iUnion.2 ⟨k, h⟩)
  simp only [bad, Set.mem_ofPred_eq, not_le] at h
  convert h using 6
  simp [blockEvent, subset_iff]

end RamaniPortCost
