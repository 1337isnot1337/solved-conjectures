import Conjectures.ErdosTuranConjugacyClassOrders.Exponents
import Conjectures.ErdosTuranConjugacyClassOrders.ProductTV
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Poisson approximation for independent rare events in disjoint cells
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ErdosTuranConjugacyClassOrders

lemma poisson_shift_aux (a c : ℝ≥0) (E : Set ℕ) :
    |(poissonMeasure a).real E - (poissonMeasure (a + c)).real E| ≤ c := by
  have hadd : Measurable fun x : ℕ × ℕ => x.1 + x.2 := measurable_fst.add measurable_snd
  have h1 : (poissonMeasure (a + c)).real E =
      ((poissonMeasure a).prod (poissonMeasure c)).real {x | x.1 + x.2 ∈ E} := by
    rw [← poissonMeasure_conv_poissonMeasure, Measure.conv, map_measureReal_apply hadd .of_discrete]
    rfl
  have h2 : (poissonMeasure a).real E =
      ((poissonMeasure a).prod (poissonMeasure c)).real {x | x.1 ∈ E} := by
    have : {x : ℕ × ℕ | x.1 ∈ E} = E ×ˢ Set.univ := by ext; simp
    rw [this, measureReal_prod_prod]; simp
  have h3 : ((poissonMeasure a).prod (poissonMeasure c)).real {x | x.2 ≠ 0} ≤ c := by
    have : {x : ℕ × ℕ | x.2 ≠ 0} = Set.univ ×ˢ {0}ᶜ := by ext; simp
    rw [this, measureReal_prod_prod, probReal_univ, one_mul,
      probReal_compl_eq_one_sub (measurableSet_singleton 0), poissonMeasure_real_singleton]
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    linarith [add_one_le_exp (-(c : ℝ))]
  set P := (poissonMeasure a).prod (poissonMeasure c)
  have s1 : {x : ℕ × ℕ | x.1 ∈ E} ⊆ {x | x.1 + x.2 ∈ E} ∪ {x | x.2 ≠ 0} := fun x h => by
    by_cases h0 : x.2 = 0
    · left; simpa [h0] using h
    · exact Or.inr h0
  have s2 : {x : ℕ × ℕ | x.1 + x.2 ∈ E} ⊆ {x | x.1 ∈ E} ∪ {x | x.2 ≠ 0} := fun x h => by
    by_cases h0 : x.2 = 0
    · left; simpa [h0] using h
    · exact Or.inr h0
  have h5 := (measureReal_mono (μ := P) s1).trans (measureReal_union_le _ _)
  have h6 := (measureReal_mono (μ := P) s2).trans (measureReal_union_le _ _)
  rw [h1, h2, abs_le]; constructor <;> linarith

/-- Poisson laws with close means are close. -/
lemma poisson_shift (a b : ℝ≥0) (E : Set ℕ) :
    |(poissonMeasure a).real E - (poissonMeasure b).real E| ≤ |(a : ℝ) - b| := by
  rcases le_total a b with h | h
  · obtain ⟨c, rfl⟩ := exists_add_of_le h
    refine (poisson_shift_aux a c E).trans ?_
    rw [NNReal.coe_add, sub_add_cancel_left, abs_neg]; exact le_abs_self _
  · obtain ⟨c, rfl⟩ := exists_add_of_le h
    rw [abs_sub_comm]
    refine (poisson_shift_aux b c E).trans ?_
    rw [NNReal.coe_add, add_sub_cancel_left]; exact le_abs_self _

open Classical in
/-- The indicator of a set of naturals. -/
noncomputable def ind (s : Set ℕ) (j : ℕ) : ℕ := if j ∈ s then 1 else 0

/-- An indicator is close to a Poisson variable with the same mean. -/
lemma ind_poisson (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (s : Set ℕ) (E : Set ℕ) :
    |(ρ.map (ind s)).real E - (poissonMeasure (ρ.real s).toNNReal).real E| ≤ ρ.real s ^ 2 := by
  classical
  set q := ρ.real s with hq
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hq1 : q ≤ 1 := measureReal_le_one
  have hqc : ((q.toNNReal : ℝ≥0) : ℝ) = q := Real.coe_toNNReal q hq0
  have hP : IsProbabilityMeasure (ρ.map (ind s)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 inferInstance
  have hsc : ρ.real sᶜ = 1 - q := probReal_compl_eq_one_sub (Set.to_countable s).measurableSet
  have hexp := add_one_le_exp (-q)
  have key : ∀ F : Set ℕ, (ρ.map (ind s)).real F - (poissonMeasure q.toNNReal).real F ≤ q ^ 2 := by
    intro F
    rw [map_measureReal_apply (measurable_of_countable _) .of_discrete]
    have hle : (poissonMeasure q.toNNReal).real (F ∩ {0, 1}) ≤
        (poissonMeasure q.toNNReal).real F := measureReal_mono Set.inter_subset_left
    have h0 : (poissonMeasure q.toNNReal).real {0} = exp (-q) := by
      rw [poissonMeasure_real_singleton, hqc]; simp
    have h1 : (poissonMeasure q.toNNReal).real {1} = exp (-q) * q := by
      rw [poissonMeasure_real_singleton, hqc]; simp
    have h01 : (poissonMeasure q.toNNReal).real {0, 1} = exp (-q) + exp (-q) * q := by
      rw [← h1, ← h0, Set.insert_eq, measureReal_union (by simp) (measurableSet_singleton 1)]
    by_cases a0 : 0 ∈ F <;> by_cases a1 : 1 ∈ F
    · have e1 : ind s ⁻¹' F = Set.univ := by
        ext j; simp only [Set.mem_preimage, ind, Set.mem_univ, iff_true]; split_ifs <;> assumption
      have e2 : F ∩ {0, 1} = {0, 1} := by
        rw [Set.inter_eq_right]; rintro j (rfl | rfl) <;> assumption
      rw [e2, h01] at hle
      rw [e1, probReal_univ]; nlinarith
    · have e1 : ind s ⁻¹' F = sᶜ := by
        ext j; simp only [Set.mem_preimage, ind, Set.mem_compl_iff]; split_ifs with h <;> simp [*]
      have e2 : F ∩ {0, 1} = {0} := by
        ext j; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1, rfl | rfl⟩
          · rfl
          · exact absurd h1 a1
        · rintro rfl; exact ⟨a0, Or.inl rfl⟩
      rw [e2, h0] at hle
      rw [e1, hsc]; nlinarith
    · have e1 : ind s ⁻¹' F = s := by
        ext j; simp only [Set.mem_preimage, ind]; split_ifs with h <;> simp [*]
      have e2 : F ∩ {0, 1} = {1} := by
        ext j; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1, rfl | rfl⟩
          · exact absurd h1 a0
          · rfl
        · rintro rfl; exact ⟨a1, Or.inr rfl⟩
      rw [e2, h1] at hle
      rw [e1, ← hq]; nlinarith
    · have e1 : ind s ⁻¹' F = ∅ := by
        ext j; simp only [Set.mem_preimage, ind, Set.mem_empty_iff_false, iff_false]
        split_ifs <;> assumption
      rw [e1, measureReal_empty]
      have : 0 ≤ (poissonMeasure q.toNNReal).real F := measureReal_nonneg
      nlinarith
  rw [abs_le]
  refine ⟨?_, key E⟩
  have h := key Eᶜ
  rw [probReal_compl_eq_one_sub .of_discrete, probReal_compl_eq_one_sub .of_discrete] at h
  linarith

/-- A sum of independent Poisson coordinates. -/
lemma pi_poisson_sum {ι : Type*} [Fintype ι] (b : ι → ℝ≥0) (E : Set ℕ) :
    (Measure.pi fun i => poissonMeasure (b i)).real {h | ∑ i, h i ∈ E} =
      (poissonMeasure (∑ i, b i)).real E := by
  classical
  have hind : iIndepFun (fun i (ω : ι → ℕ) => ω i) (Measure.pi fun i => poissonMeasure (b i)) :=
    iIndepFun_pi (X := fun _ x => x) fun _ => measurable_id.aemeasurable
  have hlaw : ∀ i, HasLaw (fun ω : ι → ℕ => ω i) (poissonMeasure (b i))
      (Measure.pi fun i => poissonMeasure (b i)) := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable, by
      have := (measurePreserving_eval (fun i => poissonMeasure (b i)) i).map_eq
      exact this⟩
  have hsum : ∀ S : Finset ι, HasLaw (∑ i ∈ S, fun ω : ι → ℕ => ω i)
      (poissonMeasure (∑ i ∈ S, b i)) (Measure.pi fun i => poissonMeasure (b i)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h0 : poissonMeasure 0 = Measure.dirac 0 := by
        refine Measure.ext_of_singleton fun k => ?_
        cases k <;> simp [poissonMeasure_singleton]
      simp only [Finset.sum_empty, h0]
      exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ => rfl)
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (hind.indepFun_finsetSum_of_notMem (fun i => measurable_pi_apply i) hi).symm
        |>.hasLaw_add_poissonMeasure (hlaw i) ih
  have h := hsum Finset.univ
  rw [← h.map_eq, map_measureReal_apply (measurable_of_countable _) .of_discrete]
  congr 1
  ext ω; simp

/-- The number of `p ∈ A` whose coordinate lies in `s`. -/
noncomputable def cellCount (A : Finset ℕ) (s : Set ℕ) (ω : ℕ → ℕ) : ℕ := ∑ p ∈ A, ind s (ω p)

section
variable (ρ : ℕ → Measure ℕ) [∀ k, IsProbabilityMeasure (ρ k)]

lemma coord_indep : iIndepFun (fun (k : ℕ) (ω : ℕ → ℕ) => ω k) (Measure.infinitePi ρ) :=
  iIndepFun_infinitePi (P := ρ) (X := fun _ x => x) fun _ => measurable_id

/-- One cell. -/
lemma cell_poisson (A : Finset ℕ) (s : Set ℕ) (l : ℝ≥0) (E : Set ℕ) :
    |(Measure.infinitePi ρ).real {ω | cellCount A s ω ∈ E} - (poissonMeasure l).real E| ≤
      ∑ p ∈ A, (ρ p).real s ^ 2 + |∑ p ∈ A, (ρ p).real s - l| := by
  classical
  have hindep : iIndepFun (fun (p : A) (ω : ℕ → ℕ) => ind s (ω p)) (Measure.infinitePi ρ) :=
    ((coord_indep ρ).precomp (g := fun p : A => (p : ℕ)) Subtype.val_injective).comp
      (fun _ => ind s) fun _ => measurable_of_countable _
  have hm : ∀ p : ℕ, Measurable fun ω : ℕ → ℕ => ind s (ω p) := fun p =>
    (measurable_of_countable (ind s)).comp (measurable_pi_apply p)
  have hmap := iIndepFun.map_fun_eq_pi_map (fun p : A => (hm p).aemeasurable) hindep
  have hl : ∀ p : ℕ, (Measure.infinitePi ρ).map (fun ω => ind s (ω p)) = (ρ p).map (ind s) := by
    intro p
    have h := Measure.map_map (μ := Measure.infinitePi ρ) (g := ind s)
      (f := fun ω : ℕ → ℕ => ω p) (measurable_of_countable _) (measurable_pi_apply p)
    rw [Measure.infinitePi_map_eval ρ p] at h
    exact h.symm
  have h1 : (Measure.infinitePi ρ).real {ω | cellCount A s ω ∈ E} =
      (Measure.pi fun p : A => (ρ p).map (ind s)).real {h | ∑ p, h p ∈ E} := by
    simp_rw [← hl]
    rw [← hmap, map_measureReal_apply (measurable_pi_iff.2 fun p : A => hm p)
      (Set.to_countable _).measurableSet]
    congr 1
    ext ω
    simp only [cellCount, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [← Finset.sum_coe_sort A]
  have hprob : ∀ p : A, IsProbabilityMeasure ((ρ p).map (ind s)) := fun p =>
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 inferInstance
  have h2 := pi_tv (fun p : A => (ρ p).map (ind s))
    (fun p : A => poissonMeasure ((ρ p).real s).toNNReal) (fun p => (ρ p).real s ^ 2)
    (fun p F => ind_poisson (ρ p) s F) {h | ∑ p, h p ∈ E}
  rw [pi_poisson_sum, ← h1, Finset.sum_coe_sort A fun p => (ρ p).real s ^ 2] at h2
  have h3 := poisson_shift (∑ p : A, ((ρ p).real s).toNNReal) l E
  have e : ((∑ p : A, ((ρ p).real s).toNNReal : ℝ≥0) : ℝ) = ∑ p ∈ A, (ρ p).real s := by
    rw [NNReal.coe_sum, ← Finset.sum_coe_sort A]
    exact Finset.sum_congr rfl fun p _ => Real.coe_toNNReal _ measureReal_nonneg
  rw [e] at h3
  exact (abs_sub_le _ _ _).trans (add_le_add h2 h3)

/-- Counts in disjoint cells are jointly close to independent Poisson variables. -/
theorem cells_poisson {κ : Type*} [Fintype κ] (A : κ → Finset ℕ)
    (hA : ∀ c d, c ≠ d → Disjoint (A c) (A d)) (s : κ → Set ℕ) (l : κ → ℝ≥0) (E : Set (κ → ℕ)) :
    |(Measure.infinitePi ρ).real {ω | (fun c => cellCount (A c) (s c) ω) ∈ E} -
      (Measure.pi fun c => poissonMeasure (l c)).real E| ≤
      ∑ c, (∑ p ∈ A c, (ρ p).real (s c) ^ 2 + |∑ p ∈ A c, (ρ p).real (s c) - l c|) := by
  classical
  have hdep : ∀ c, DepOn (A c) (cellCount (A c) (s c)) := fun c ω ω' h =>
    Finset.sum_congr rfl fun p hp => by rw [h p hp]
  have hind := blocks_indep (coord_indep ρ) A _ hdep hA
  have hm : ∀ c, Measurable (cellCount (A c) (s c)) := fun c => (hdep c).measurable
  have hmap := iIndepFun.map_fun_eq_pi_map (fun c => (hm c).aemeasurable) hind
  have hprob : ∀ c, IsProbabilityMeasure ((Measure.infinitePi ρ).map (cellCount (A c) (s c))) :=
    fun c => (Measure.isProbabilityMeasure_map_iff (hm c).aemeasurable).2 inferInstance
  have h1 : (Measure.infinitePi ρ).real {ω | (fun c => cellCount (A c) (s c) ω) ∈ E} =
      (Measure.pi fun c => (Measure.infinitePi ρ).map (cellCount (A c) (s c))).real E := by
    rw [← hmap, map_measureReal_apply (measurable_pi_iff.2 hm) (Set.to_countable _).measurableSet]
    rfl
  rw [h1]
  refine pi_tv _ _ _ (fun c F => ?_) E
  rw [map_measureReal_apply (hm c) .of_discrete]
  exact cell_poisson ρ (A c) (s c) (l c) F

end

end ErdosTuranConjugacyClassOrders
