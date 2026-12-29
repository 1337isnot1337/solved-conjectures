import Conjectures.ErdosTuranConjugacyClassOrders.Local
import Conjectures.ErdosTuranConjugacyClassOrders.Mean

/-!
# The conditioning estimate

For a finite set `A` of sizes, the multiplicities `(G_k)_{k ∈ A}` of a uniform partition of `n`
are within `O(δ + √t)` in total variation of independent geometric variables.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory

namespace ErdosTuranConjugacyClassOrders

/-- `δ = t #(A ∩ [1, 2/t]) + t³ ∑_{k ∈ A} Var(k G_k)`. -/
noncomputable def delta (t : ℝ) (A : Finset ℕ) : ℝ :=
  t * ((A.filter fun k : ℕ => (k : ℝ) ≤ 2 / t).card : ℝ) + t ^ 3 * ∑ k ∈ A, varW t k

lemma delta_nonneg {t : ℝ} (ht : 0 < t) (A : Finset ℕ) : 0 ≤ delta t A := by
  have : 0 ≤ ∑ k ∈ A, varW t k := Finset.sum_nonneg fun k _ => varW_nonneg k
  unfold delta; positivity

section
variable {t : ℝ} (ht : 0 < t)
include ht

lemma dense_sdiff {A : Finset ℕ} (hA : delta t A ≤ 1 / 1000) {N : ℕ} (hN : ⌊2 / t⌋₊ ≤ N) :
    Dense t (Finset.Icc 1 N \ A) := by
  refine ⟨by simp, ?_⟩
  have h1 : (Finset.Icc 1 ⌊2 / t⌋₊).filter (· ∉ Finset.Icc 1 N \ A) ⊆
      A.filter fun k : ℕ => (k : ℝ) ≤ 2 / t := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff, not_and, not_not] at hk ⊢
    exact ⟨hk.2 ⟨hk.1.1, hk.1.2.trans hN⟩, (Nat.le_floor_iff (by positivity)).1 hk.1.2⟩
  have h2 : (((Finset.Icc 1 ⌊2 / t⌋₊).filter (· ∉ Finset.Icc 1 N \ A)).card : ℝ) ≤
      ((A.filter fun k : ℕ => (k : ℝ) ≤ 2 / t).card : ℝ) := by exact_mod_cast Finset.card_le_card h1
  have h3 : 0 ≤ ∑ k ∈ A, varW t k := Finset.sum_nonneg fun k _ => varW_nonneg k
  have h4 : t * ((A.filter fun k : ℕ => (k : ℝ) ≤ 2 / t).card : ℝ) ≤ 1 / 1000 := by
    unfold delta at hA
    have : 0 ≤ t ^ 3 * ∑ k ∈ A, varW t k := by positivity
    linarith
  refine h2.trans ?_
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma dense_Icc {N : ℕ} (hN : ⌊2 / t⌋₊ ≤ N) : Dense t (Finset.Icc 1 N) := by
  have h := dense_sdiff (A := ∅) ht (by simp [delta]) hN
  simpa using h

/-- Union bound for occupied sizes. -/
lemma occupied_le (K : Set ℕ) (h0 : 0 ∉ K) (hs : Summable fun k : ℕ =>
    Set.indicator K (fun k => exp (-(t * k))) k) :
    (model t).real {ω | ∃ k ∈ K, ω k ≠ 0} ≤ ∑' k, Set.indicator K (fun k => exp (-(t * k))) k := by
  have h1 : {ω : ℕ → ℕ | ∃ k ∈ K, ω k ≠ 0} = ⋃ k, {ω | k ∈ K ∧ ω k ≠ 0} := by ext; simp
  have h2 : ∀ k, (model t) {ω : ℕ → ℕ | k ∈ K ∧ ω k ≠ 0} =
      ENNReal.ofReal (Set.indicator K (fun k => exp (-(t * k))) k) := by
    intro k
    by_cases hk : k ∈ K
    · rw [Set.indicator_of_mem hk, ← model_occupied ht (fun h => h0 (h ▸ hk)), measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
      simp [hk]
    · rw [Set.indicator_of_notMem hk]; simp [hk]
  rw [measureReal_def, h1]
  have h3 := measure_iUnion_le (μ := model t) fun k => {ω : ℕ → ℕ | k ∈ K ∧ ω k ≠ 0}
  simp_rw [h2] at h3
  have hnn : ∀ k, 0 ≤ Set.indicator K (fun k => exp (-(t * k))) k :=
    fun k => Set.indicator_nonneg (fun _ _ => (exp_pos _).le) k
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs] at h3
  exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hnn) h3

lemma summable_exp_nat : Summable fun k : ℕ => exp (-(t * k)) := by
  rw [← summable_nat_add_iff 1]
  exact (summable_exp_mul ht).congr fun j => by congr 1; ring

lemma summable_indicator (K : Set ℕ) : Summable fun k : ℕ =>
    Set.indicator K (fun k => exp (-(t * k))) k :=
  (summable_exp_nat ht).indicator K

lemma model_zero : (model t).real {ω | ω 0 ≠ 0} = 0 := by
  have hm : MeasurableSet {ω : ℕ → ℕ | ω 0 = 0} :=
    (measurable_pi_apply 0) (measurableSet_singleton 0)
  have h : (model t).real {ω | ω 0 = 0} = 1 := by
    rw [← geom_singleton_zero ht, ← Measure.infinitePi_map_eval
      (fun k => geometricMeasure (succProb t k)) 0, map_measureReal_apply (by fun_prop) (by simp)]
    rfl
  change (model t).real {ω | ω 0 = 0}ᶜ = 0
  rw [probReal_compl_eq_one_sub hm, h, sub_self]

/-- The truncated size variable approximates the event `S = n` from above. -/
lemma sizeSet_ge {n N : ℕ} (_ : n ≤ N) :
    (model t).real {ω | (wsum (Finset.Icc 1 N) ω : ℤ) = (n : ℤ)} -
      ∑' k, Set.indicator {k : ℕ | N < k} (fun k => exp (-(t * k))) k ≤
      (model t).real (sizeSet n) := by
  have h1 : {ω | (wsum (Finset.Icc 1 N) ω : ℤ) = (n : ℤ)} ⊆
      sizeSet n ∪ ({ω | ∃ k ∈ {k : ℕ | N < k}, ω k ≠ 0} ∪ {ω | ω 0 ≠ 0}) := by
    intro ω hω
    by_cases h : ω ∈ ({ω | ∃ k ∈ {k : ℕ | N < k}, ω k ≠ 0} ∪ {ω | ω 0 ≠ 0} : Set (ℕ → ℕ))
    · exact Or.inr h
    · left
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_not] at h
      obtain ⟨μ, hμ⟩ := exists_mult (n := n) (N := N) ω (fun k hk => by
        rw [Finset.mem_Icc] at hk
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · exact h.2
        · exact h.1 k (by omega)) (by exact_mod_cast hω)
      exact ⟨μ, hμ⟩
  have h2 := measureReal_mono (μ := model t) h1
  have h3 := measureReal_union_le (μ := model t) (sizeSet n)
    ({ω | ∃ k ∈ {k : ℕ | N < k}, ω k ≠ 0} ∪ {ω | ω 0 ≠ 0})
  have h4 := measureReal_union_le (μ := model t) {ω | ∃ k ∈ {k : ℕ | N < k}, ω k ≠ 0}
    {ω | ω 0 ≠ 0}
  have h5 := occupied_le ht {k : ℕ | N < k} (by simp) (summable_indicator ht _)
  rw [model_zero ht] at h4
  linarith

lemma tail_eventually {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    ∑' k, Set.indicator {k : ℕ | N < k} (fun k => exp (-(t * k))) k ≤ ε := by
  have h := (summable_exp_nat ht).hasSum.tendsto_sum_nat
  have h2 := (tendsto_add_atTop_iff_nat 1).2 h
  filter_upwards [h2.eventually (Metric.ball_mem_nhds _ hε)] with N hN
  have h3 : ∑' k, Set.indicator {k : ℕ | N < k} (fun k => exp (-(t * k))) k =
      ∑' k : ℕ, exp (-(t * k)) - ∑ k ∈ Finset.range (N + 1), exp (-(t * k)) := by
    rw [eq_sub_iff_add_eq, ← (summable_indicator ht _).sum_add_tsum_nat_add (N + 1),
      ← (summable_exp_nat ht).sum_add_tsum_nat_add (N + 1)]
    have h4 : ∑ k ∈ Finset.range (N + 1),
        Set.indicator {k : ℕ | N < k} (fun k => exp (-(t * k))) k = 0 :=
      Finset.sum_eq_zero fun k hk => Set.indicator_of_notMem (by
        have := Finset.mem_range.1 hk; simp; omega) _
    rw [h4, zero_add, add_comm]
    congr 1
    refine tsum_congr fun k => Set.indicator_of_mem (by simp; omega) _
  rw [h3]
  have := abs_lt.1 hN
  linarith [this.1]

omit ht in
/-- Conditioning costs at most the largest likelihood ratio. -/
lemma joint_le {A I : Finset ℕ} (hd : Disjoint A I) {n : ℕ} {M : ℝ}
    (hM : ∀ m : ℤ, (model t).real {ω | (wsum I ω : ℤ) = m} ≤ M)
    (hS : ∀ ω ∈ sizeSet n, wsum A ω + wsum I ω = n) (E : Set (A → ℕ)) :
    (model t).real ({ω | (fun k : A => ω k) ∈ E} ∩ sizeSet n) ≤
      M * (model t).real {ω | (fun k : A => ω k) ∈ E} := by
  have hM0 : 0 ≤ M := measureReal_nonneg.trans (hM 0)
  set U : (ℕ → ℕ) → (A → ℕ) := fun ω k => ω k with hU
  have hUm : Measurable U := by fun_prop
  let s : (A → ℕ) → ℤ := fun g => ∑ k : A, (k : ℕ) * g k
  have hind : IndepFun U (fun ω => (wsum I ω : ℤ)) (model t) := by
    have h := (model_iIndepFun t).indepFun_finset A I hd (fun k => measurable_pi_apply k)
    have h2 := h.comp (φ := id) (ψ := fun g : I → ℕ => ((∑ k : I, (k : ℕ) * g k : ℕ) : ℤ))
      measurable_id (measurable_of_countable _)
    have e : (fun ω => (wsum I ω : ℤ)) =
        (fun g : I → ℕ => ((∑ k : I, (k : ℕ) * g k : ℕ) : ℤ)) ∘ fun ω (i : I) => ω i := by
      funext ω
      simp only [Function.comp, wsum]
      rw [Finset.sum_coe_sort I fun k => k * ω k]
    rw [e]; exact h2
  have hsub : {ω | U ω ∈ E} ∩ sizeSet n ⊆
      ⋃ g ∈ E, (U ⁻¹' {g} ∩ {ω | (wsum I ω : ℤ) = n - s g}) := by
    rintro ω ⟨h1, h2⟩
    simp only [Set.mem_iUnion]
    refine ⟨U ω, h1, rfl, ?_⟩
    have h3 := hS ω h2
    have h4 : s (U ω) = (wsum A ω : ℤ) := by
      simp only [s, wsum, hU]
      push_cast
      exact Finset.sum_coe_sort A fun k => (k : ℤ) * (ω k : ℤ)
    change (wsum I ω : ℤ) = n - s (U ω)
    rw [h4]; omega
  have hEc : E.Countable := Set.to_countable E
  have hpt : ∀ g, (model t) (U ⁻¹' {g} ∩ {ω | (wsum I ω : ℤ) = n - s g}) ≤
      ENNReal.ofReal M * (model t) (U ⁻¹' {g}) := by
    intro g
    have h1 := hind.measure_inter_preimage_eq_mul {g} {((n : ℤ) - s g)}
      (measurableSet_singleton _) (measurableSet_singleton _)
    have h2 : (fun ω => (wsum I ω : ℤ)) ⁻¹' {((n : ℤ) - s g)} =
      {ω | (wsum I ω : ℤ) = n - s g} := rfl
    rw [h2] at h1
    rw [h1, mul_comm]
    gcongr
    rw [← ENNReal.ofReal_toReal (measure_ne_top (model t) {ω | (wsum I ω : ℤ) = n - s g})]
    exact ENNReal.ofReal_le_ofReal (hM _)
  have hmain : (model t) ({ω | U ω ∈ E} ∩ sizeSet n) ≤
      ENNReal.ofReal M * (model t) {ω | U ω ∈ E} := by
    calc _ ≤ (model t) (⋃ g ∈ E, (U ⁻¹' {g} ∩ {ω | (wsum I ω : ℤ) = n - s g})) :=
          measure_mono hsub
      _ ≤ ∑' g : E, (model t) (U ⁻¹' {(g : A → ℕ)} ∩ {ω | (wsum I ω : ℤ) = n - s g}) :=
          measure_biUnion_le _ hEc _
      _ ≤ ∑' g : E, ENNReal.ofReal M * (model t) (U ⁻¹' {(g : A → ℕ)}) :=
          ENNReal.tsum_le_tsum fun g => hpt g
      _ = ENNReal.ofReal M * (model t) {ω | U ω ∈ E} := by
          rw [ENNReal.tsum_mul_left, ← measure_biUnion hEc (fun a _ b _ hab =>
            Set.disjoint_left.2 fun ω h1 h2 => hab (h1.symm.trans h2))
            fun g _ => hUm (measurableSet_singleton g)]
          congr 2; ext ω; simp
  rw [measureReal_def, measureReal_def]
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hmain
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0] at this

end

end ErdosTuranConjugacyClassOrders
