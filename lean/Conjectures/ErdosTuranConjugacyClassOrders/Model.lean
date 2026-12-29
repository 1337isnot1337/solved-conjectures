import Conjectures.ErdosTuranConjugacyClassOrders.Euler
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-!
# The geometric model for partitions

Independent multiplicities `G_k` with `P(G_k = j) = (1 - e^{-tk}) e^{-tkj}`. Every vector of
multiplicities of a partition of `n` has mass `D(t) e^{-tn}`, so conditioning on total size `n`
gives the uniform partition of `n`.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory

namespace ErdosTuranConjugacyClassOrders

/-- Success parameter `1 - e^{-tk}` of the geometric law of `G_k` (and `1` for `k = 0`). -/
noncomputable def succProb (t : ℝ) (k : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (if k = 0 then 1 else 1 - exp (-(t * k)))

lemma succProb_zero (t : ℝ) : succProb t 0 = 1 := by
  simp [succProb]

lemma exp_mem {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : k ≠ 0) :
    0 < exp (-(t * k)) ∧ exp (-(t * k)) < 1 := by
  have : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  exact ⟨exp_pos _, exp_lt_one' (by nlinarith [mul_pos ht this])⟩

lemma coe_succProb {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : k ≠ 0) :
    (succProb t k : ℝ) = 1 - exp (-(t * k)) := by
  have := exp_mem ht hk
  rw [succProb, ite_eq_right hk, Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]

lemma succProb_ne_zero {t : ℝ} (ht : 0 < t) (k : ℕ) : succProb t k ≠ 0 := by
  by_cases hk : k = 0
  · subst hk; rw [succProb_zero]; exact one_ne_zero
  · intro h
    have := coe_succProb ht hk
    rw [h] at this
    have h2 := exp_mem ht hk
    norm_num at this
    linarith

/-- The law of the independent multiplicities `(G_k)`. -/
noncomputable def model (t : ℝ) : Measure (ℕ → ℕ) :=
  Measure.infinitePi fun k => geometricMeasure (succProb t k)

instance (t : ℝ) : IsProbabilityMeasure (model t) := by unfold model; infer_instance

lemma geom_singleton {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : k ≠ 0) (j : ℕ) :
    (geometricMeasure (succProb t k)).real {j} =
      (1 - exp (-(t * k))) * exp (-(t * k)) ^ j := by
  rw [geometricMeasure_real_singleton (succProb_ne_zero ht k), coe_succProb ht hk]
  ring

lemma geom_singleton_zero {t : ℝ} (ht : 0 < t) :
    (geometricMeasure (succProb t 0)).real {0} = 1 := by
  rw [geometricMeasure_real_singleton (succProb_ne_zero ht 0), succProb_zero]
  simp

/-- `P(G_k = j) = (1 - e^{-tk}) e^{-tkj}`. -/
lemma model_eval {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : k ≠ 0) (j : ℕ) :
    (model t).real {ω | ω k = j} = (1 - exp (-(t * k))) * exp (-(t * k)) ^ j := by
  rw [← geom_singleton ht hk, ← Measure.infinitePi_map_eval
    (fun k => geometricMeasure (succProb t k)) k, map_measureReal_apply (by fun_prop) (by simp)]
  rfl

/-- The coordinates are independent under `model t`. -/
lemma model_iIndepFun (t : ℝ) : iIndepFun (fun (k : ℕ) (ω : ℕ → ℕ) => ω k) (model t) :=
  iIndepFun_infinitePi (P := fun k => geometricMeasure (succProb t k)) (X := fun _ x => x)
    (fun _ => measurable_id)

lemma model_pi {t : ℝ} (s : Finset ℕ) (f : ℕ → ℕ) :
    (model t).real {ω | ∀ k ∈ s, ω k = f k} =
      ∏ k ∈ s, (geometricMeasure (succProb t k)).real {f k} := by
  have h : {ω : ℕ → ℕ | ∀ k ∈ s, ω k = f k} = Set.pi (s : Set ℕ) fun k => {f k} := by
    ext ω; simp [Set.mem_pi]
  rw [h, measureReal_def, model, Measure.infinitePi_pi _ (fun _ _ => by simp),
    ENNReal.toReal_prod]
  rfl

/-- The probability that no size in `s` is occupied. -/
lemma model_unoccupied {t : ℝ} (ht : 0 < t) (s : Finset ℕ) (hs : 0 ∉ s) :
    (model t).real {ω | ∀ k ∈ s, ω k = 0} = ∏ k ∈ s, (1 - exp (-(t * k))) := by
  have h := model_pi (t := t) s fun _ => 0
  rw [h]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [geom_singleton ht (fun h => hs (h ▸ hk))]; simp

/-- The probability that the size `k` is occupied. -/
lemma model_occupied {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : k ≠ 0) :
    (model t).real {ω | ω k ≠ 0} = exp (-(t * k)) := by
  have h : {ω : ℕ → ℕ | ω k ≠ 0} = {ω | ω k = 0}ᶜ := rfl
  have hm : MeasurableSet {ω : ℕ → ℕ | ω k = 0} :=
    (measurable_pi_apply k) (measurableSet_singleton 0)
  rw [h, probReal_compl_eq_one_sub hm, model_eval ht hk]
  simp

/-- The multiplicity vector of a partition. -/
def mult {n : ℕ} (μ : Nat.Partition n) (k : ℕ) : ℕ := μ.parts.count k

lemma mult_injective (n : ℕ) : Function.Injective (mult : Nat.Partition n → ℕ → ℕ) := by
  intro μ ν h
  rw [Nat.Partition.ext_iff]
  exact Multiset.ext.2 fun k => congrFun h k

lemma mult_eq_zero {n : ℕ} (μ : Nat.Partition n) {k : ℕ} (hk : k = 0 ∨ n < k) : mult μ k = 0 := by
  rw [mult, Multiset.count_eq_zero]
  intro h
  rcases hk with rfl | hk
  · exact absurd (μ.parts_pos h) (lt_irrefl _)
  · exact absurd (μ.le_of_mem_parts h) (by omega)

/-- `∑ k G_k` over sizes up to `N ≥ n` recovers `n`. -/
lemma sum_mult {n N : ℕ} (μ : Nat.Partition n) (hN : n ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, k * mult μ k = n := by
  conv_rhs => rw [← μ.parts_sum]
  rw [Finset.sum_multiset_count_of_subset μ.parts (Finset.Icc 1 N)]
  · exact Finset.sum_congr rfl fun k _ => by rw [smul_eq_mul, mul_comm]; rfl
  · intro k hk
    rw [Multiset.mem_toFinset] at hk
    exact Finset.mem_Icc.2 ⟨μ.parts_pos hk, (μ.le_of_mem_parts hk).trans hN⟩

/-- A vector supported on `[1, N]` of total size `n` comes from a partition. -/
lemma exists_mult {n N : ℕ} (ω : ℕ → ℕ) (h0 : ∀ k, k ∉ Finset.Icc 1 N → ω k = 0)
    (hs : ∑ k ∈ Finset.Icc 1 N, k * ω k = n) : ∃ μ : Nat.Partition n, mult μ = ω := by
  classical
  let m : Multiset ℕ := ∑ k ∈ Finset.Icc 1 N, Multiset.replicate (ω k) k
  have hc : ∀ j, m.count j = ω j := fun j => by
    simp only [m, Multiset.count_sum', Multiset.count_replicate]
    by_cases hj : j ∈ Finset.Icc 1 N
    · rw [Finset.sum_eq_single j] <;> simp_all
    · rw [h0 j hj]
      exact Finset.sum_eq_zero fun k hk => by
        rw [ite_eq_right]; rintro rfl; exact hj hk
  refine ⟨⟨m, ?_, ?_⟩, funext hc⟩
  · intro i hi
    rw [← Multiset.count_ne_zero, hc] at hi
    by_contra h
    exact hi (h0 i (by simp; omega))
  · rw [← hs]
    simp only [m, Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The event `S = n`, as the set of multiplicity vectors of partitions of `n`. -/
def sizeSet (n : ℕ) : Set (ℕ → ℕ) := Set.range (mult : Nat.Partition n → ℕ → ℕ)

lemma countable_measurable {s : Set (ℕ → ℕ)} (hs : s.Countable) : MeasurableSet s :=
  hs.measurableSet

/-- Each multiplicity vector of total size `n` has probability `D(t) e^{-tn}`. -/
theorem model_mult {t : ℝ} (ht : 0 < t) {n : ℕ} (μ : Nat.Partition n) :
    (model t).real {mult μ} = eulerD t * exp (-(t * n)) := by
  have hanti : Antitone fun N : ℕ => {ω : ℕ → ℕ | ∀ k ∈ Finset.range (N + 1), ω k = mult μ k} := by
    intro N M h ω hω k hk
    exact hω k (Finset.mem_range.2 (by have := Finset.mem_range.1 hk; omega))
  have hint : ⋂ N : ℕ, {ω : ℕ → ℕ | ∀ k ∈ Finset.range (N + 1), ω k = mult μ k} = {mult μ} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h => funext fun k => h k k (by simp), fun h N k _ => by rw [h]⟩
  have hmeas : ∀ N : ℕ,
      MeasurableSet {ω : ℕ → ℕ | ∀ k ∈ Finset.range (N + 1), ω k = mult μ k} := fun N => by
    have : {ω : ℕ → ℕ | ∀ k ∈ Finset.range (N + 1), ω k = mult μ k} =
      ⋂ k ∈ Finset.range (N + 1), {ω | ω k = mult μ k} := by ext; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun k _ =>
      (measurable_pi_apply k) (measurableSet_singleton _)
  have h1 := tendsto_measure_iInter_atTop (μ := model t) (fun N => (hmeas N).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [hint] at h1
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1
  have h3 : Tendsto (fun N => (∏ j ∈ Finset.range N, (1 - exp (-((j + 1 : ℕ) * t)))) *
      exp (-(t * n))) atTop (𝓝 (eulerD t * exp (-(t * n)))) :=
    (tendsto_eulerD ht).mul_const _
  refine tendsto_nhds_unique (h2.congr' ?_) h3
  filter_upwards [eventually_ge_atTop n] with N hN
  change (model t).real _ = _
  rw [model_pi, Finset.prod_range_succ', mult_eq_zero μ (Or.inl rfl), geom_singleton_zero ht,
    mul_one]
  have : ∀ k ∈ Finset.range N, (geometricMeasure (succProb t (k + 1))).real {mult μ (k + 1)} =
      (1 - exp (-((k + 1 : ℕ) * t))) * exp (-(t * ((k + 1) * mult μ (k + 1) : ℕ))) := by
    intro k _
    rw [geom_singleton ht (Nat.succ_ne_zero k), ← Real.exp_nat_mul]
    congr 3
    · ring
    · push_cast; ring
  rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 2
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Nat.cast_sum]
  congr 3
  have hs := sum_mult μ hN
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k => k * mult μ k) 0 N 1]
  convert hs using 2
  ext; simp

lemma model_image {t : ℝ} (ht : 0 < t) {n : ℕ} (E : Set (Nat.Partition n)) :
    (model t).real (mult '' E) = Nat.card E * (eulerD t * exp (-(t * n))) := by
  classical
  have h : mult '' E = ⋃ μ ∈ E.toFinset, {mult μ} := by ext; simp [eq_comm]
  rw [h, measureReal_biUnion_finset]
  · rw [Finset.sum_congr rfl fun μ _ => model_mult ht μ, Finset.sum_const, nsmul_eq_mul,
      Nat.card_eq_card_toFinset]
  · intro a _ b _ hab
    exact Set.disjoint_singleton.2 fun h' => hab (mult_injective n h')
  · intro _ _; exact (Set.countable_singleton _).measurableSet

/-- Conditioning on `S = n` gives the uniform partition of `n`. -/
theorem partProb_eq {t : ℝ} (ht : 0 < t) (n : ℕ) (B : Set (ℕ → ℕ)) :
    partProb n {μ | mult μ ∈ B} = (model t).real (B ∩ sizeSet n) / (model t).real (sizeSet n) := by
  have h1 : B ∩ sizeSet n = mult '' {μ : Nat.Partition n | mult μ ∈ B} := by
    ext ω; constructor
    · rintro ⟨h, μ, rfl⟩; exact ⟨μ, h, rfl⟩
    · rintro ⟨μ, h, rfl⟩; exact ⟨h, μ, rfl⟩
  have h2 : sizeSet n = mult '' (Set.univ : Set (Nat.Partition n)) := by
    rw [sizeSet, Set.image_univ]
  rw [h1, h2, model_image ht, model_image ht, partProb, mul_div_mul_right, Nat.card_univ]
  exact mul_ne_zero (eulerD_pos ht).ne' (exp_pos _).ne'

lemma sizeSet_pos {t : ℝ} (ht : 0 < t) (n : ℕ) : 0 < (model t).real (sizeSet n) := by
  rw [sizeSet, ← Set.image_univ, model_image ht]
  have : 0 < Nat.card (Set.univ : Set (Nat.Partition n)) := by
    rw [Nat.card_univ]; exact Nat.card_pos
  have := eulerD_pos ht
  positivity

end ErdosTuranConjugacyClassOrders
