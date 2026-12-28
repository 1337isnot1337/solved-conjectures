import Conjectures.PachSelectionConstant.Lower
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# The selection theorem for probability measures

`exists_selection_of_measures` is Remark 1 of the written proof.  Each measure is approximated by a
finite family of grid points with multiplicities (`exists_discretization`), the finite theorem is
applied to these families, and the resulting sets and points converge along an ultrafilter.
-/

namespace PachSelectionConstant

open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {d : ℕ}

/-- The index of the grid cell of side `1 / m` that contains `x`. -/
noncomputable def code (m : ℕ) (x : Fin d → ℝ) : Fin d → ℤ := fun k => ⌊(m : ℝ) * x k⌋

/-- The lowest corner of a grid cell. -/
noncomputable def corner (m : ℕ) (c : Fin d → ℤ) : Fin d → ℝ := fun k => (c k : ℝ) / m

theorem measurable_code (m : ℕ) : Measurable (code m : (Fin d → ℝ) → Fin d → ℤ) :=
  measurable_pi_iff.2 fun k => Int.measurable_floor.comp ((measurable_pi_apply k).const_mul _)

theorem dist_corner_code_le {m : ℕ} (hm : 0 < m) (x : Fin d → ℝ) :
    dist x (corner m (code m x)) ≤ 1 / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine (dist_pi_le_iff (by positivity)).2 fun k => ?_
  have h1 := Int.floor_le ((m : ℝ) * x k)
  have h2 := (Int.lt_floor_add_one ((m : ℝ) * x k)).le
  have e : x k - corner m (code m x) k = ((m : ℝ) * x k - ⌊(m : ℝ) * x k⌋) / m := by
    simp only [corner, code]; field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos hm', div_le_div_iff_of_pos_right hm', abs_le]
  constructor <;> linarith

/-- A function with prescribed fibre sizes `k c` on a finite set, and value `none` elsewhere. -/
theorem exists_fibres {α : Type*} [DecidableEq α] (F : Finset α) (k : α → ℕ) {n : ℕ}
    (h : ∑ c ∈ F, k c ≤ n) :
    ∃ f : Fin n → Option α, (∀ c ∈ F, (Finset.univ.filter fun j => f j = some c).card ≤ k c) ∧
      (∀ j c, f j = some c → c ∈ F) ∧
      (Finset.univ.filter fun j => f j = none).card + ∑ c ∈ F, k c ≤ n := by
  classical
  let T := Σ c : F, Fin (k c)
  have hT : Fintype.card T = ∑ c ∈ F, k c := by
    rw [Fintype.card_sigma, ← Finset.sum_coe_sort F]; simp
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := T) (β := Fin n)
    (by rw [hT]; simpa using h)
  let f : Fin n → Option α := fun j => if h : ∃ t, e t = j then some (h.choose.1 : α) else none
  have hf : ∀ t, f (e t) = some (t.1 : α) := fun t => by
    have h1 : ∃ t', e t' = e t := ⟨t, rfl⟩
    have h2 : h1.choose = t := e.injective h1.choose_spec
    simp only [f, dite_eq_left h1, h2]
  have hf' : ∀ j c, f j = some c → ∃ t : T, e t = j ∧ (t.1 : α) = c := fun j c hj => by
    by_cases h1 : ∃ t, e t = j
    · obtain ⟨t, rfl⟩ := h1
      rw [hf] at hj
      exact ⟨t, rfl, Option.some_injective _ hj⟩
    · simp [f, h1] at hj
  refine ⟨f, fun c hc => ?_, fun j c hj => ?_, ?_⟩
  · have : (Finset.univ.filter fun j => f j = some c) ⊆
        Finset.univ.image fun a : Fin (k c) => e ⟨⟨c, hc⟩, a⟩ := by
      intro j hj
      obtain ⟨⟨⟨c', hc'⟩, a⟩, rfl, rfl⟩ := hf' j c (Finset.mem_filter.1 hj).2
      exact Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩
    refine (Finset.card_le_card this).trans (Finset.card_image_le.trans ?_)
    simp
  · obtain ⟨t, -, rfl⟩ := hf' j c hj
    exact t.1.2
  · have h1 : Disjoint (Finset.univ.filter fun j => f j = none) (Finset.univ.image e) := by
      rw [Finset.disjoint_left]
      intro j hj hj'
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hj'
      have := (Finset.mem_filter.1 hj).2
      rw [hf] at this
      exact Option.some_ne_none _ this
    have h2 := Finset.card_le_univ ((Finset.univ.filter fun j => f j = none) ∪ Finset.univ.image e)
    rw [Finset.card_union_of_disjoint h1, Finset.card_image_of_injective _ e.injective,
      Finset.card_univ, hT, Fintype.card_fin] at h2
    exact h2

/-- Approximation of a probability measure by `n` points with multiplicities. -/
theorem exists_discretization (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] {δ : ℝ}
    (hδ : 0 < δ) : ∃ N : ℕ, ∀ n ≥ N, ∃ x : Fin n → Fin d → ℝ, ∀ Y : Finset (Fin n),
      ∃ Z : Set (Fin d → ℝ), (Y.card : ℝ) ≤ (μ.real Z + δ) * n ∧
        ∀ z ∈ Z, ∃ k ∈ Y, dist z (x k) ≤ δ := by
  classical
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm0' : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm0 : 0 < m := by exact_mod_cast hm0'
  have hmδ : 1 / (m : ℝ) ≤ δ := by
    rw [div_le_iff₀ hm0']; rw [div_lt_iff₀ hδ] at hm; linarith
  let a : (Fin d → ℤ) → ℝ := fun c => μ.real (code m ⁻¹' {c})
  have hmeas : ∀ c, MeasurableSet (code m ⁻¹' {c} : Set (Fin d → ℝ)) := fun c =>
    measurable_code m (measurableSet_singleton c)
  have ha : ∀ H : Finset (Fin d → ℤ), μ.real (code m ⁻¹' H) = ∑ c ∈ H, a c := by
    intro H
    have e : (code m ⁻¹' H : Set (Fin d → ℝ)) = ⋃ c ∈ H, code m ⁻¹' {c} := by ext x; simp
    rw [e, measureReal_biUnion_finset]
    · intro c _ c' _ hne
      exact (Set.disjoint_singleton.2 hne).preimage _
    · exact fun c _ => hmeas c
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin d → ℤ), 1 - δ / 2 < ∑ c ∈ F, a c := by
    have h1 : HasSum a 1 := by
      have h2 := tsum_measure_preimage_singleton (μ := μ) (f := code m)
        (Set.countable_univ : (univ : Set (Fin d → ℤ)).Countable) fun c _ => hmeas c
      rw [preimage_univ, measure_univ, tsum_univ fun c => μ (code m ⁻¹' {c})] at h2
      have h3 := ENNReal.hasSum_toReal (f := fun c => μ (code m ⁻¹' {c})) (by simp [h2])
      rwa [← ENNReal.tsum_toReal_eq fun c => measure_ne_top _ _, h2, ENNReal.toReal_one] at h3
    exact ((show Tendsto _ _ _ from h1).eventually_const_lt (by linarith)).exists
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * F.card / δ)
  refine ⟨N, fun n hn => ?_⟩
  have hnF : (F.card : ℝ) ≤ δ / 2 * n := by
    have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_iff₀ hδ] at hN
    nlinarith
  let k : (Fin d → ℤ) → ℕ := fun c => ⌊(n : ℝ) * a c⌋₊
  have ha0 : ∀ c, 0 ≤ a c := fun c => measureReal_nonneg
  have hk : ∀ c, (k c : ℝ) ≤ n * a c := fun c => Nat.floor_le (mul_nonneg (by positivity) (ha0 c))
  have hk' : ∀ c, (n : ℝ) * a c - 1 ≤ k c := fun c => (Nat.sub_one_lt_floor _).le
  have hsum : ∑ c ∈ F, k c ≤ n := by
    have h1 : (∑ c ∈ F, (k c : ℝ)) ≤ n := by
      refine (Finset.sum_le_sum fun c _ => hk c).trans ?_
      rw [← Finset.mul_sum, ← ha]
      exact mul_le_of_le_one_right (by positivity) measureReal_le_one
    exact_mod_cast h1
  obtain ⟨f, hf1, hf2, hf3⟩ := exists_fibres F k hsum
  refine ⟨fun j => corner m ((f j).getD 0), fun Y => ?_⟩
  let H := F.filter fun c => ∃ j ∈ Y, f j = some c
  refine ⟨code m ⁻¹' H, ?_, fun z hz => ?_⟩
  · have h1 : Y ⊆ (Finset.univ.filter fun j => f j = none) ∪
        H.biUnion fun c => Finset.univ.filter fun j => f j = some c := by
      intro j hj
      rcases hfj : f j with _ | c
      · exact Finset.mem_union_left _ (by simp [hfj])
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, ?_, by simp [hfj]⟩)
        exact Finset.mem_filter.2 ⟨hf2 j c hfj, j, hj, hfj⟩
    have h2 : Y.card ≤ (Finset.univ.filter fun j => f j = none).card + ∑ c ∈ H, k c := by
      refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
      refine Nat.add_le_add_left (Finset.card_biUnion_le.trans ?_) _
      exact Finset.sum_le_sum fun c hc => hf1 c (Finset.mem_filter.1 hc).1
    have h3 : ((Finset.univ.filter fun j => f j = none).card : ℝ) + ∑ c ∈ F, (k c : ℝ) ≤ n := by
      exact_mod_cast hf3
    have h4 : (n : ℝ) * (1 - δ / 2) - F.card ≤ ∑ c ∈ F, (k c : ℝ) := by
      have h5 := Finset.sum_le_sum fun c (_ : c ∈ F) => hk' c
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at h5
      have h6 := mul_le_mul_of_nonneg_left hF.le (by positivity : (0 : ℝ) ≤ n)
      linarith
    have h7 : (Y.card : ℝ) ≤
        (Finset.univ.filter fun j => f j = none).card + ∑ c ∈ H, (k c : ℝ) := by
      exact_mod_cast h2
    have h8 : ∑ c ∈ H, (k c : ℝ) ≤ n * μ.real (code m ⁻¹' H) := by
      rw [ha, Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ => hk c
    linarith
  · obtain ⟨-, j, hj, hfj⟩ := Finset.mem_filter.1 (show code m z ∈ H from hz)
    refine ⟨j, hj, ?_⟩
    simp only [hfj, Option.getD_some]
    exact (dist_corner_code_le hm0 z).trans hmδ

/-- The approximate form of the selection theorem for measures. -/
theorem exists_approx_selection (hd : 1 ≤ d) (μ : Fin (d + 1) → Measure (Fin d → ℝ))
    [∀ i, IsProbabilityMeasure (μ i)] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Z : Fin (d + 1) → Set (Fin d → ℝ)) (p : Fin d → ℝ),
      (∀ i, lowerBound d ≤ (μ i).real (Z i) + δ) ∧
      ∀ z : Fin (d + 1) → Fin d → ℝ, (∀ i, z i ∈ Z i) →
        ∃ y : Fin (d + 1) → Fin d → ℝ, (∀ i, dist (z i) (y i) ≤ δ) ∧
          p ∈ convexHull ℝ (range y) := by
  choose N hN using fun i => exists_discretization (μ i) hδ
  let n := max 2 (Finset.univ.sup N)
  have hn : 2 ≤ n := le_max_left _ _
  choose x hx using fun i => hN i n ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _))
  obtain ⟨Y, hY, p, hp⟩ := exists_selection hd hn x
  choose Z hZ hZx using fun i => hx i (Y i)
  refine ⟨Z, p, fun i => ?_, fun z hz => ?_⟩
  · have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact le_of_mul_le_mul_right ((hY i).trans (hZ i)) hn'
  · choose g hg hgz using fun i => hZx i (z i) (hz i)
    exact ⟨fun i => x i (g i), hgz, hp g hg⟩

/-- **Remark 1.**  For Borel probability measures `μ 0, …, μ d` on `ℝ^d` there are a point `p` and
closed sets `Z i` whose measure is at least the constant of Theorem 1, such that `p` lies in every
simplex with one vertex in each `Z i`. -/
theorem exists_selection_of_measures (hd : 1 ≤ d) (μ : Fin (d + 1) → Measure (Fin d → ℝ))
    [∀ i, IsProbabilityMeasure (μ i)] :
    ∃ (p : Fin d → ℝ) (Z : Fin (d + 1) → Set (Fin d → ℝ)), (∀ i, IsClosed (Z i)) ∧
      (∀ i, ENNReal.ofReal (lowerBound d) ≤ μ i (Z i)) ∧
      ∀ z : Fin (d + 1) → Fin d → ℝ, (∀ i, z i ∈ Z i) → p ∈ convexHull ℝ (range z) := by
  let δ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hδ0 : ∀ m, 0 < δ m := fun m => by positivity
  choose T p hT hp using fun m => exists_approx_selection hd μ (hδ0 m)
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hδ : Tendsto δ U (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU
  have hη := lowerBound_pos d
  let Z : Fin (d + 1) → Set (Fin d → ℝ) := fun i =>
    {z | ∀ ε > 0, ∀ᶠ m in U, ∃ w ∈ T m i, dist z w < ε}
  have hZc : ∀ i, IsClosed (Z i) := by
    intro i
    refine isClosed_of_closure_subset fun z hz ε hε => ?_
    obtain ⟨z', hz', hzz'⟩ := Metric.mem_closure_iff.1 hz (ε / 2) (by positivity)
    filter_upwards [hz' (ε / 2) (by positivity)] with m hm
    obtain ⟨w, hw, hw'⟩ := hm
    exact ⟨w, hw, by linarith [dist_triangle z z' w]⟩
  have hK : ∀ i, ∀ K ⊆ (Z i)ᶜ, IsCompact K → (μ i).real K ≤ 1 - lowerBound d := by
    intro i K hKZ hKc
    have h1 : ∀ z ∈ K, ∃ V ∈ 𝓝 z, ∀ᶠ m in U, Disjoint V (T m i) := by
      intro z hz
      have h2 := hKZ hz
      simp only [Z, mem_compl_iff, mem_ofPred_eq, not_forall] at h2
      obtain ⟨ε, hε, h2⟩ := h2
      refine ⟨Metric.ball z ε, Metric.ball_mem_nhds z hε, ?_⟩
      filter_upwards [Ultrafilter.eventually_not.2 h2] with m hm
      rw [Set.disjoint_left]
      intro w hw hw'
      exact hm ⟨w, hw', by rwa [dist_comm]⟩
    choose! V hV hVT using h1
    obtain ⟨t, htK, ht⟩ := hKc.elim_nhds_subcover V hV
    have h3 : ∀ᶠ m in U, (μ i).real K ≤ 1 - lowerBound d + δ m := by
      have h4 : ∀ᶠ m in U, ∀ z ∈ t, Disjoint (V z) (T m i) :=
        (Filter.eventually_all_finset t).2 fun z hz => hVT z (htK z hz)
      filter_upwards [h4] with m hm
      have h5 : Disjoint (T m i) K := by
        refine Disjoint.symm (Disjoint.mono_left ht ?_)
        exact disjoint_iUnion₂_left.2 hm
      have h6 := measureReal_union (μ := μ i) h5 hKc.measurableSet
      have h7 : (μ i).real (T m i ∪ K) ≤ 1 := measureReal_le_one
      linarith [hT m i]
    have h8 := hδ.const_add (1 - lowerBound d)
    rw [add_zero] at h8
    exact ge_of_tendsto h8 h3
  have hZμ : ∀ i, ENNReal.ofReal (lowerBound d) ≤ μ i (Z i) := by
    intro i
    have h1 : μ i (Z i)ᶜ ≤ ENNReal.ofReal (1 - lowerBound d) := by
      rw [(hZc i).isOpen_compl.measure_eq_iSup_isCompact]
      refine iSup₂_le fun K hKZ => iSup_le fun hKc => ?_
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hK i K hKZ hKc)
    have h2 : (μ i).real (Z i)ᶜ ≤ 1 - lowerBound d :=
      ENNReal.toReal_le_of_le_ofReal (by linarith [lowerBound_le_one d]) h1
    rw [probReal_compl_eq_one_sub (hZc i).measurableSet] at h2
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- the points `p m` stay in a bounded region
  have hball : ∀ i, ∃ R : ℕ, 1 - lowerBound d / 2 < (μ i).real (Metric.closedBall 0 R) := by
    intro i
    have h1 : Tendsto (fun R : ℕ => (μ i).real (Metric.closedBall 0 R)) atTop
        (𝓝 ((μ i).real univ)) := by
      have h2 := tendsto_measure_iUnion_atTop (μ := μ i)
        (s := fun R : ℕ => Metric.closedBall (0 : Fin d → ℝ) R) fun a b hab =>
          Metric.closedBall_subset_closedBall (by exact_mod_cast hab)
      rw [Metric.iUnion_closedBall_nat] at h2
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h2
    rw [probReal_univ] at h1
    exact (h1.eventually_const_lt (by linarith)).exists
  choose R hR using hball
  let R0 := Finset.univ.sup R
  have hpb : ∀ᶠ m in U, p m ∈ Metric.closedBall (0 : Fin d → ℝ) (R0 + 1) := by
    filter_upwards [hδ.eventually_lt_const (by linarith : (0 : ℝ) < lowerBound d / 2)] with m hm
    have h1 : ∀ i, ∃ z ∈ T m i, z ∈ Metric.closedBall (0 : Fin d → ℝ) (R i) := by
      intro i
      by_contra hc
      push Not at hc
      have h2 := measureReal_union (μ := μ i) (Set.disjoint_left.2 hc)
        Metric.isClosed_closedBall.measurableSet
      have h3 : (μ i).real (T m i ∪ Metric.closedBall 0 (R i)) ≤ 1 := measureReal_le_one
      linarith [hT m i, hR i]
    choose z hz hzR using h1
    obtain ⟨y, hy, hpy⟩ := hp m z hz
    refine convexHull_min ?_ (convex_closedBall _ _) hpy
    rintro _ ⟨i, rfl⟩
    rw [Metric.mem_closedBall]
    have h2 := Metric.mem_closedBall.1 (hzR i)
    have h3 : (R i : ℝ) ≤ R0 := by exact_mod_cast Finset.le_sup (f := R) (Finset.mem_univ i)
    have h4 : δ m ≤ 1 := by
      simp only [δ]
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h5 := dist_triangle (y i) (z i) 0
    rw [dist_comm (y i) (z i)] at h5
    linarith [hy i]
  obtain ⟨p0, -, hp0⟩ := (isCompact_closedBall (0 : Fin d → ℝ) (R0 + 1)).ultrafilter_le_nhds
    (U.map p) (le_principal_iff.2 hpb)
  refine ⟨p0, Z, hZc, hZμ, fun z hz => ?_⟩
  have hclosed : IsClosed (convexHull ℝ (range z)) := (finite_range z).isClosed_convexHull ℝ
  refine hclosed.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  have h1 : ∀ᶠ m in U, dist (p m) p0 < ε / 3 :=
    (Metric.tendsto_nhds.1 (show Tendsto p U (𝓝 p0) from hp0)) _ (by positivity)
  have h2 : ∀ᶠ m in U, ∀ i, ∃ w ∈ T m i, dist (z i) w < ε / 3 :=
    eventually_all.2 fun i => hz i _ (by positivity)
  obtain ⟨m, hm1, hm2, hm3⟩ := (h1.and (h2.and
    (hδ.eventually_lt_const (by positivity : (0 : ℝ) < ε / 3)))).exists
  choose w hw hzw using hm2
  obtain ⟨y, hy, hpy⟩ := hp m w hw
  obtain ⟨c, hc, hcp⟩ := (mem_convexHull_range_iff _ _).1 hpy
  refine ⟨∑ i, c i • z i, (mem_convexHull_range_iff _ _).2 ⟨c, hc, rfl⟩, ?_⟩
  have h3 : dist (p m) (∑ i, c i • z i) ≤ 2 * (ε / 3) := by
    rw [← hcp, dist_eq_norm, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖c i • y i - c i • z i‖ ≤ ∑ i, c i * (2 * (ε / 3)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc.1 i), ← dist_eq_norm]
          refine mul_le_mul_of_nonneg_left ?_ (hc.1 i)
          rw [dist_comm]
          linarith [dist_triangle (z i) (w i) (y i), hy i, hzw i]
      _ = _ := by rw [← Finset.sum_mul, hc.2, one_mul]
  have h4 := dist_triangle p0 (p m) (∑ i, c i • z i)
  rw [dist_comm p0 (p m)] at h4
  linarith

end PachSelectionConstant
