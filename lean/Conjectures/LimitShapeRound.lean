import Conjectures.LimitShapeFamily
import Conjectures.LimitShapeQuantile

/-!
# Rounding an edge law to rational atoms

An edge law and its rounding are images of the same uniform variables. The rounded weights are
smaller, and on finitely many edges a capped cost changes little.
-/

namespace LimitShapes

open MeasureTheory ProbabilityTheory Filter Topology Set AhlbergHoffman AhlbergHoffman.Shape
open scoped NNReal ENNReal

section

variable {K : ℕ} [NeZero K]

theorem map_label : uni.map (label K) = unif K := by
  refine Measure.ext_of_singleton fun k => ?_
  rw [Measure.map_apply (measurable_label K) (measurableSet_singleton k)]
  exact (uni_cell K k).trans (by simp [unif])

theorem map_gridLaw (v : Fin K → ℚ≥0) :
    uni.map (fun u => ((v (label K u) : ℚ≥0) : ℝ≥0)) = gridLaw v := by
  rw [gridLaw, ← map_label, Measure.map_map (measurable_of_finite _) (measurable_label K)]
  rfl

theorem measurable_grid (v : Fin K → ℚ≥0) :
    Measurable fun u : ℝ => ((v (label K u) : ℚ≥0) : ℝ≥0) :=
  (measurable_of_finite fun k => (v k : ℝ≥0)).comp (measurable_label K)

/-- Independent uniform levels on finitely many edges. -/
noncomputable def levels (E : Finset Site) : Measure (E → ℝ) := Measure.pi fun _ => uni

instance (E : Finset Site) : IsProbabilityMeasure (levels E) := by unfold levels; infer_instance

theorem pi_map (E : Finset Site) {X : ℝ → ℝ≥0} (hX : Measurable X) :
    (Measure.pi fun _ : E => uni.map X) = (levels E).map fun u e => X (u e) :=
  (Measure.pi_map_pi fun _ => hX.aemeasurable).symm

theorem measurable_levels (E : Finset Site) {X : ℝ → ℝ≥0} (hX : Measurable X) :
    Measurable fun (u : E → ℝ) (e : E) => X (u e) :=
  Measurable.of_eval fun e => hX.comp (measurable_pi_apply e)

theorem ae_levels (E : Finset Site) : ∀ᵐ u ∂levels E, ∀ e, u e ∈ Ico (0 : ℝ) 1 := by
  refine ae_all_iff.2 fun e => ?_
  have h : ∀ᵐ x ∂uni, x ∈ Ico (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ico
  exact (measurePreserving_eval (fun _ : E => uni) e).quasiMeasurePreserving.ae h

variable (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]

theorem extend_le {E : Finset Site} {w w' : E → ℝ≥0} (h : ∀ e, w e ≤ w' e) (e : Site) :
    extend E w e ≤ extend E w' e := by
  unfold extend
  split_ifs
  · exact h _
  · exact le_rfl

/-- A law below another one at every level has larger probabilities of low costs. -/
theorem lowProb_le_grid {v : Fin K → ℚ≥0}
    (hv : ∀ u ∈ Ico (0 : ℝ) 1, ((v (label K u) : ℚ≥0) : ℝ≥0) ≤ quantile ν u)
    (l : List (Cost × ℚ≥0)) : lowProb ν l ≤ lowProb (gridLaw v) l := by
  rw [lowProb_eq_pi, lowProb_eq_pi]
  conv_lhs => rw [← map_quantile ν]
  rw [← map_gridLaw v, pi_map _ (measurable_quantile ν), pi_map _ (measurable_grid v),
    Measure.map_apply (measurable_levels _ (measurable_quantile ν))
      (isClosed_low _ l).measurableSet,
    Measure.map_apply (measurable_levels _ (measurable_grid v))
      (isClosed_low _ l).measurableSet]
  refine measure_mono_ae ?_
  filter_upwards [ae_levels (lowEdges l)] with u hu h
  obtain ⟨x, hx, h⟩ := low_castList_iff.1 h
  exact low_castList_iff.2 ⟨x, hx,
    (Cost.eval_mono (extend_le fun e => hv _ (hu e)) x.1).trans h⟩

/-- A law below another one at every level has a smaller second moment of the minimum. -/
theorem moment_grid_le {v : Fin K → ℚ≥0}
    (hv : ∀ u ∈ Ico (0 : ℝ) 1, ((v (label K u) : ℚ≥0) : ℝ≥0) ≤ quantile ν u) :
    moment (gridLaw v) ≤ moment ν := by
  have key : ∀ (ν' : Measure ℝ≥0) [IsProbabilityMeasure ν'], moment ν' =
      ∫⁻ w, (((star.eval (extend star.edges.toFinset w)) ^ 2 : ℝ≥0) : ℝ≥0∞)
        ∂Measure.pi fun _ : star.edges.toFinset => ν' := fun ν' _ => by
    rw [← lintegral_law ν' star.edges.toFinset
      (Φ := fun w => (((star.eval w) ^ 2 : ℝ≥0) : ℝ≥0∞))
      (fun w => by rw [star.eval_extend (by simp)])
      ((star.continuous_eval_extend _).pow 2).measurable.coe_nnreal_ennreal]
    simp only [eval_star, ENNReal.coe_pow]
    rfl
  have hm : Measurable fun w : star.edges.toFinset → ℝ≥0 =>
      (((star.eval (extend star.edges.toFinset w)) ^ 2 : ℝ≥0) : ℝ≥0∞) :=
    ((star.continuous_eval_extend _).pow 2).measurable.coe_nnreal_ennreal
  rw [key, key ν]
  conv_rhs => rw [← map_quantile ν]
  rw [← map_gridLaw v, pi_map _ (measurable_quantile ν), pi_map _ (measurable_grid v),
    lintegral_map hm (measurable_levels _ (measurable_quantile ν)),
    lintegral_map hm (measurable_levels _ (measurable_grid v))]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_levels star.edges.toFinset] with u hu
  exact ENNReal.coe_le_coe.2 (pow_le_pow_left₀ zero_le
    (Cost.eval_mono (extend_le fun e => hv _ (hu e)) star) 2)

/-- Rounding changes the mean of a capped cost by a controlled amount. -/
theorem capMean_le_grid {v : Fin K → ℚ≥0} {N A : ℕ} (hN : 0 < N) (hA : A ≤ N) {ε : ℝ≥0∞}
    (hv : uni {u | ¬ min (quantile ν u) N ≤ ((v (label K u) : ℚ≥0) : ℝ≥0) + 1 / N} ≤ ε)
    (t : Cost) : capMean ν t A ≤ capMean (gridLaw v) t A + (t.edges.length : ℝ≥0∞) / N +
      A * (t.edges.length * ε) := by
  classical
  set E := t.edges.toFinset
  set B : Set ℝ := {u | ¬ min (quantile ν u) N ≤ ((v (label K u) : ℚ≥0) : ℝ≥0) + 1 / N}
  have hB : MeasurableSet B := (measurableSet_le ((measurable_quantile ν).min measurable_const)
    ((measurable_grid v).add measurable_const)).compl
  have hc := ((t.continuous_eval_extend E).min (continuous_const (y := (A : ℝ≥0)))).measurable
  have hmX : Measurable fun (u : E → ℝ) (e : E) => quantile ν (u e) :=
    measurable_levels E (measurable_quantile ν)
  have hmY : Measurable fun (u : E → ℝ) (e : E) => ((v (label K (u e)) : ℚ≥0) : ℝ≥0) :=
    measurable_levels E (measurable_grid v)
  have hmB : ∀ e : E, Measurable fun u : E → ℝ => (A : ℝ≥0∞) * B.indicator 1 (u e) := fun e =>
    measurable_const.mul ((measurable_one.indicator hB).comp (measurable_pi_apply e))
  rw [capMean_eq_pi, capMean_eq_pi]
  conv_lhs => rw [← map_quantile ν]
  rw [← map_gridLaw v, pi_map _ (measurable_quantile ν), pi_map _ (measurable_grid v),
    lintegral_map hc.coe_nnreal_ennreal hmX, lintegral_map hc.coe_nnreal_ennreal hmY]
  have hpt : ∀ u : E → ℝ,
      ((min (t.eval (extend E fun e => quantile ν (u e))) A : ℝ≥0) : ℝ≥0∞) ≤
      ((min (t.eval (extend E fun e => ((v (label K (u e)) : ℚ≥0) : ℝ≥0))) A : ℝ≥0) : ℝ≥0∞) +
        (t.edges.length : ℝ≥0∞) / N + ∑ e : E, (A : ℝ≥0∞) * (B.indicator 1 (u e)) := by
    intro u
    by_cases h : ∃ e : E, u e ∈ B
    · obtain ⟨e, he⟩ := h
      refine le_trans ?_ le_add_self
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun e : E => (A : ℝ≥0∞) * (B.indicator 1 (u e))) (fun _ _ => zero_le)
        (Finset.mem_univ e))
      simp only [indicator_of_mem he, Pi.one_apply, mul_one]
      exact_mod_cast min_le_right _ _
    · push Not at h
      refine le_trans ?_ le_self_add
      have h1 := Cost.min_eval_le (w := extend E fun e => quantile ν (u e))
        (w' := extend E fun e => ((v (label K (u e)) : ℚ≥0) : ℝ≥0)) (A := A) (N := N)
        (ε := 1 / N) (Nat.cast_le.2 hA) t (fun e he => by
          have he' : e ∈ E := List.mem_toFinset.2 he
          have := not_not.1 (h ⟨e, he'⟩)
          simpa only [extend, he', dite_true] using this)
      refine (ENNReal.coe_le_coe.2 h1).trans (le_of_eq ?_)
      rw [ENNReal.coe_add, mul_one_div, ENNReal.coe_div (Nat.cast_ne_zero.2 hN.ne'),
        ENNReal.coe_natCast, ENNReal.coe_natCast]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_right _ (Finset.measurable_sum _ fun e _ => hmB e),
    lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_finsetSum _ fun e _ => hmB e]
  gcongr
  have he : ∀ e : E, ∫⁻ u, (A : ℝ≥0∞) * B.indicator 1 (u e) ∂levels E ≤ A * ε := by
    intro e
    have hm : Measurable fun u : E → ℝ => B.indicator (1 : ℝ → ℝ≥0∞) (u e) :=
      (measurable_one.indicator hB).comp (measurable_pi_apply e)
    rw [lintegral_const_mul _ hm]
    gcongr
    have := (measurePreserving_eval (fun _ : E => uni) e).lintegral_comp
      (f := B.indicator (1 : ℝ → ℝ≥0∞)) (measurable_one.indicator hB)
    exact this.trans_le ((lintegral_indicator_one hB).trans_le hv)
  refine (Finset.sum_le_sum fun e _ => he e).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe, ← mul_assoc,
    ← mul_assoc, mul_comm (A : ℝ≥0∞)]
  gcongr
  exact List.toFinset_card_le _

end

/-! ### Rational laws in a family -/

/-- The rational inequalities of `Family j` for a law with `K` atoms of equal mass. -/
def GridFamily (j : ℕ) {K : ℕ} (v : Fin K → ℚ≥0) : Prop :=
  2 * j * (Finset.univ.filter fun k => v k < 1 / j).card + 2 * K ≤ j * K ∧
    gridAvg v star.edges.toFinset (fun w => star.eval w ^ 2) ≤ j

instance (j : ℕ) {K : ℕ} (v : Fin K → ℚ≥0) : Decidable (GridFamily j v) := by
  unfold GridFamily; infer_instance

/-- A law with atoms of equal mass as a probability measure. -/
noncomputable def gridProb {K : ℕ} [NeZero K] (v : Fin K → ℚ≥0) : ProbabilityMeasure ℝ≥0 :=
  ⟨gridLaw v, inferInstance⟩

theorem moment_gridLaw {K : ℕ} [NeZero K] (v : Fin K → ℚ≥0) : moment (gridLaw v) =
    ((gridAvg v star.edges.toFinset (fun w => star.eval w ^ 2) : ℚ≥0) : ℝ≥0) := by
  rw [← lintegral_gridLaw v star.edges.toFinset (Φ := fun w => star.eval w ^ 2)
    (fun w => by rw [star.eval_extend (by simp)])
    ((star.continuous_eval_extend _).pow 2).measurable
    (fun w => by rw [← Cost.eval_cast, NNRat.cast_pow])]
  simp only [eval_star, ENNReal.coe_pow]
  rfl

theorem gridLaw_real_Iio {K : ℕ} (v : Fin K → ℚ≥0) (a : ℚ≥0) :
    (gridLaw v).real (Iio (a : ℝ≥0)) = (Finset.univ.filter fun k => v k < a).card / K := by
  rw [measureReal_def, gridLaw, Measure.map_apply (measurable_of_finite _) measurableSet_Iio, unif,
    Measure.smul_apply, show (fun k => ((v k : ℚ≥0) : ℝ≥0)) ⁻¹' Iio (a : ℝ≥0) =
      ((Finset.univ.filter fun k => v k < a : Finset (Fin K)) : Set (Fin K)) by
        ext k; simp, Measure.count_apply_finset]
  simp [div_eq_inv_mul]

theorem gridProb_mem {j K : ℕ} [NeZero K] (hj : 0 < j) {v : Fin K → ℚ≥0} (h : GridFamily j v) :
    gridProb v ∈ Family j := by
  constructor
  · have hK : (0 : ℝ) < K := Nat.cast_pos.2 (NeZero.pos K)
    have hj' : (0 : ℝ) < j := Nat.cast_pos.2 hj
    have h1 := gridLaw_real_Iio v (1 / (j : ℚ≥0))
    have e : (((1 / (j : ℚ≥0) : ℚ≥0)) : ℝ≥0) = 1 / j := by simp
    rw [e] at h1
    change (gridLaw v).real _ ≤ _
    rw [h1, div_le_iff₀ hK]
    have h2 : (2 * j * (Finset.univ.filter fun k => v k < 1 / j).card + 2 * K : ℝ) ≤ j * K := by
      exact_mod_cast h.1
    have h3 : (1 / 2 - 1 / j : ℝ) * K = (j * K - 2 * K) / (2 * j) := by field_simp
    rw [h3, le_div_iff₀ (by positivity)]
    linarith
  · change moment (gridLaw v) ≤ j
    rw [moment_gridLaw]
    exact_mod_cast h.2

/-- The mesh at a stage. -/
def mesh (j s : ℕ) : ℕ := 2 * j * (s + 1)

/-- The points of a law on the grid of mesh `1/N`. -/
def gridPt (N : ℕ) {K : ℕ} (g : Fin K → Fin (N ^ 2 + 1)) (k : Fin K) : ℚ≥0 := (g k : ℕ) / N

/-- Every law in a family has a rounding that passes the rational inequalities, has larger
probabilities of low costs and controls the mean of capped costs. -/
theorem exists_rounding {j : ℕ} (hj : 3 ≤ j) (s : ℕ) {ν : ProbabilityMeasure ℝ≥0}
    (hν : ν ∈ Family j) : ∃ g : Fin (mesh j s ^ 4) → Fin (mesh j s ^ 2 + 1),
      GridFamily j (gridPt _ g) ∧ (∀ l, lowProb ν l ≤ lowProb (gridLaw (gridPt _ g)) l) ∧
      ∀ (t : Cost) (A : ℕ), A ≤ mesh j s → capMean ν t A ≤ capMean (gridLaw (gridPt _ g)) t A +
        (((t.edges.length / mesh j s + A * t.edges.length / mesh j s ^ 2 : ℚ≥0) : ℝ≥0) : ℝ≥0∞) := by
  set N := mesh j s with hNdef
  have hN : 0 < N := by simp only [hNdef, mesh]; positivity
  have : NeZero (N ^ 4) := ⟨(pow_pos hN 4).ne'⟩
  let g := roundLaw (ν : Measure ℝ≥0) N (N ^ 4)
  have hcast : ∀ k, ((gridPt N g k : ℚ≥0) : ℝ≥0) = ((g k : ℕ) : ℝ≥0) / N := fun k => by
    simp [gridPt]
  have hle : ∀ u ∈ Ico (0 : ℝ) 1,
      ((gridPt N g (label (N ^ 4) u) : ℚ≥0) : ℝ≥0) ≤ quantile ν u := fun u hu => by
    rw [hcast]; exact roundLaw_le _ hN hu
  refine ⟨g, ⟨?_, ?_⟩, lowProb_le_grid _ hle, fun t A hA => ?_⟩
  · -- the mass below `1 / j`
    have hNj : N = j * (2 * (s + 1)) := by simp only [hNdef, mesh]; ring
    set K' := N ^ 3 * (s + 1) with hK'
    have hK : N ^ 4 = 2 * j * K' := by
      rw [hK', pow_succ N 3]; nth_rewrite 2 [hNj]; ring
    have hKr : ((N ^ 4 : ℕ) : ℝ) = 2 * j * K' := by rw [hK]; push_cast; ring
    have hcard : (Finset.univ.filter fun k => gridPt N g k < 1 / j).card ≤ (j - 2) * K' := by
      rw [← Finset.card_range ((j - 2) * K')]
      refine Finset.card_le_card_of_injOn (fun k => (k : ℕ)) (fun k hk => ?_)
        Fin.val_injective.injOn
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq, Finset.coe_range,
        mem_Iio] at hk ⊢
      have hNq : (0 : ℚ≥0) < N := Nat.cast_pos.2 hN
      have hjq : (0 : ℚ≥0) < j := Nat.cast_pos.2 (by omega)
      have h1 : (g k : ℕ) < 2 * (s + 1) := by
        rw [gridPt, div_lt_div_iff₀ hNq hjq, one_mul] at hk
        have h : (g k : ℕ) * j < N := by exact_mod_cast hk
        exact lt_of_mul_lt_mul_right (h.trans_eq (hNj.trans (mul_comm _ _))) (Nat.zero_le _)
      have h2 := lt_of_roundLaw_lt (ν : Measure ℝ≥0) hN (q := 2 * (s + 1)) (by omega)
        ((by rw [hNj]; nlinarith [Nat.zero_le s] : 2 * (s + 1) ≤ N).trans
          (Nat.le_self_pow two_ne_zero N)) h1
      have e : ((2 * (s + 1) : ℕ) : ℝ≥0) / N = 1 / j := by
        have : (j : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        rw [hNj]; push_cast; field_simp
      rw [e] at h2
      have h3 := h2.trans_le hν.1
      have hKp : (0 : ℝ) < K' := by
        have : 0 < K' := by rw [hK']; positivity
        exact_mod_cast this
      have hjp : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      rw [hKr, div_lt_iff₀ (by positivity)] at h3
      have h4 : (1 / 2 - 1 / j : ℝ) * (2 * j * K') = (j - 2) * K' := by field_simp
      have h5 : (((j - 2 : ℕ) : ℕ) : ℝ) = j - 2 := by
        push_cast [Nat.cast_sub (by omega : 2 ≤ j)]; ring
      rw [h4, ← h5] at h3
      exact_mod_cast h3
    generalize (Finset.univ.filter fun k => gridPt N g k < 1 / j).card = c at hcard ⊢
    rw [hK]
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
    simp only [Nat.add_sub_cancel] at hcard
    nlinarith [mul_le_mul_of_nonneg_left hcard (Nat.zero_le (2 * (i + 2)))]
  · have h1 := (moment_grid_le (ν : Measure ℝ≥0) hle).trans hν.2
    rw [moment_gridLaw] at h1
    exact_mod_cast h1
  · have h1 := capMean_le_grid (ν : Measure ℝ≥0) hN hA (v := gridPt N g)
      (ε := (N : ℝ≥0∞) ^ 2 / (N ^ 4 : ℕ)) (by
        simp only [hcast]; exact uni_round_ne _ hN) t
    refine h1.trans (le_of_eq ?_)
    rw [add_assoc]
    congr 1
    have hN0 : (N : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    have h2 : (N : ℝ≥0∞) ^ 2 / (N ^ 4 : ℕ) = ((1 / (N : ℝ≥0) ^ 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [show (1 / (N : ℝ≥0) ^ 2 : ℝ≥0) = (N : ℝ≥0) ^ 2 / (N : ℝ≥0) ^ 4 by field_simp,
        ENNReal.coe_div (by positivity)]
      push_cast; rfl
    rw [h2]
    have h3 : (t.edges.length : ℝ≥0∞) / N = ((t.edges.length / N : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_div hN0]; simp
    rw [h3, ← ENNReal.coe_natCast A, ← ENNReal.coe_natCast t.edges.length, ← ENNReal.coe_mul,
      ← ENNReal.coe_mul, ← ENNReal.coe_add]
    congr 1
    push_cast
    ring

end LimitShapes
