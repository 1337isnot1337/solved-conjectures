import Conjectures.LimitShapeCost
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Independence.InfinitePi

/-!
# Finite tests of an edge law

Two kinds of quantity are tested: the probability that one of finitely many cost expressions is at
most its threshold, and the mean of a capped cost expression. Both depend on finitely many edges.
They pass to nearby laws in the weak topology, and for a law with finitely many rational atoms of
equal mass they are finite rational averages.
-/

namespace LimitShapes

open MeasureTheory ProbabilityTheory Filter Topology AhlbergHoffman AhlbergHoffman.Shape
open scoped NNReal ENNReal BoundedContinuousFunction

theorem toEdge_injective : Function.Injective toEdge := by
  rintro ⟨_ | _, a, b⟩ ⟨_ | _, c, d⟩ h <;>
    have h' := congrArg (fun e : Edge => (e : Sym2 (ℤ × ℤ))) h <;>
    simp only [toEdge, hEdge, vEdge, Sym2.eq_iff, Prod.mk.injEq, Prod.mk_add_mk, ite_true,
      Bool.false_eq_true, ite_false] at h' ⊢ <;> simp <;> omega

/-- Independent edge weights with the same law. -/
noncomputable def law (ν : Measure ℝ≥0) : Measure Config := Measure.infinitePi fun _ => ν

section Law

variable (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]

instance : IsProbabilityMeasure (law ν) := by unfold law; infer_instance

theorem isIIDWeights_law : IsIIDWeights (law ν) ν :=
  ⟨iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id,
    fun e => ⟨(measurable_pi_apply e).aemeasurable, Measure.infinitePi_map_eval (fun _ => ν) e⟩⟩

theorem measurable_coord (e : Site) : Measurable fun ω : Config => coord ω e :=
  measurable_pi_apply _

/-- The weights of finitely many edges have the finite product law. -/
theorem map_coord (E : Finset Site) :
    (law ν).map (fun ω (e : E) => coord ω e) = Measure.pi fun _ => ν := by
  have h := (isIIDWeights_law ν).1.precomp (g := fun e : E => toEdge e)
    (toEdge_injective.comp Subtype.val_injective)
  have := (iIndepFun_iff_map_fun_eq_pi_map (fun e : E => (measurable_coord e.1).aemeasurable)).1 h
  refine this.trans ?_
  congr 1
  funext e
  exact ((isIIDWeights_law ν).2 (toEdge e)).map_eq

end Law

/-- Weights on a finite set of edges, extended by zero. -/
def extend {R : Type*} [Zero R] (E : Finset Site) (w : E → R) : Site → R :=
  fun e => if h : e ∈ E then w ⟨e, h⟩ else 0

theorem extend_apply {R : Type*} [Zero R] {E : Finset Site} (w : Site → R) {e : Site}
    (h : e ∈ E) : extend E (fun e => w e) e = w e := by simp [extend, h]

theorem Cost.eval_extend {R : Type*} [Zero R] [Add R] [Min R] {E : Finset Site} (t : Cost)
    (h : ∀ e ∈ t.edges, e ∈ E) (w : Site → R) :
    t.eval (extend E fun e => w e) = t.eval w :=
  t.eval_congr fun e he => extend_apply w (h e he)

theorem continuous_extend (E : Finset Site) (e : Site) :
    Continuous fun w : E → ℝ≥0 => extend E w e := by
  unfold extend
  split_ifs with h
  · exact continuous_apply _
  · exact continuous_const

theorem Cost.continuous_eval_extend (E : Finset Site) (t : Cost) :
    Continuous fun w : E → ℝ≥0 => t.eval (extend E w) :=
  t.continuous_eval fun e _ => continuous_extend E e

/-- An integral over the configuration of a function of finitely many weights. -/
theorem lintegral_law (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (E : Finset Site)
    {Φ : (Site → ℝ≥0) → ℝ≥0∞} (hΦ : ∀ w : Site → ℝ≥0, Φ (extend E fun e => w e) = Φ w)
    (hm : Measurable fun w : E → ℝ≥0 => Φ (extend E w)) :
    ∫⁻ ω, Φ (coord ω) ∂law ν = ∫⁻ w, Φ (extend E w) ∂Measure.pi fun _ : E => ν := by
  rw [← map_coord ν E, lintegral_map hm (Measurable.of_eval fun e : E => measurable_coord e.1)]
  exact lintegral_congr fun ω => (hΦ _).symm

/-! ### The two kinds of test -/

/-- One of finitely many costs is at most its threshold. -/
def Low {R : Type*} [Zero R] [Add R] [Min R] [LE R] (l : List (Cost × R)) (w : Site → R) : Prop :=
  ∃ x ∈ l, x.1.eval w ≤ x.2

/-- Rational thresholds as reals. -/
def castList (l : List (Cost × ℚ≥0)) : List (Cost × ℝ≥0) := l.map fun x => (x.1, (x.2 : ℝ≥0))

/-- The probability that one of finitely many costs is at most its threshold. -/
noncomputable def lowProb (ν : Measure ℝ≥0) (l : List (Cost × ℚ≥0)) : ℝ≥0∞ :=
  law ν {ω | Low (castList l) (coord ω)}

/-- The mean of a capped cost. -/
noncomputable def capMean (ν : Measure ℝ≥0) (t : Cost) (A : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ((Min.min (t.eval (coord ω)) A : ℝ≥0) : ℝ≥0∞) ∂law ν

/-- The edges of a list of tests. -/
def lowEdges (l : List (Cost × ℚ≥0)) : Finset Site := (l.flatMap fun x => x.1.edges).toFinset

theorem low_castList_iff {l : List (Cost × ℚ≥0)} {w : Site → ℝ≥0} :
    Low (castList l) w ↔ ∃ x ∈ l, x.1.eval w ≤ (x.2 : ℝ≥0) := by
  simp [Low, castList]

theorem low_extend_iff {l : List (Cost × ℚ≥0)} {w : Site → ℝ≥0} :
    Low (castList l) (extend (lowEdges l) fun e => w e) ↔ Low (castList l) w := by
  rw [low_castList_iff, low_castList_iff]
  refine exists_congr fun x => and_congr_right fun hx => ?_
  rw [x.1.eval_extend fun e he => ?_]
  simp only [lowEdges, List.mem_toFinset, List.mem_flatMap]
  exact ⟨x, hx, he⟩

theorem isClosed_low (E : Finset Site) (l : List (Cost × ℚ≥0)) :
    IsClosed {w : E → ℝ≥0 | Low (castList l) (extend E w)} := by
  have : {w : E → ℝ≥0 | Low (castList l) (extend E w)} =
      ⋃ x ∈ {x | x ∈ l}, {w | x.1.eval (extend E w) ≤ (x.2 : ℝ≥0)} := by
    ext w; simp [low_castList_iff]
  rw [this]
  exact l.finite_toSet.isClosed_biUnion fun x _ =>
    isClosed_le (x.1.continuous_eval_extend E) continuous_const

theorem lowProb_eq_pi (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (l : List (Cost × ℚ≥0)) :
    lowProb ν l = (Measure.pi fun _ : lowEdges l => ν)
      {w | Low (castList l) (extend (lowEdges l) w)} := by
  rw [← map_coord ν, Measure.map_apply (Measurable.of_eval fun e : lowEdges l => measurable_coord e.1)
    (isClosed_low _ l).measurableSet, lowProb]
  congr 1
  ext ω
  exact low_extend_iff.symm

theorem measurableSet_low (l : List (Cost × ℚ≥0)) :
    MeasurableSet {ω : Config | Low (castList l) (coord ω)} := by
  have h : Measurable fun (ω : Config) (e : lowEdges l) => coord ω e :=
    Measurable.of_eval fun e => measurable_coord e.1
  have := h (isClosed_low (lowEdges l) l).measurableSet
  convert this using 1
  ext ω
  exact low_extend_iff.symm

theorem capMean_eq_pi (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (t : Cost) (A : ℕ) :
    capMean ν t A = ∫⁻ w, ((Min.min (t.eval (extend t.edges.toFinset w)) A : ℝ≥0) : ℝ≥0∞)
      ∂Measure.pi fun _ : t.edges.toFinset => ν :=
  lintegral_law ν t.edges.toFinset
    (Φ := fun w => ((Min.min (t.eval w) A : ℝ≥0) : ℝ≥0∞))
    (fun w => by rw [t.eval_extend (by simp)])
    ((t.continuous_eval_extend _).min continuous_const).measurable.coe_nnreal_ennreal

/-! ### Weak perturbation -/

theorem tendsto_pi (E : Finset Site) (ν : ProbabilityMeasure ℝ≥0) :
    Tendsto (fun ν' : ProbabilityMeasure ℝ≥0 => ProbabilityMeasure.pi fun _ : E => ν') (𝓝 ν)
      (𝓝 (ProbabilityMeasure.pi fun _ : E => ν)) :=
  (ProbabilityMeasure.continuous_pi.comp (_root_.continuous_pi fun _ => continuous_id)).tendsto ν

theorem eventually_lowProb_lt {ν : ProbabilityMeasure ℝ≥0} {l : List (Cost × ℚ≥0)} {p : ℝ≥0∞}
    (h : lowProb ν l < p) : ∀ᶠ ν' : ProbabilityMeasure ℝ≥0 in 𝓝 ν, lowProb ν' l < p := by
  rw [lowProb_eq_pi] at h
  have := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (tendsto_pi (lowEdges l) ν)
    (isClosed_low (lowEdges l) l)
  filter_upwards [eventually_lt_of_limsup_lt (this.trans_lt h)] with ν' hν'
  rw [lowProb_eq_pi]
  exact hν'

/-- The mean of a bounded continuous function of finitely many weights is continuous in the
law. -/
theorem continuous_lintegral_law (E : Finset Site) {Φ : (Site → ℝ≥0) → ℝ≥0}
    (hΦ : ∀ w : Site → ℝ≥0, Φ (extend E fun e => w e) = Φ w)
    (hc : Continuous fun w : E → ℝ≥0 => Φ (extend E w)) {C : ℝ≥0} (hC : ∀ w, Φ w ≤ C) :
    Continuous fun ν : ProbabilityMeasure ℝ≥0 => ∫⁻ ω, (Φ (coord ω) : ℝ≥0∞) ∂law ν := by
  refine continuous_iff_continuousAt.2 fun ν => ?_
  let f : (E → ℝ≥0) →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfBound
    ⟨fun w => Φ (extend E w), hc⟩ C (fun x y => by
        rw [NNReal.dist_eq]
        exact abs_sub_le_iff.2 ⟨(sub_le_self _ (NNReal.coe_nonneg _)).trans
          (NNReal.coe_le_coe.2 (hC _)), (sub_le_self _ (NNReal.coe_nonneg _)).trans
          (NNReal.coe_le_coe.2 (hC _))⟩)
  have := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 (tendsto_pi E ν)) f
  have h : ∀ ν : ProbabilityMeasure ℝ≥0, ∫⁻ ω, (Φ (coord ω) : ℝ≥0∞) ∂law ν =
      ∫⁻ w, (Φ (extend E w) : ℝ≥0∞) ∂Measure.pi fun _ : E => (ν : Measure ℝ≥0) := fun ν =>
    lintegral_law ν E (Φ := fun w => (Φ w : ℝ≥0∞)) (fun w => by rw [hΦ])
      hc.measurable.coe_nnreal_ennreal
  simp only [ContinuousAt, h]
  exact this

theorem continuous_capMean (t : Cost) (A : ℕ) :
    Continuous fun ν : ProbabilityMeasure ℝ≥0 => capMean ν t A :=
  continuous_lintegral_law t.edges.toFinset (Φ := fun w => Min.min (t.eval w) A)
    (fun w => by rw [t.eval_extend (by simp)])
    ((t.continuous_eval_extend _).min continuous_const) (C := A) fun _ => min_le_right _ _

/-! ### Laws with rational atoms of equal mass -/

/-- The uniform law on `K` labels. -/
noncomputable def unif (K : ℕ) : Measure (Fin K) := (K : ℝ≥0∞)⁻¹ • Measure.count

instance (K : ℕ) [NeZero K] : IsProbabilityMeasure (unif K) := ⟨by
  simp [unif, Measure.count_univ, ENNReal.inv_mul_cancel, NeZero.ne]⟩

/-- The law with an atom of mass `1/K` at each of `K` rational points. -/
noncomputable def gridLaw {K : ℕ} (v : Fin K → ℚ≥0) : Measure ℝ≥0 :=
  (unif K).map fun k => (v k : ℝ≥0)

instance {K : ℕ} [NeZero K] (v : Fin K → ℚ≥0) : IsProbabilityMeasure (gridLaw v) :=
  inferInstanceAs (IsProbabilityMeasure ((unif K).map _))

/-- The average of a function of finitely many weights over all choices of labels. -/
def gridAvg {K : ℕ} (v : Fin K → ℚ≥0) (E : Finset Site) (φ : (Site → ℚ≥0) → ℚ≥0) : ℚ≥0 :=
  (∑ σ : E → Fin K, φ (extend E fun e => v (σ e))) / (K : ℚ≥0) ^ E.card

theorem extend_cast {E : Finset Site} (w : E → ℚ≥0) :
    (fun e => ((extend E w e : ℚ≥0) : ℝ≥0)) = extend E fun e => (w e : ℝ≥0) := by
  funext e
  unfold extend
  split_ifs <;> simp

theorem lintegral_gridLaw {K : ℕ} [NeZero K] (v : Fin K → ℚ≥0) (E : Finset Site)
    {Φ : (Site → ℝ≥0) → ℝ≥0} {φ : (Site → ℚ≥0) → ℚ≥0}
    (hΦ : ∀ w : Site → ℝ≥0, Φ (extend E fun e => w e) = Φ w)
    (hm : Measurable fun w : E → ℝ≥0 => Φ (extend E w))
    (hφ : ∀ w : Site → ℚ≥0, Φ (fun e => (w e : ℝ≥0)) = φ w) :
    ∫⁻ ω, (Φ (coord ω) : ℝ≥0∞) ∂law (gridLaw v) = ((gridAvg v E φ : ℚ≥0) : ℝ≥0) := by
  classical
  rw [lintegral_law (gridLaw v) E (Φ := fun w => (Φ w : ℝ≥0∞)) (fun w => by rw [hΦ])
    hm.coe_nnreal_ennreal]
  have hpi : (Measure.pi fun _ : E => gridLaw v) =
      (Measure.pi fun _ : E => unif K).map fun σ e => (v (σ e) : ℝ≥0) :=
    (Measure.pi_map_pi fun _ => (measurable_of_finite _).aemeasurable).symm
  rw [hpi, lintegral_map hm.coe_nnreal_ennreal (measurable_of_finite _), lintegral_fintype]
  have hs : ∀ σ : E → Fin K, (Measure.pi fun _ : E => unif K) {σ} = ((K : ℝ≥0∞)⁻¹) ^ E.card := by
    intro σ
    rw [Measure.pi_singleton]
    simp [unif]
  simp_rw [hs, ← extend_cast, hφ]
  rw [← Finset.sum_mul, gridAvg]
  have hK : ((K : ℝ≥0) ^ E.card) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne K))
  rw [NNRat.cast_div, NNRat.cast_pow, NNRat.cast_natCast, ENNReal.coe_div hK, div_eq_mul_inv,
    ENNReal.coe_pow, ENNReal.coe_natCast, ENNReal.inv_pow]
  congr 1
  have h1 := map_sum (NNRat.castHom ℝ≥0) (fun σ : E → Fin K => φ (extend E fun e => v (σ e)))
    Finset.univ
  exact ((congrArg _ h1).trans (map_sum ENNReal.ofNNRealHom _ _)).symm

end LimitShapes
