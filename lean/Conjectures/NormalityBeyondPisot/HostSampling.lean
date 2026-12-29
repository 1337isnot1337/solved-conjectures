import Conjectures.NormalityBeyondPisot.Source
import Conjectures.NormalityBeyondPisot.SparseAverage
import Conjectures.NormalityBeyondPisot.Concentration
import Conjectures.NormalityBeyondPisot.TimeLimit

/-!
# The branch lemma data for a positive entropy source

A digit source with the initial point itself as the sampled coordinate satisfies the hypotheses of
the branch lemma. The joint limits have a uniform phase and the pair (conditional law, point) is
dominated by a multiple of its stationary law.
-/

open MeasureTheory Filter Topology Set Real ProbabilityTheory
open PisotRajchmanNormality BugeaudCantorSelfNormal
open scoped ENNReal BoundedContinuousFunction

namespace NormalityBeyondPisot

open Sampling

namespace DigitSource

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] {a b : ℝ} {P : Measure Ω}
  [IsProbabilityMeasure P] {S : Ω → Ω} {y : Ω → ℝ} {E : ℕ → Ω → Fin (⌊a⌋₊ + 1)} {lam : Ω → Law}

/-- The conditional law of the sample given the point. -/
noncomputable def given (P : Measure Ω) [IsFiniteMeasure P] (y : Ω → ℝ) : Kernel ℝ Ω := condDistrib id y P

instance : IsMarkovKernel (given P y) := by unfold given; infer_instance

lemma given_disint (hy : Measurable y) : (P.map y) ⊗ₘ given P y = P.map fun ω => (y ω, ω) :=
  compProd_map_condDistrib hy.aemeasurable aemeasurable_id

lemma given_comp (hy : Measurable y) : given P y ∘ₘ (P.map y) = P := by
  have := congrArg Measure.snd (given_disint (P := P) hy)
  rw [Measure.snd_compProd] at this
  rw [this, Measure.snd, Measure.map_map measurable_snd (hy.prodMk measurable_id')]
  exact Measure.map_id

/-- The factor in the domination of the joint limits. -/
noncomputable def domConst (a b : ℝ) : ℝ := (⌊logb b a⌋₊ + 1) / logb b a

variable (h : DigitSource a P S y E lam) (hb : 1 < b)
include h hb

omit [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure P] in
lemma logb_pos : 0 < logb b a := Real.logb_pos hb h.one_lt

omit [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure P] in
lemma domConst_pos : 0 < domConst a b := div_pos (by positivity) (h.logb_pos hb)

/-- The pair (conditional law, point) with values in a compact space. -/
noncomputable def pair (h : DigitSource a P S y E lam) (ω : Ω) : Law × Icc (0 : ℝ) 1 :=
  (lam ω, ⟨y ω, (h.mem ω).1, (h.mem ω).2.le⟩)

omit [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure P] hb in
lemma measurable_pair : Measurable h.pair := h.measurable_lam.prodMk h.measurable_y.subtype_mk

/-- The averages along the depths are dominated by the stationary law. -/
lemma dominated : ∀ᵐ u ∂(P.map y), ∀ g : C(Law × Icc (0 : ℝ) 1, ℝ), (∀ p, 0 ≤ g p) → ∀ η > 0,
    (∀ᶠ N : ℕ in atTop, avg (given P y) N u (fun k ω => g (h.pair (S^[natDepth a b k] ω)))
      ≤ domConst a b * ∫ ω, g (h.pair ω) ∂P + η) ∧
    ∀ q : ℕ, ∀ᶠ N : ℕ in atTop, avg (given P y) N u (fun k ω => g (h.pair (S^[depth a b q k] ω)))
      ≤ domConst a b * ∫ ω, g (h.pair ω) ∂P + η := by
  have hl := h.logb_pos hb
  filter_upwards [ae_tendsto_orbit_mean h.ergodic (given_comp h.measurable_y) h.measurable_pair] with u hu g hg η hη
  have h0 : ∀ j, 0 ≤ ∫ ω, g (h.pair (S^[j] ω)) ∂(given P y u) := fun j => integral_nonneg fun ω => hg _
  refine ⟨?_, fun q => ?_⟩
  · refine sparse_average_le h0 (hu g) hl (d := natDepth a b) (K := 0) ?_ ?_ hη
    · exact fun k k' _ hk => floor_div_spread hl hk
    · intro k; rw [add_zero]; exact Nat.floor_le (by positivity)
  · exact sparse_average_le h0 (hu g) hl (d := depth a b q) (fun k k' _ hk => depth_spread hl hk)
      (depth_le hl q) hη

omit mΩ [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure P] h hb in
lemma coord_one : coord (fun _ => 1) (fun _ => 0) y = y := by ext ω; simp [coord]

/-- **The branch lemma applies.** -/
theorem sampling {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf' : ∀ u, deriv f u ≠ 0) :
    Sampling (history E) P (given P y) a b f 0 1 y (fun _ => 1) (fun _ => 0) (fun m ω => lam (S^[m] ω)) where
  one_lt_a := h.one_lt
  one_lt_b := hb
  contDiff := hf
  deriv_ne := hf'
  measurable_x := h.measurable_y
  le := h.history_le
  measurable_c := measurable_const
  measurable_h := measurable_const
  mem_x ω := ⟨(h.mem ω).1, (h.mem ω).2.le⟩
  mem_c _ := ⟨(inv_lt_one_of_one_lt₀ hb).le, le_rfl⟩
  mem_y ω := by rw [coord_one]; exact h.mem ω
  atomless_x := h.atomless_y
  atomless_y := by rw [coord_one]; exact h.atomless_y
  disint := given_disint h.measurable_y
  law m := by rw [coord_one]; exact h.law_iterate m
  diffuse := by
    have hprob := (Measure.isProbabilityMeasure_map_iff (μ := P) h.measurable_lam.aemeasurable).2 inferInstance
    filter_upwards [h.dominated hb] with u hu ε hε
    refine diffuse_of_dominated (Lam := fun q k ω => lam (S^[depth a b q k] ω))
      (by linarith [h.one_lt]) hb (fun q k => h.measurable_lam.comp (h.ergodic.measurable.iterate _))
      h.atomless_lam (C := domConst a b) (fun q g hg η hη => ?_) hε
    have h1 := (hu (g.toContinuousMap.comp ⟨Prod.fst, continuous_fst⟩) (fun p => hg _) η hη).2 q
    rw [integral_map h.measurable_lam.aemeasurable g.continuous.aestronglyMeasurable]
    exact h1

/-- The observed quadruple. -/
noncomputable def obs (_ : DigitSource a P S y E lam) (b : ℝ) (f : ℝ → ℝ) : ℕ → Ω → ℝ × Law × ℝ × ℝ :=
  observe a b f (fun _ => 1) (fun _ => 0) y fun m ω => lam (S^[m] ω)

omit [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure P] hb in
lemma obs_eq (f : ℝ → ℝ) (k : ℕ) (ω : Ω) : h.obs b f k ω = (rot (logb b a) k, lam (S^[natDepth a b k] ω),
    (greedy b)^[k] (f (y ω)), (greedy a)^[natDepth a b k] (y ω)) := by
  rw [obs, observe, coord_one]
  congr 1
  rw [phase, rot, logb_one, sub_zero]; rfl

omit [IsProbabilityMeasure P] h in
/-- The phase of a joint limit is uniform. -/
lemma limit_phase [IsProbabilityMeasure P] (h : DigitSource a P S y E lam) (hirr : Irrational (logb b a)) {f : ℝ → ℝ} {u : ℝ} {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) {Q : Measure (ℝ × Law × ℝ × ℝ)} [IsProbabilityMeasure Q]
    (hQ : IsTimeLimit (given P y) u (h.obs b f) l Q) : Q.map (fun q => q.1) = unif (logb b a) := by
  have hQm := (Measure.isProbabilityMeasure_map_iff (μ := Q) (f := fun q : ℝ × Law × ℝ × ℝ => q.1)
    measurable_fst.aemeasurable).2 inferInstance
  refine uniform_phase (h.logb_pos hb) hirr hl fun g => ?_
  have h1 := hQ (g.compContinuous ⟨fun q : ℝ × Law × ℝ × ℝ => q.1, continuous_fst⟩)
  rw [integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable]
  refine h1.congr fun N => ?_
  rw [avg]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, h.obs_eq]
  simp

/-- **Domination of the joint limits.** -/
theorem limit_dominated (f : ℝ → ℝ) : ∀ᵐ u ∂(P.map y), ∀ l : Filter ℕ, l.NeBot → l ≤ atTop →
    ∀ Q : Measure (ℝ × Law × ℝ × ℝ), IsProbabilityMeasure Q → IsTimeLimit (given P y) u (h.obs b f) l Q →
      Q.map (fun q => (q.2.1, q.2.2.2)) ≤ ENNReal.ofReal (domConst a b) • P.map fun ω => (lam ω, y ω) := by
  have hC := h.domConst_pos hb
  filter_upwards [h.dominated hb] with u hu l hl hla Q hQ hlim
  have hpm : Measurable fun ω => (lam ω, y ω) := h.measurable_lam.prodMk h.measurable_y
  have hproj : Continuous fun q : ℝ × Law × ℝ × ℝ => (q.2.1, q.2.2.2) := by fun_prop
  have hρ := (Measure.isProbabilityMeasure_map_iff (μ := P) hpm.aemeasurable).2 inferInstance
  have hfin : IsFiniteMeasure (ENNReal.ofReal (domConst a b) • P.map fun ω => (lam ω, y ω)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine Measure.le_iff.2 fun T hT => ?_
  have h1 := measure_le_add_of_integral_le (Q := Q.map fun q => (q.2.1, q.2.2.2))
    (S := ENNReal.ofReal (domConst a b) • P.map fun ω => (lam ω, y ω)) (ε := 0) le_rfl ?_ hT
  · rwa [ENNReal.ofReal_zero, add_zero] at h1
  intro g hg _
  rw [add_zero, integral_smul_measure, ENNReal.toReal_ofReal hC.le, smul_eq_mul,
    integral_map hproj.measurable.aemeasurable g.continuous.aestronglyMeasurable,
    integral_map hpm.aemeasurable g.continuous.aestronglyMeasurable]
  refine le_of_forall_pos_le_add fun η hη => ?_
  have h2 := (hu (g.toContinuousMap.comp ⟨fun p : Law × Icc (0 : ℝ) 1 => (p.1, p.2.1), by fun_prop⟩)
    (fun p => hg _) η hη).1
  refine le_of_tendsto (hlim (g.compContinuous ⟨_, hproj⟩)) ((h2.filter_mono hla).mono fun N hN => ?_)
  refine le_trans (le_of_eq ?_) hN
  rw [avg, avg]
  congr 1
  refine Finset.sum_congr rfl fun k _ => integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, h.obs_eq,
    ← h.y_iterate]
  rfl

end DigitSource

end NormalityBeyondPisot
