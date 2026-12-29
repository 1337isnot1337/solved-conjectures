import Conjectures.PisotRajchmanNormality.Phase
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Uniform distribution modulo one and countable families of tests
-/

open MeasureTheory Filter Topology Finset
open scoped BoundedContinuousFunction

namespace PisotRajchmanNormality

/-- Character criterion for uniform distribution modulo one. -/
theorem equidistributes_circle_iff {x : ℕ → ℝ} :
    Equidistributes (fun n => (x n : UnitAddCircle)) volume ↔
      ∀ a : ℤ, a ≠ 0 → Tendsto (avg fun n => ex (a * x n)) atTop (𝓝 0) := by
  have key : Equidistributes (fun n => (x n : UnitAddCircle)) volume ↔
      Equidistributes (fun (n : ℕ) (_ : Unit) => (x n : UnitAddCircle)) volume := by
    have h0 := measurePreserving_eval (fun _ : Unit => (volume : Measure UnitAddCircle)) ()
    constructor
    · intro h
      have h1 := h.map (F := fun (z : UnitAddCircle) (_ : Unit) => z) (by fun_prop)
        (ae_of_all _ fun z => by fun_prop)
      have h2 : (volume : Measure UnitAddCircle).map (fun z (_ : Unit) => z) = volume := by
        rw [volume_pi]
        refine (Measure.pi_eq fun s hs => ?_).symm
        rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs), Fintype.prod_unique]
        congr 1; ext z; simp only [Set.mem_pi, Set.mem_preimage, Set.mem_univ, true_imp_iff]
        exact ⟨fun h => h _, fun h _ => h⟩
      rwa [h2] at h1
    · intro h
      have h1 := h.map (F := fun z : UnitAddTorus Unit => z ()) (by fun_prop)
        (ae_of_all _ fun z => (continuous_apply ()).continuousAt)
      rw [volume_pi] at h1
      rwa [h0.map_eq] at h1
  rw [key, equidistributes_torus_iff]
  have e1 : ∀ (k : Unit → ℤ) n, UnitAddTorus.mFourier k (fun _ => (x n : UnitAddCircle))
      = ex (k () * x n) := by
    intro k n
    rw [mFourier_coe k fun _ => x n]
    simp
  simp only [e1]
  constructor
  · intro h a ha
    exact h (fun _ => a) fun h0 => ha (congrFun h0 ())
  · intro h k hk
    exact h (k ()) fun h0 => hk (funext fun _ => h0)

lemma ae_ne_zero_circle : ∀ᵐ z : UnitAddCircle, z ≠ 0 := by
  have h3 := AddCircle.measurePreserving_mk (1 : ℝ) 0
  rw [zero_add] at h3
  rw [← h3.map_eq]
  refine (ae_map_iff (p := fun z : UnitAddCircle => z ≠ 0) h3.measurable.aemeasurable
    (measurableSet_singleton 0).compl).2 ?_
  filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ)),
    ae_restrict_mem measurableSet_Ioc] with t h5 h6 h7
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h7
  rw [zsmul_eq_mul, mul_one] at hn
  have h8 : (0 : ℝ) < n := hn ▸ h6.1
  have h9 : (n : ℝ) < 1 := hn ▸ lt_of_le_of_ne h6.2 h5
  have h10 : 0 < n := by exact_mod_cast h8
  have h11 : n < 1 := by exact_mod_cast h9
  omega

/-- Uniform distribution of the fractional parts on the unit interval. -/
lemma Equidistributes.fract {x : ℕ → ℝ}
    (h : Equidistributes (fun n => (x n : UnitAddCircle)) volume) :
    Equidistributes (fun n => Int.fract (x n)) (volume.restrict (Set.Ioc 0 1)) := by
  let F : UnitAddCircle → ℝ := fun z => (AddCircle.equivIco 1 0 z : ℝ)
  have hF : ∀ t : ℝ, F t = Int.fract t := fun t => by
    simp only [F]; rw [AddCircle.coe_equivIco_mk_apply]; simp
  have hc : ∀ z : UnitAddCircle, z ≠ 0 → ContinuousAt F z := fun z hz =>
    continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco 1 0 (by simpa using hz))
  have hFm : Measurable F := by
    refine measurable_of_continuousOn_compl_singleton 0 fun z hz => (hc z hz).continuousWithinAt
  have h1 := h.map hFm (by filter_upwards [ae_ne_zero_circle] with z hz using hc z hz)
  have h2 : (volume : Measure UnitAddCircle).map F = volume.restrict (Set.Ioc 0 1) := by
    have h3 := AddCircle.measurePreserving_mk (1 : ℝ) 0
    rw [zero_add] at h3
    rw [← h3.map_eq, Measure.map_map hFm h3.measurable]
    have h4 : (F ∘ fun t : ℝ => (t : UnitAddCircle)) =ᵐ[volume.restrict (Set.Ioc (0:ℝ) 1)] id := by
      have : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioc (0:ℝ) 1), t ≠ 1 := ae_restrict_of_ae
        (Measure.ae_ne _ _)
      filter_upwards [this, ae_restrict_mem measurableSet_Ioc] with t h5 h6
      simp only [Function.comp, hF, id]
      exact Int.fract_eq_self.2 ⟨h6.1.le, lt_of_le_of_ne h6.2 h5⟩
    exact (Measure.map_congr h4).trans Measure.map_id
  rw [h2] at h1
  simpa only [hF] using h1

/-- For sequences and probabilities living in a compact set, equidistribution can be tested on
countably many functions. -/
lemma exists_countable_tests {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {K : Set X} (hK : IsCompact K) :
    ∃ g : ℕ → X →ᵇ ℝ, ∀ (x : ℕ → X) (P : Measure X), IsProbabilityMeasure P →
      (∀ n, 1 ≤ n → x n ∈ K) → P Kᶜ = 0 →
      (∀ i, Tendsto (avg fun n => g i (x n)) atTop (𝓝 (∫ y, g i y ∂P))) → Equidistributes x P := by
  have := isCompact_iff_compactSpace.1 hK
  have hext : ∀ φ : K →ᵇ ℝ, ∃ g : X →ᵇ ℝ, ‖g‖ = ‖φ‖ ∧ g.domRestrict K = φ := fun φ =>
    BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed φ hK.isClosed
  choose e _ he using hext
  let d : ℕ → C(K, ℝ) := TopologicalSpace.denseSeq _
  refine ⟨fun i => e (BoundedContinuousFunction.mkOfCompact (d i)), fun x P hP hx hPK h f => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.1
    (TopologicalSpace.denseRange_denseSeq C(K, ℝ) (f.toContinuousMap.restrict K)) (ε / 3)
    (by positivity)
  set g := e (BoundedContinuousFunction.mkOfCompact (d i)) with hg
  have hfg : ∀ y ∈ K, |f y - g y| ≤ ε / 3 := by
    intro y hy
    have h1 := ContinuousMap.dist_apply_le_dist (f := f.toContinuousMap.restrict K) (g := d i)
      ⟨y, hy⟩
    have h2 : g y = d i ⟨y, hy⟩ :=
      DFunLike.congr_fun (he (BoundedContinuousFunction.mkOfCompact (d i))) ⟨y, hy⟩
    rw [h2, ← Real.dist_eq]
    exact h1.trans hi.le
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 (h i) (ε / 3) (by positivity)
  refine ⟨N0, fun N hN => ?_⟩
  have h1 : dist (avg (fun n => f (x n)) N) (avg (fun n => g (x n)) N) ≤ ε / 3 := by
    rw [dist_eq_norm, ← avg_sub]
    exact norm_avg_le_const (by positivity) (fun n hn => hfg _ (hx n hn)) N
  have h2 : dist (∫ y, g y ∂P) (∫ y, f y ∂P) ≤ ε / 3 := by
    rw [dist_eq_norm, ← integral_sub (g.integrable P) (f.integrable P)]
    refine (norm_integral_le_of_norm_le_const (C := ε / 3) ?_).trans (by simp)
    have : ∀ᵐ y ∂P, y ∈ K := by rw [ae_iff]; exact hPK
    filter_upwards [this] with y hy
    rw [Real.norm_eq_abs, abs_sub_comm]; exact hfg y hy
  have h3 := hN0 N hN
  calc _ ≤ _ := dist_triangle4 _ (avg (fun n => g (x n)) N) (∫ y, g y ∂P) _
    _ < _ := by linarith

end PisotRajchmanNormality
