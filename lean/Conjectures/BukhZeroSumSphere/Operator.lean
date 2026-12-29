import Mathlib.Analysis.InnerProductSpace.Adjoint
import Conjectures.BukhZeroSumSphere.Kernel

/-!
# The averaging operators on square-integrable functions

`sop t` is the bounded operator on `L²` of the sphere whose bilinear form is the mean of
`f p * f' q` over a uniform pair of unit vectors with inner product `t`. It is a self-adjoint
contraction and is given almost everywhere by the explicit average `avg t`.
-/

noncomputable section

open MeasureTheory Filter Topology Module
open scoped RealInnerProductSpace

namespace BukhZeroSumSphere

theorem inner_real (a b : ℝ) : ⟪a, b⟫ = a * b := by simp [mul_comm]

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Real square-integrable functions on the sphere. -/
abbrev L2 := Lp ℝ 2 (sph E)

variable {E}

/-- Evaluation at the image of a fixed unit vector under a random isometry. -/
def pt {p : E} (hp : ‖p‖ = 1) : L2 E →ₗᵢ[ℝ] Lp ℝ 2 (haar E) :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun g => act g p) (mp_act hp)

theorem coe_pt {p : E} (hp : ‖p‖ = 1) (f : L2 E) : pt hp f =ᵐ[haar E] fun g => f (act g p) :=
  Lp.coeFn_compMeasurePreserving f (mp_act hp)

open Classical in
/-- The averaging operator at inner product `t`. -/
def sop (t : ℝ) : L2 E →L[ℝ] L2 E :=
  if h : ∃ q : E, ‖q‖ = 1 ∧ ⟪pole E, q⟫ = t then
    ContinuousLinearMap.adjoint (pt (norm_pole E)).toContinuousLinearMap ∘L
      (pt h.choose_spec.1).toContinuousLinearMap
  else 0

theorem inner_pt {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (f f' : L2 E) :
    ⟪pt hp f, pt hq f'⟫ = ∫ g, f (act g p) * f' (act g q) ∂haar E := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coe_pt hp f, coe_pt hq f'] with g h1 h2
  rw [h1, h2, inner_real]

theorem inner_sop {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (f f' : L2 E) :
    ⟪f, sop ⟪p, q⟫ f'⟫ = ∫ g, f (act g p) * f' (act g q) ∂haar E := by
  have h : ∃ q' : E, ‖q'‖ = 1 ∧ ⟪pole E, q'⟫ = ⟪p, q⟫ := by
    obtain ⟨k, hk, -⟩ := exists_act_eq (p := p) (p' := pole E) (by rw [hp, norm_pole])
    exact ⟨act k q, by rw [norm_act, hq], by rw [← hk, inner_act]⟩
  rw [sop, dite_eq_left h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  refine (inner_pt (norm_pole E) h.choose_spec.1 f f').trans ?_
  exact integral_pair (by rw [hp, norm_pole]) (by rw [hq, h.choose_spec.1]) h.choose_spec.2
    fun x y => f x * f' y

theorem inner_sop_comm (t : ℝ) (f f' : L2 E) : ⟪f, sop t f'⟫ = ⟪sop t f, f'⟫ := by
  by_cases h : ∃ q : E, ‖q‖ = 1 ∧ ⟪pole E, q⟫ = t
  · obtain ⟨q, hq, rfl⟩ := h
    rw [inner_sop (norm_pole E) hq, real_inner_comm f' (sop _ f), real_inner_comm q (pole E),
      inner_sop hq (norm_pole E)]
    simp only [mul_comm]
  · simp [sop, h]

theorem norm_sop_le (t : ℝ) (f : L2 E) : ‖sop t f‖ ≤ ‖f‖ := by
  by_cases h : ∃ q : E, ‖q‖ = 1 ∧ ⟪pole E, q⟫ = t
  · rw [sop, dite_eq_left h]
    rw [ContinuousLinearMap.comp_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    refine (mul_le_mul_of_nonneg_right (LinearIsometry.norm_toContinuousLinearMap_le _)
      (norm_nonneg _)).trans ?_
    rw [one_mul]
    exact (LinearIsometry.norm_map _ _).le
  · simp [sop, h]

theorem integral_sph {p : E} (hp : ‖p‖ = 1) {φ : E → ℝ} (hφ : AEStronglyMeasurable φ (sph E)) :
    ∫ x, φ x ∂sph E = ∫ g, φ (act g p) ∂haar E := by
  have h := integral_map (μ := haar E) (measurable_act_left p).aemeasurable
    (f := φ) (by rw [(mp_act hp).map_eq]; exact hφ)
  rwa [(mp_act hp).map_eq] at h

/-- A measurable function that is bounded on the unit sphere. -/
def Bdd (f : E → ℝ) : Prop := Measurable f ∧ ∃ C, ∀ x, ‖x‖ = 1 → |f x| ≤ C

omit [Nontrivial E] in
theorem Bdd.of_continuous {f : E → ℝ} (hf : Continuous f) : Bdd f := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨hf.measurable, C, fun x hx => hC x (by simpa using hx)⟩

theorem Bdd.memLp {f : E → ℝ} (hf : Bdd f) (p : ENNReal) : MemLp f p (sph E) := by
  obtain ⟨hm, C, hC⟩ := hf
  exact MemLp.of_bound hm.aestronglyMeasurable C (ae_norm.mono fun x hx => hC x hx)

theorem Bdd.integrable {f : E → ℝ} (hf : Bdd f) : Integrable f (sph E) :=
  memLp_one_iff_integrable.mp (hf.memLp 1)

/-- A bounded measurable function as an element of `L²`. -/
def Bdd.toL {f : E → ℝ} (hf : Bdd f) : L2 E := (hf.memLp 2).toLp f

theorem Bdd.coe_toL {f : E → ℝ} (hf : Bdd f) : hf.toL =ᵐ[sph E] f := MemLp.coeFn_toLp _

theorem Bdd.inner {f f' : E → ℝ} (hf : Bdd f) (hf' : Bdd f') :
    ⟪hf.toL, hf'.toL⟫ = ∫ x, f x * f' x ∂sph E := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coe_toL, hf'.coe_toL] with x h1 h2
  rw [h1, h2, inner_real]

theorem Bdd.inner_sop {f f' : E → ℝ} (hf : Bdd f) (hf' : Bdd f') {p q : E} (hp : ‖p‖ = 1)
    (hq : ‖q‖ = 1) : ⟪hf.toL, sop ⟪p, q⟫ hf'.toL⟫ = ∫ g, f (act g p) * f' (act g q) ∂haar E := by
  rw [BukhZeroSumSphere.inner_sop hp hq]
  refine integral_congr_ae ?_
  filter_upwards [(mp_act hp).quasiMeasurePreserving.ae hf.coe_toL,
    (mp_act hq).quasiMeasurePreserving.ae hf'.coe_toL] with g h1 h2
  rw [h1, h2]

/-- The mean over the unit vectors at inner product `t` with `x`. -/
def avg (t : ℝ) (f : E → ℝ) (x : E) : ℝ := ∫ z, f (tilt t x z) ∂sph E

theorem avg_act (t : ℝ) (f : E → ℝ) (g : O E) (x : E) :
    avg t f (act g x) = ∫ z, f (act g (tilt t x z)) ∂sph E := by
  rw [avg, ← integral_act g]
  simp only [act_tilt]

theorem Bdd.avg (hd : 2 ≤ finrank ℝ E) {t : ℝ} (ht : |t| ≤ 1) {f : E → ℝ} (hf : Bdd f) :
    Bdd (avg t f) := by
  obtain ⟨hm, C, hC⟩ := hf
  refine ⟨?_, C, fun x hx => ?_⟩
  · have : StronglyMeasurable fun y : E × E => f (tilt t y.1 y.2) :=
      (hm.comp (measurable_tilt t)).stronglyMeasurable
    exact this.integral_prod_right.measurable
  · have h := norm_integral_le_of_norm_le_const (μ := sph E) (f := fun z => f (tilt t x z)) (C := C)
      ((ae_perp hd hx).mono fun z hz => hC _ (norm_tilt ht hx hz))
    simpa [BukhZeroSumSphere.avg] using h

/-- The operator is given by the explicit average. -/
theorem Bdd.sop (hd : 2 ≤ finrank ℝ E) {t : ℝ} (ht : |t| ≤ 1) {f : E → ℝ} (hf : Bdd f) :
    sop t hf.toL = (hf.avg hd ht).toL := by
  refine ext_inner_left ℝ fun u => ?_
  have hp := norm_pole E
  obtain ⟨hm, C, hC⟩ := id hf
  have hu : Integrable u (sph E) := (Lp.memLp u).integrable (by norm_num)
  have hu' : Integrable (fun g => u (act g (pole E))) (haar E) :=
    (mp_act hp).integrable_comp_of_integrable hu
  have hz : ∀ᵐ z ∂sph E, ⟪u, BukhZeroSumSphere.sop t hf.toL⟫ =
      ∫ g, u (act g (pole E)) * f (act g (tilt t (pole E) z)) ∂haar E := by
    filter_upwards [ae_perp hd hp] with z hz
    have hq := norm_tilt ht hp hz
    have h := BukhZeroSumSphere.inner_sop hp hq u hf.toL
    rw [inner_tilt t hp] at h
    rw [h]
    refine integral_congr_ae ?_
    filter_upwards [(mp_act hq).quasiMeasurePreserving.ae hf.coe_toL] with g h2
    rw [h2]
  have h1 : ⟪u, BukhZeroSumSphere.sop t hf.toL⟫ =
      ∫ z, ∫ g, u (act g (pole E)) * f (act g (tilt t (pole E) z)) ∂haar E ∂sph E := by
    rw [← integral_congr_ae hz]; simp
  have h2 : ⟪u, (hf.avg hd ht).toL⟫ =
      ∫ g, u (act g (pole E)) * BukhZeroSumSphere.avg t f (act g (pole E)) ∂haar E := by
    rw [L2.inner_def]
    have h3 : (fun x => ⟪u x, (hf.avg hd ht).toL x⟫) =ᵐ[sph E]
        fun x => u x * BukhZeroSumSphere.avg t f x := by
      filter_upwards [(hf.avg hd ht).coe_toL] with x hx
      rw [hx, inner_real]
    rw [integral_congr_ae h3]
    exact integral_sph hp ((Lp.aestronglyMeasurable u).mul (hf.avg hd ht).1.aestronglyMeasurable)
  rw [h1, h2, integral_integral_swap]
  · refine integral_congr_ae (ae_of_all _ fun g => ?_)
    simp only
    rw [integral_const_mul, avg_act]
  · refine Integrable.mul_bdd (c := C) (hu'.comp_snd (sph E)) ?_ ?_
    · have h4 : Measurable fun y : E × O E => act y.2 (tilt t (pole E) y.1) :=
        measurable_act.comp (measurable_snd.prodMk
          ((measurable_tilt t).comp (measurable_const.prodMk measurable_fst)))
      exact (hm.comp h4).aestronglyMeasurable
    · have h5 : ∀ᵐ y : E × O E ∂(sph E).prod (haar E), ‖perp (pole E) y.1‖ = 1 :=
        Measure.quasiMeasurePreserving_fst.ae (ae_perp hd hp)
      filter_upwards [h5] with y hy
      exact hC _ (by rw [norm_act, norm_tilt ht hp hy])

end BukhZeroSumSphere
