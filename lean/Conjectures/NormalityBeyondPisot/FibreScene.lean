import Conjectures.NormalityBeyondPisot.Twist
import Conjectures.NormalityBeyondPisot.SceneryFlow

/-!
# Sceneries of the fibre measures

Small balls around the coded point meet only the image of the fibre measure of the shifted code
under the map of the first letter. Hence a fine scenery of the fibre measure is, up to reflection,
a scenery of the fibre measure of the shifted code at an earlier time.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory Real
open PisotRajchmanNormality
open BugeaudCantorSelfNormal (shift shift_splice measurable_shift map_shift)
open scoped ENNReal

namespace NormalityBeyondPisot

/-- Reflection of `[-1, 1]`. -/
def negPt (v : Icc (-1 : ℝ) 1) : Icc (-1 : ℝ) 1 := ⟨-v.1, by constructor <;> linarith [v.2.1, v.2.2]⟩

lemma continuous_negPt : Continuous negPt := by unfold negPt; fun_prop

/-- Reflection of a scenery, if the parity is `true`. -/
noncomputable def reflect (s : Bool) (θ : Scene) : Scene :=
  if s then ProbabilityMeasure.map θ negPt else θ

/-- The sign of a parity. -/
def sgn (s : Bool) : ℝ := if s then -1 else 1

lemma abs_sgn (s : Bool) : |sgn s| = 1 := by cases s <;> simp [sgn]

lemma sgn_xor (s s' : Bool) : sgn (xor s s') = sgn s * sgn s' := by cases s <;> cases s' <;> simp [sgn]

lemma onLine_reflect (s : Bool) (θ : Scene) : onLine (reflect s θ) = (onLine θ).map fun v => sgn s * v := by
  cases s
  · simp only [reflect, sgn, Bool.false_eq_true, ite_false, one_mul]; exact Measure.map_id'.symm
  · simp only [reflect, sgn, ite_true]
    rw [onLine_apply, onLine_apply, ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_subtype_coe continuous_negPt.measurable,
      Measure.map_map (by fun_prop) measurable_subtype_coe]
    congr 1
    ext v; simp [negPt]

lemma reflect_reflect (s s' : Bool) (θ : Scene) : reflect s (reflect s' θ) = reflect (xor s s') θ := by
  refine onLine_injective ?_
  rw [onLine_reflect, onLine_reflect, onLine_reflect, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext v; simp only [Function.comp_apply, sgn_xor]; ring

/-- Magnification commutes with reflection. -/
lemma zoom_reflect (s : Bool) {θ : Scene} {w : ℝ} (h : onLine θ (ball 0 w) ≠ 0) :
    zoom w (reflect s θ) = reflect s (zoom w θ) := by
  have hm : Measurable fun v : ℝ => sgn s * v := by fun_prop
  have hpre : (fun v : ℝ => sgn s * v) ⁻¹' ball 0 w = ball 0 w := by
    ext v; rw [mem_preimage, mem_ball, mem_ball, sub_zero, sub_zero, abs_mul, abs_mul, abs_mul, abs_sgn, one_mul]
  have h1 : onLine (reflect s θ) (ball 0 w) = onLine θ (ball 0 w) := by
    rw [onLine_reflect, Measure.map_apply hm (measurableSet_ball _ _), hpre]
  refine onLine_injective ?_
  have hz : Measurable fun v : ℝ => exp w * (v - 0) := by fun_prop
  rw [zoom, zoom, onLine_scene (by rw [h1]; exact h) (measure_ne_top _ _), onLine_reflect s (scene _ _ _),
    onLine_scene h (measure_ne_top _ _), h1, onLine_reflect, Measure.restrict_map hm (measurableSet_ball _ _), hpre,
    Measure.map_smul _ hm.aemeasurable, Measure.map_map hz hm, Measure.map_map hm hz]
  congr 2
  ext v; simp only [Function.comp_apply]; ring

namespace Twisted

variable {K : ℕ} {p r t : Fin K → ℝ} {σ : Fin K → Fin K} {D δ : ℝ} (H : Twisted p r t σ D δ)

include H in
/-- Every ball around the coded point has positive mass. -/
lemma fibre_ball_ne_zero (z : Code K) (u : ℝ) : fibre r t σ z (ball (pt r t z) u) ≠ 0 := by
  obtain ⟨c, hc0, hc1, hc⟩ := Contracting.bound (r := r) H.ratio_lt
  have key : ∀ n : ℕ, ∀ (z : Code K) (ρ : ℝ), c ^ n * (2 * D) ≤ ρ →
      fibre r t σ z (Icc (pt r t z - ρ) (pt r t z + ρ)) ≠ 0 := by
    intro n
    induction n with
    | zero =>
      intro z ρ hρ
      have h1 : fibre r t σ z (Icc (pt r t z - ρ) (pt r t z + ρ)) = 1 := by
        refine (prob_compl_eq_zero_iff measurableSet_Icc).1 ?_
        change ∀ᵐ v ∂(fibre r t σ z), v ∈ Icc (pt r t z - ρ) (pt r t z + ρ)
        filter_upwards [H.fibre_ae z] with v hv
        have h2 := abs_le.1 (H.pt_le z)
        have h3 := abs_le.1 hv
        rw [pow_zero, one_mul] at hρ
        constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
      rw [h1]; exact one_ne_zero
    | succ n ih =>
      intro z ρ hρ h0
      have hr := abs_pos.2 (H.ratio_ne (z 0))
      rw [H.fibre_apply z measurableSet_Icc] at h0
      have h1 := (mul_eq_zero.1 (add_eq_zero.1 h0).1).resolve_left (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
      refine ih (shift 1 z) (ρ / |r (z 0)|) ?_ (measure_mono_null (fun v hv => ?_) h1)
      · rw [le_div_iff₀ hr]
        have h2 : 0 ≤ c ^ n * (2 * D) := by have := H.nonneg; positivity
        have h3 := mul_le_mul_of_nonneg_left (hc (z 0)) h2
        rw [pow_succ] at hρ
        nlinarith
      · have h2 : |v - pt r t (shift 1 z)| ≤ ρ / |r (z 0)| := abs_le.2 (by constructor <;> linarith [hv.1, hv.2])
        rw [le_div_iff₀ hr, ← abs_mul] at h2
        have h3 := abs_le.1 h2
        rw [pt_step H.ratio_lt z]
        change r (z 0) * v + t (z 0) ∈ Icc _ _
        constructor <;> nlinarith [h3.1, h3.2]
  have hlim : Tendsto (fun n => c ^ n * (2 * D)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1).mul_const (2 * D)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (exp_pos (-u)))).exists
  exact key n z _ hn.le

/-- The roof, the logarithm of the inverse of the ratio of the first letter. -/
noncomputable def roof (r : Fin K → ℝ) (j : Fin K) : ℝ := -log |r j|

include H in
lemma roof_pos (j : Fin K) : 0 < roof r j :=
  neg_pos.2 (log_neg (abs_pos.2 (H.ratio_ne j)) (H.ratio_lt j))

include H in
lemma exp_roof (j : Fin K) (u : ℝ) : exp u * r j = sgn (isNeg r j) * exp (u - roof r j) := by
  have h1 : exp (u - roof r j) = exp u * |r j| := by
    rw [roof, sub_neg_eq_add, exp_add, exp_log (abs_pos.2 (H.ratio_ne j))]
  rw [h1, sgn, isNeg]
  by_cases h : r j < 0
  · simp only [h, decide_true, ite_true, abs_of_neg h]; ring
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, abs_of_nonneg (not_lt.1 h)]; ring

include H in
/-- **The scenery at a small scale is a scenery of the shifted code.** -/
theorem scene_fibre (z : Code K) {u : ℝ} (hu : exp (-u) < δ) :
    scene (fibre r t σ z) (pt r t z) u
      = reflect (isNeg r (z 0)) (scene (fibre r t σ (shift 1 z)) (pt r t (shift 1 z)) (u - roof r (z 0))) := by
  set f : ℝ → ℝ := fun v => r (z 0) * v + t (z 0) with hf
  have hfm : Measurable f := by fun_prop
  set ρ := fibre r t σ z with hρ
  set ρ' := fibre r t σ (shift 1 z) with hρ'
  set x := pt r t z with hx
  set x' := pt r t (shift 1 z) with hx'
  have hxx : x = f x' := pt_step H.ratio_lt z
  have hB := measurableSet_ball x u
  have hkey : ∀ v, exp u * (f v - x) = sgn (isNeg r (z 0)) * (exp (u - roof r (z 0)) * (v - x')) := fun v => by
    rw [hxx, ← mul_assoc, ← H.exp_roof]; simp only [hf]; ring
  have hpre : f ⁻¹' ball x u = ball x' (u - roof r (z 0)) := by
    ext v
    rw [mem_preimage, mem_ball, mem_ball, hkey, abs_mul, abs_sgn, one_mul]
  -- the restriction to the ball
  have hrest : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ρ.restrict (ball x u) = c • (ρ'.map f).restrict (ball x u) := by
    by_cases hσ : σ (z 0) = z 0
    · refine ⟨1, one_ne_zero, ENNReal.one_ne_top, ?_⟩
      rw [one_smul]
      congr 1
      refine Measure.ext fun A hA => ?_
      rw [hρ, H.fibre_apply z hA, hσ, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul, Measure.map_apply hfm hA]
      rfl
    · refine ⟨2⁻¹, ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top, ENNReal.inv_ne_top.2 two_ne_zero, ?_⟩
      refine Measure.ext fun A hA => ?_
      rw [Measure.restrict_apply hA, Measure.smul_apply, Measure.restrict_apply hA, hρ,
        H.fibre_apply z (hA.inter hB), Measure.map_apply hfm (hA.inter hB), smul_eq_mul]
      have h0 : fibre r t σ (shift 1 z) {v | r (σ (z 0)) * v + t (σ (z 0)) ∈ A ∩ ball x u} = 0 := by
        refine measure_eq_zero_iff_ae_notMem.2 ?_
        filter_upwards [H.fibre_ae (shift 1 z)] with v hv hvA
        have h1 := H.sep (z 0) hσ x' v (H.pt_le _) hv
        have h2 : |f x' - (r (σ (z 0)) * v + t (σ (z 0)))| ≤ exp (-u) := by
          have h3 := hvA.2
          rw [hxx] at h3
          exact abs_le.2 (by constructor <;> linarith [h3.1, h3.2])
        linarith [h1.trans h2]
      rw [h0, mul_zero, add_zero]
      rfl
  obtain ⟨c, hc0, hct, hc⟩ := hrest
  have hmass : ρ (ball x u) = c * ρ' (ball x' (u - roof r (z 0))) := by
    have h1 := congrArg (fun m : Measure ℝ => m univ) hc
    simp only [Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul] at h1
    rw [h1, Measure.map_apply hfm hB, hpre]
  refine onLine_injective ?_
  have hm1 : Measurable fun v : ℝ => exp u * (v - x) := by fun_prop
  have hm2 : Measurable fun v : ℝ => exp (u - roof r (z 0)) * (v - x') := by fun_prop
  have hm3 : Measurable fun v : ℝ => sgn (isNeg r (z 0)) * v := by fun_prop
  rw [onLine_scene (H.fibre_ball_ne_zero z u) (measure_ne_top _ _), onLine_reflect,
    onLine_scene (H.fibre_ball_ne_zero _ _) (measure_ne_top _ _), hc, hmass, Measure.restrict_map hfm hB, hpre,
    Measure.map_smul _ hm1.aemeasurable, Measure.map_map hm1 hfm, Measure.map_smul _ hm3.aemeasurable,
    Measure.map_map hm3 hm2, smul_smul]
  have e : (fun v : ℝ => exp u * (v - x)) ∘ f
      = (fun v : ℝ => sgn (isNeg r (z 0)) * v) ∘ fun v => exp (u - roof r (z 0)) * (v - x') := by
    ext v; exact hkey v
  rw [e, ENNReal.mul_inv (Or.inl hc0) (Or.inl hct), mul_right_comm, ENNReal.inv_mul_cancel hc0 hct, one_mul]

/-- The factor by which the letter reduces the largest atom. -/
noncomputable def drop (σ : Fin K → Fin K) (j : Fin K) : ℝ≥0∞ := if σ j = j then 1 else 2⁻¹

include H in
/-- The mass of a point. -/
lemma fibre_singleton_le (n : ℕ) (z : Code K) (x : ℝ) :
    fibre r t σ z {x} ≤ ∏ i ∈ Finset.range n, drop σ (z i) := by
  induction n generalizing z x with
  | zero => simpa using prob_le_one
  | succ n ih =>
    have hinv : ∀ j, {v : ℝ | r j * v + t j ∈ ({x} : Set ℝ)} = {(x - t j) / r j} := fun j => by
      have := H.ratio_ne j
      ext v; simp only [mem_ofPred_eq, mem_singleton_iff]
      rw [eq_div_iff this]; constructor <;> intro h <;> linarith
    have hprod : ∏ i ∈ Finset.range (n + 1), drop σ (z i)
        = drop σ (z 0) * ∏ i ∈ Finset.range n, drop σ (shift 1 z i) := by
      rw [Finset.prod_range_succ', mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by rw [shift, add_comm]
    rw [H.fibre_apply z (measurableSet_singleton x), hinv, hinv, hprod]
    by_cases hσ : σ (z 0) = z 0
    · rw [hσ, ← add_mul, ENNReal.inv_two_add_inv_two, drop, ite_eq_left hσ]
      exact mul_le_mul_right (ih _ _) 1
    · rw [drop, ite_eq_right hσ, ← mul_add]
      refine mul_le_mul_right ?_ _
      -- one of the two points is outside the invariant interval
      have h0 : ∀ y : ℝ, ¬ |y| ≤ D → fibre r t σ (shift 1 z) {y} = 0 := fun y hy =>
        measure_eq_zero_iff_ae_notMem.2 (by
          filter_upwards [H.fibre_ae (shift 1 z)] with v hv hvy
          exact hy (hvy ▸ hv))
      by_cases h1 : |(x - t (z 0)) / r (z 0)| ≤ D
      · by_cases h2 : |(x - t (σ (z 0))) / r (σ (z 0))| ≤ D
        · have h3 := H.sep (z 0) hσ _ _ h1 h2
          rw [mul_div_cancel₀ _ (H.ratio_ne _), mul_div_cancel₀ _ (H.ratio_ne _)] at h3
          simp only [sub_add_cancel, sub_self, abs_zero] at h3
          exact absurd h3 (not_le.2 H.pos)
        · rw [h0 _ h2, add_zero]; exact ih _ _
      · rw [h0 _ h1, zero_add]; exact ih _ _

end Twisted

end NormalityBeyondPisot
