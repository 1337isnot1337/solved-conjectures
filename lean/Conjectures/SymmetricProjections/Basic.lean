import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Orthogonal maps, projections to hyperplanes and moments of the unit ball

`Q E` is the orthogonal group of a finite-dimensional real inner product space `E`, as a compact
topological group. `P u` is the orthogonal projection to `u^⊥` for a unit vector `u`. The measure
`bm E` is the volume of `E` restricted to the closed unit ball. Integrals over the equators of the
unit sphere are replaced by integrals of functions `f ∘ P u` with respect to `bm E`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace SymmetricProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The orthogonal group of `E`, as a subset of the continuous linear maps. -/
abbrev Q (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Type _ := unitary (E →L[ℝ] E)

instance instCoeFunQ : CoeFun (Q E) fun _ => E → E := ⟨fun φ => ⇑(φ : E →L[ℝ] E)⟩

lemma Q_norm (φ : Q E) (x : E) : ‖φ x‖ = ‖x‖ := Unitary.norm_map φ x

lemma Q_inner (φ : Q E) (x y : E) : ⟪φ x, φ y⟫ = ⟪x, y⟫ := Unitary.inner_map_map φ x y

@[simp] lemma Q_mul (φ ψ : Q E) (x : E) : (φ * ψ) x = φ (ψ x) := rfl

@[simp] lemma Q_one (x : E) : (1 : Q E) x = x := rfl

@[simp] lemma Q_inv_apply (φ : Q E) (x : E) : φ⁻¹ (φ x) = x := by
  rw [← Q_mul, inv_mul_cancel, Q_one]

@[simp] lemma Q_apply_inv (φ : Q E) (x : E) : φ (φ⁻¹ x) = x := by
  rw [← Q_mul, mul_inv_cancel, Q_one]

lemma Q_inner_left (φ : Q E) (x y : E) : ⟪φ x, y⟫ = ⟪x, φ⁻¹ y⟫ := by
  rw [← Q_inner φ x, Q_apply_inv]

/-- A linear isometry as an element of `Q E`. -/
noncomputable def ofIso (e : E ≃ₗᵢ[ℝ] E) : Q E := Unitary.linearIsometryEquiv.symm e

@[simp] lemma ofIso_apply (e : E ≃ₗᵢ[ℝ] E) (x : E) : ofIso e x = e x := rfl

/-- The linear isometry that belongs to an element of `Q E`. -/
noncomputable def toIso (φ : Q E) : E ≃ₗᵢ[ℝ] E := Unitary.linearIsometryEquiv φ

omit [FiniteDimensional ℝ E] in
lemma norm_normalize {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm hx

/-- A reflection carries a vector to a vector of the same norm, and it fixes the vectors that are
orthogonal to the difference. -/
lemma exists_Q_map {a b : E} (h : ‖a‖ = ‖b‖) :
    ∃ φ : Q E, φ a = b ∧ ∀ x, ⟪a - b, x⟫ = 0 → φ x = x := by
  refine ⟨ofIso (ℝ ∙ (a - b))ᗮ.reflection, by simpa using Submodule.reflection_sub h, ?_⟩
  intro x hx
  rw [ofIso_apply]
  exact Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hx)

/-- The orthogonal group is transitive on orthonormal pairs. -/
lemma exists_Q_map₂ {a b a' b' : E} (ha : ‖a‖ = ‖a'‖) (hb : ‖b‖ = ‖b'‖) (h : ⟪a, b⟫ = 0)
    (h' : ⟪a', b'⟫ = 0) : ∃ φ : Q E, φ a = a' ∧ φ b = b' := by
  obtain ⟨φ, h1, -⟩ := exists_Q_map ha
  obtain ⟨ψ, h2, h3⟩ := exists_Q_map (a := φ b) (b := b') (by rw [Q_norm, hb])
  refine ⟨ψ * φ, ?_, by simp [h2]⟩
  rw [Q_mul, h1, h3]
  rw [inner_sub_left, ← h1, Q_inner, real_inner_comm, h, h1, real_inner_comm, h', sub_zero]

/-- A nonzero space has a unit vector orthogonal to two given vectors if its dimension is at
least 3. -/
lemma exists_unit_orth (hE : 3 ≤ Module.finrank ℝ E) (a b : E) :
    ∃ u : E, ‖u‖ = 1 ∧ ⟪a, u⟫ = 0 ∧ ⟪b, u⟫ = 0 := by
  classical
  set W : Submodule ℝ E := Submodule.span ℝ ({a, b} : Set E)
  have h1 : Module.finrank ℝ W ≤ 2 := by
    have := finrank_span_finset_le_card (R := ℝ) ({a, b} : Finset E)
    have h2 := Finset.card_le_two (a := a) (b := b)
    simp only [Finset.coe_insert, Finset.coe_singleton] at this
    exact this.trans h2
  have h2 := W.finrank_add_finrank_orthogonal
  have h3 : Wᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h2
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  have hw' := (Submodule.mem_orthogonal _ _).1 hw
  refine ⟨‖w‖⁻¹ • w, norm_normalize hw0, ?_, ?_⟩
  · rw [inner_smul_right, hw' a (Submodule.subset_span (by simp)), mul_zero]
  · rw [inner_smul_right, hw' b (Submodule.subset_span (by simp)), mul_zero]

/-- A space of dimension at least 2 has an orthonormal pair. -/
lemma exists_pair (hE : 2 ≤ Module.finrank ℝ E) :
    ∃ a b : E, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a, b⟫ = 0 := by
  have o := (stdOrthonormalBasis ℝ E).orthonormal
  refine ⟨_, _, o.1 ⟨0, by omega⟩, o.1 ⟨1, by omega⟩, o.2 (by simp)⟩

/-! ### Projections to hyperplanes -/

/-- For a unit vector `u` this is the orthogonal projection to `u^⊥`. -/
noncomputable def P (u x : E) : E := x - ⟪u, x⟫ • u

lemma P_add (u x y : E) : P u (x + y) = P u x + P u y := by
  simp only [P, inner_add_right, add_smul]; abel

lemma P_smul (u : E) (t : ℝ) (x : E) : P u (t • x) = t • P u x := by
  simp only [P, inner_smul_right, smul_sub, mul_smul]

lemma P_of_orth {u x : E} (h : ⟪u, x⟫ = 0) : P u x = x := by simp [P, h]

lemma inner_P {u : E} (hu : ‖u‖ = 1) (x : E) : ⟪u, P u x⟫ = 0 := by
  simp [P, inner_sub_right, inner_smul_right, hu]

lemma inner_P_left (u x y : E) : ⟪P u x, y⟫ = ⟪x, y⟫ - ⟪u, x⟫ * ⟪u, y⟫ := by
  simp [P, inner_sub_left, inner_smul_left]

lemma inner_P_comm (u x y : E) : ⟪P u x, y⟫ = ⟪x, P u y⟫ := by
  rw [inner_P_left, real_inner_comm (P u y), inner_P_left, real_inner_comm x y]; ring

lemma inner_P_of_orth {u y : E} (x : E) (h : ⟪u, y⟫ = 0) : ⟪P u x, y⟫ = ⟪x, y⟫ := by
  rw [inner_P_left, h, mul_zero, sub_zero]

lemma P_norm_sq {u : E} (hu : ‖u‖ = 1) (x : E) : ‖P u x‖ ^ 2 = ‖x‖ ^ 2 - ⟪u, x⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_P_comm, P_of_orth (inner_P hu x), real_inner_comm,
    inner_P_left, real_inner_self_eq_norm_sq, sq ⟪u, x⟫]

lemma P_norm_le {u : E} (hu : ‖u‖ = 1) (x : E) : ‖P u x‖ ≤ ‖x‖ := by
  have := P_norm_sq hu x
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ⟪u, x⟫]) (norm_nonneg _)

lemma P_map (φ : Q E) (u x : E) : P (φ u) (φ x) = φ (P u x) := by
  simp [P, Q_inner]

lemma P_map' {φ : Q E} {u : E} (h : φ u = u) (x : E) : P u (φ x) = φ (P u x) := by
  conv_lhs => rw [← h]
  exact P_map φ u x

lemma continuous_P (u : E) : Continuous (P u) := by unfold P; fun_prop

lemma continuous_P₂ : Continuous fun p : E × E => P p.1 p.2 := by unfold P; fun_prop

lemma inner_inv_fix {φ : Q E} {u : E} (h : φ u = u) (x : E) : ⟪u, φ x⟫ = ⟪u, x⟫ := by
  conv_lhs => rw [← h]
  exact Q_inner φ u x

lemma inv_fix {φ : Q E} {u : E} (h : φ u = u) : φ⁻¹ u = u := by
  conv_lhs => rw [← h]
  simp

/-! ### Integrals over the unit ball -/

variable [MeasurableSpace E] [BorelSpace E]

/-- The volume restricted to the closed unit ball. -/
noncomputable def bm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure E :=
  volume.restrict (Metric.closedBall 0 1)

instance : IsFiniteMeasure (bm E) :=
  ⟨by rw [bm, Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩

lemma bm_ae : ∀ᵐ x ∂bm E, ‖x‖ ≤ 1 := by
  rw [bm]
  filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with x hx
  simpa using hx

lemma bm_integrable {F : Type*} [NormedAddCommGroup F] {f : E → F} (hf : Continuous f) :
    Integrable f (bm E) :=
  hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

lemma bm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : Q E) (f : E → F) :
    ∫ x, f (φ x) ∂bm E = ∫ x, f x ∂bm E := by
  have h := (toIso φ).measurePreserving.setIntegral_preimage_emb
    (toIso φ).toHomeomorph.measurableEmbedding f (Metric.closedBall 0 1)
  have h2 : (toIso φ) ⁻¹' Metric.closedBall (0 : E) 1 = Metric.closedBall 0 1 := by
    ext x; simp
  rw [h2] at h
  exact h

lemma bm_pos {f : E → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) {a : E} (ha : ‖a‖ < 1)
    (hfa : 0 < f a) : 0 < ∫ x, f x ∂bm E := by
  rw [integral_pos_iff_support_of_nonneg h0 (bm_integrable hf)]
  have ho : IsOpen (Function.support f ∩ Metric.ball 0 1) :=
    (isOpen_ne.preimage hf).inter Metric.isOpen_ball
  have h1 : 0 < volume (Function.support f ∩ Metric.ball (0 : E) 1) :=
    ho.measure_pos _ ⟨a, hfa.ne', by simpa using ha⟩
  have hm : MeasurableSet (Function.support f) := (isOpen_ne.preimage hf).measurableSet
  rw [bm, Measure.restrict_apply hm]
  exact h1.trans_le (measure_mono (inter_subset_inter_right _ Metric.ball_subset_closedBall))

/-- The even moments of the unit ball. -/
lemma moment (k : ℕ) (hE : 0 < Module.finrank ℝ E) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : E, ∫ y, ⟪y, p⟫ ^ (2 * k) ∂bm E = c * (‖p‖ ^ 2) ^ k := by
  have : Nontrivial E := Module.finrank_pos_iff.1 hE
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  refine ⟨∫ y, ⟪y, e⟫ ^ (2 * k) ∂bm E, ?_, fun p => ?_⟩
  · refine bm_pos (a := (1 / 2 : ℝ) • e) (by fun_prop) (fun x => ?_) ?_ ?_
    · rw [pow_mul]; positivity
    · rw [norm_smul, he]; norm_num
    · rw [inner_smul_left, real_inner_self_eq_norm_sq, he]; norm_num
  · obtain ⟨φ, h, -⟩ := exists_Q_map (a := ‖p‖ • e) (b := p) (by simp [norm_smul, he])
    rw [← bm_comp φ fun y => ⟪y, p⟫ ^ (2 * k), ← h]
    simp_rw [Q_inner, inner_smul_right, mul_pow]
    rw [integral_const_mul, Q_norm, norm_smul, norm_norm, he, mul_one, pow_mul]
    ring

/-- Second moments of the unit ball. -/
lemma second_moment (hE : 0 < Module.finrank ℝ E) :
    ∃ c : ℝ, 0 < c ∧ ∀ a b : E, ∫ y, ⟪y, a⟫ * ⟪y, b⟫ ∂bm E = c * ⟪a, b⟫ := by
  obtain ⟨c, hc, h⟩ := moment (E := E) 1 hE
  refine ⟨c, hc, fun a b => ?_⟩
  have h1 := h (a + b)
  have ha := h a
  have hb := h b
  simp only [mul_one, pow_one, inner_add_right, ← real_inner_self_eq_norm_sq,
    inner_add_left] at h1 ha hb
  have e : ∀ y : E, (⟪y, a⟫ + ⟪y, b⟫) ^ 2 = (⟪y, a⟫ ^ 2 + ⟪y, b⟫ ^ 2) + 2 * (⟪y, a⟫ * ⟪y, b⟫) :=
    fun y => by ring
  simp_rw [e] at h1
  rw [integral_add (bm_integrable (by fun_prop)) (bm_integrable (by fun_prop)),
    integral_add (bm_integrable (by fun_prop)) (bm_integrable (by fun_prop)),
    integral_const_mul, ha, hb, real_inner_comm a b] at h1
  linarith

/-! ### The orthogonal group as a compact group -/

omit [MeasurableSpace E] [BorelSpace E] in
instance instCompactQ : CompactSpace (Q E) := by
  have key : IsCompact {φ : E →L[ℝ] E | φ ∈ unitary (E →L[ℝ] E)} := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have : {φ : E →L[ℝ] E | φ ∈ unitary (E →L[ℝ] E)} =
          {φ | star φ * φ = 1} ∩ {φ | φ * star φ = 1} := by
        ext φ; exact Unitary.mem_iff
      rw [this]
      exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
        (isClosed_eq (by fun_prop) (by fun_prop))
    · refine (Metric.isBounded_closedBall (x := (0 : E →L[ℝ] E)) (r := 1)).subset fun φ hφ => ?_
      rw [mem_closedBall_zero_iff]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      rw [one_mul]
      exact (Q_norm (⟨φ, hφ⟩ : Q E) x).le
  exact isCompact_iff_compactSpace.1 key

omit [MeasurableSpace E] [BorelSpace E] in
instance instTopologicalGroupQ : IsTopologicalGroup (Q E) where
  continuous_mul := continuous_mul
  continuous_inv := by
    have : (fun φ : Q E => φ⁻¹) = star := by ext φ; rw [Unitary.star_eq_inv]
    rw [this]
    exact (continuous_star.comp continuous_subtype_val).subtype_mk _

omit [MeasurableSpace E] [BorelSpace E] in
lemma continuous_Q_apply : Continuous fun p : Q E × E => p.1 p.2 := by
  exact (continuous_subtype_val.comp continuous_fst).clm_apply continuous_snd

end SymmetricProjections
