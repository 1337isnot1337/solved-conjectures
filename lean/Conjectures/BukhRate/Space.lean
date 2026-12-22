import Conjectures.BukhRate.Project

/-!
# From finite configurations to a continuous stationary field

Let `D` be a set of positive distances. We choose a countable plane field that contains a dense
part of `D`. The points of `ℝᵈ` with coordinates in its real part form a countable group. Starting
with a stationary law without occupied pairs at distance in `D`, we average and project in the
coordinate planes `(0,1), (1,2), …` in turn. The result extends to a continuous field on `ℝᵈ`.
-/

noncomputable section

open Filter Topology MeasureTheory
open scoped InnerProductSpace
open OAI.PlaneFiveColor.Spectral

namespace BukhRate

/-- Euclidean space. -/
abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)

namespace PlaneField

/-- The complex numbers fixed by conjugation. -/
def realField : IntermediateField ℚ ℂ := (Complex.ofRealAm.restrictScalars ℚ).fieldRange

/-- A countable set of real numbers lies in a plane field. -/
theorem exists_containing (D : Set ℝ) (hD : D.Countable) :
    ∃ P : PlaneField, ∀ x ∈ D, (x : ℂ) ∈ P.E := by
  let k := IntermediateField.adjoin ℚ ((fun x : ℝ => (x : ℂ)) '' D)
  let E : IntermediateField ℚ ℂ := (algebraicClosure k ℂ).restrictScalars ℚ
  have hmem (z : ℂ) : z ∈ E ↔ IsAlgebraic k z := by
    simp only [E, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
  have hk (z : ℂ) (hz : z ∈ k) : z ∈ E := (hmem z).mpr (isAlgebraic_algebraMap (⟨z, hz⟩ : k))
  have hreal (z : ℂ) (hz : z ∈ k) : (starRingEnd ℂ) z = z := by
    have h1 : k ≤ realField := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
    obtain ⟨x, hx⟩ := h1 hz
    rw [← hx]
    exact Complex.conj_ofReal x
  have hconj (z : ℂ) (hz : z ∈ E) : (starRingEnd ℂ) z ∈ E := by
    let c : ℂ →ₐ[k] ℂ :=
      { (Complex.conjAe : ℂ →ₐ[ℝ] ℂ).toRingHom with commutes' := fun a => hreal a a.2 }
    exact (hmem _).mpr (((hmem z).mp hz).algHom c)
  have hI : Complex.I ∈ E := (hmem _).mpr
    ((isAlgebraic_iff_isIntegral.mpr (Complex.isIntegral_I ℚ)).extendScalars
      (algebraMap ℚ k).injective)
  have hclosed (A : IntermediateField ℚ ℂ) (hA : A ≤ E) (z : ℂ) (hz : IsAlgebraic A z) : z ∈ E := by
    have h1 : IsAlgebraic (algebraicClosure k ℂ) z := by
      obtain ⟨p, hp, hpz⟩ := hz
      let i : A →+* algebraicClosure k ℂ := (IntermediateField.inclusion hA : A →ₐ[ℚ] E).toRingHom
      refine ⟨p.map i, (Polynomial.map_ne_zero_iff i.injective).mpr hp, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hpz
    exact (hmem z).mpr (h1.restrictScalars k)
  refine ⟨⟨E, ?_, fun z => ⟨fun hz => ⟨?_, ?_⟩, fun h => ?_⟩, fun x hx => ?_⟩, fun x hx =>
    hk _ (IntermediateField.subset_adjoin ℚ _ ⟨x, hx, rfl⟩)⟩
  · have hc : Countable k := by
      rw [← Cardinal.mk_le_aleph0_iff]
      refine (IntermediateField.cardinalMk_adjoin_le ℚ _).trans ?_
      have h1 : Countable ((fun x : ℝ => (x : ℂ)) '' D) := (hD.image _).to_subtype
      simp
    apply Set.Countable.to_subtype
    have heq : (E : Set ℂ) = {z | IsAlgebraic k z} := Set.ext hmem
    rw [heq]
    exact Algebraic.countable k ℂ
  · rw [Complex.re_eq_add_conj]
    exact div_mem (add_mem hz (hconj z hz)) (by simp)
  · rw [Complex.im_eq_sub_conj]
    exact div_mem (sub_mem hz (hconj z hz)) (mul_mem (by simp) hI)
  · rw [← Complex.re_add_im z]
    exact add_mem h.1 (mul_mem h.2 hI)
  · intro z hz
    by_cases h : IsAlgebraic ℚ x
    · rw [carrier_of_algebraic h] at hz
      exact (hmem z).mpr ((mem_algebraicClosure_iff.mp hz).extendScalars (algebraMap ℚ k).injective)
    · rw [carrier_of_transcendental h] at hz
      change z ∈ fieldOf x at hz
      simp only [fieldOf, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at hz
      exact hclosed _ (IntermediateField.adjoin_simple_le_iff.mpr hx) z hz

variable (P : PlaneField)

/-- The real elements of a plane field. -/
def F : Subfield ℝ := P.E.toSubfield.comap Complex.ofRealHom

theorem mem_F (x : ℝ) : x ∈ P.F ↔ (x : ℂ) ∈ P.E := Iff.rfl

instance : Countable P.F := by
  have := P.countable
  refine Function.Injective.countable (f := fun x : P.F => (⟨((x : ℝ) : ℂ), x.2⟩ : P.E)) ?_
  intro x y h
  exact Subtype.ext (Complex.ofReal_injective (congrArg (fun z : P.E => (z : ℂ)) h))

theorem sqrt_mem_F {t : ℝ} (ht : t ∈ P.F) : Real.sqrt t ∈ P.F :=
  P.closed t ht (sqrt_mem_carrier t)

/-- The points with coordinates in the field. -/
abbrev Pts (d : ℕ) := Fin d → P.F

variable {P} {d : ℕ}

/-- The corresponding point of Euclidean space. -/
def pt (v : P.Pts d) : Eu d := WithLp.toLp 2 fun i => (v i : ℝ)

@[simp] theorem pt_apply (v : P.Pts d) (i : Fin d) : pt v i = v i := rfl

theorem pt_add (v w : P.Pts d) : pt (v + w) = pt v + pt w := by
  ext i; simp

@[simp] theorem pt_zero : pt (0 : P.Pts d) = 0 := by
  ext i; simp

theorem pt_neg (v : P.Pts d) : pt (-v) = -pt v := by
  ext i; simp

theorem pt_sub (v w : P.Pts d) : pt (v - w) = pt v - pt w := by
  ext i; simp

theorem pt_injective : Function.Injective (pt (P := P) (d := d)) := by
  intro v w h
  funext i
  exact Subtype.ext (congrArg (fun x : Eu d => x i) h)

/-- The real part, in the field. -/
def reF (z : P.E) : P.F := ⟨(z : ℂ).re, (P.mem_F _).mpr ((P.mem_iff z).mp z.2).1⟩

/-- The imaginary part, in the field. -/
def imF (z : P.E) : P.F := ⟨(z : ℂ).im, (P.mem_F _).mpr ((P.mem_iff z).mp z.2).2⟩

theorem coe_reF (z : P.E) : ((reF z : P.F) : ℝ) = (z : ℂ).re := rfl

theorem coe_imF (z : P.E) : ((imF z : P.F) : ℝ) = (z : ℂ).im := rfl

theorem reF_zero : reF (0 : P.E) = 0 := Subtype.ext (by simp [coe_reF])

theorem imF_zero : imF (0 : P.E) = 0 := Subtype.ext (by simp [coe_imF])

theorem reF_add (z w : P.E) : reF (z + w) = reF z + reF w := Subtype.ext (by simp [coe_reF])

theorem imF_add (z w : P.E) : imF (z + w) = imF z + imF w := Subtype.ext (by simp [coe_imF])

/-- The coordinate plane of two axes. -/
def axes (p q : Fin d) (hpq : p ≠ q) : Plane P (P.Pts d) where
  inc :=
    { toFun := fun z i => if i = p then reF z else if i = q then imF z else 0
      map_zero' := by
        funext i
        simp [reF_zero, imF_zero]
      map_add' := fun z w => by
        funext i
        simp only [Pi.add_apply, reF_add, imF_add]
        split_ifs <;> simp }
  pr :=
    { toFun := fun v => ⟨((v p : ℝ) : ℂ) + ((v q : ℝ) : ℂ) * Complex.I,
        P.E.add_mem (v p).2 (P.E.mul_mem (v q).2 P.I_mem)⟩
      map_zero' := by
        apply Subtype.ext
        simp
      map_add' := fun v w => by
        apply Subtype.ext
        simp only [Pi.add_apply, Subfield.coe_add, Complex.ofReal_add, IntermediateField.coe_add]
        ring }
  pr_inc z := by
    apply Subtype.ext
    apply Complex.ext <;> simp [hpq.symm, coe_reF, coe_imF]

theorem axes_pr (p q : Fin d) (hpq : p ≠ q) (v : P.Pts d) :
    (((axes p q hpq).pr v : P.E) : ℂ) = ((v p : ℝ) : ℂ) + ((v q : ℝ) : ℂ) * Complex.I := rfl

theorem axes_pr_eq_zero (p q : Fin d) (hpq : p ≠ q) (v : P.Pts d) :
    (axes p q hpq).pr v = 0 ↔ v p = 0 ∧ v q = 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun z : P.E => (z : ℂ)) h
    simp only [axes_pr] at h1
    have h2 := congrArg Complex.re h1
    have h3 := congrArg Complex.im h1
    simp at h2 h3
    exact ⟨h2, h3⟩
  · intro h
    apply Subtype.ext
    rw [axes_pr, h.1, h.2]
    simp

theorem axes_inc_apply (p q : Fin d) (hpq : p ≠ q) (z : P.E) (i : Fin d) :
    (((axes p q hpq).inc z i : P.F) : ℝ) =
      if i = p then (z : ℂ).re else if i = q then (z : ℂ).im else 0 := by
  change (((if i = p then reF z else if i = q then imF z else 0 : P.F)) : ℝ) = _
  split_ifs <;> rfl

/-- Coordinates after a rotation. -/
theorem turn_apply (p q : Fin d) (hpq : p ≠ q) (k : P.Unit) (v : P.Pts d) (i : Fin d) :
    (((axes p q hpq).turn k v i : P.F) : ℝ) =
      if i = p then ((k.1 : ℂ) * ((axes p q hpq).pr v : P.E)).re
      else if i = q then ((k.1 : ℂ) * ((axes p q hpq).pr v : P.E)).im else v i := by
  rw [Plane.turn, Pi.add_apply, Subfield.coe_add, axes_inc_apply]
  have h : (((coeff k - 1) * (axes p q hpq).pr v : P.E) : ℂ) =
      (k.1 : ℂ) * ((axes p q hpq).pr v : P.E) - ((axes p q hpq).pr v : P.E) := by
    change ((k.1 : ℂ) - 1) * ((axes p q hpq).pr v : P.E) = _
    ring
  rw [h, Complex.sub_re, Complex.sub_im, axes_pr]
  by_cases h1 : i = p
  · subst h1
    simp
  · by_cases h2 : i = q
    · subst h2
      simp [h1]
    · simp [h1, h2]

/-- Rotations preserve the Euclidean norm. -/
theorem norm_turn (p q : Fin d) (hpq : p ≠ q) (k : P.Unit) (v : P.Pts d) :
    ‖pt ((axes p q hpq).turn k v)‖ = ‖pt v‖ := by
  have key (w : P.Pts d) : ‖pt w‖ ^ 2 = Complex.normSq ((axes p q hpq).pr w : P.E) +
      ∑ i ∈ (Finset.univ.erase p).erase q, (w i : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩), axes_pr,
      Complex.normSq_apply]
    simp only [pt_apply, Real.norm_eq_abs, sq_abs]
    simp
    ring
  have h : ‖pt ((axes p q hpq).turn k v)‖ ^ 2 = ‖pt v‖ ^ 2 := by
    rw [key, key, Plane.pr_turn]
    congr 1
    · simp only [IntermediateField.coe_mul, map_mul, coeff, Circle.normSq_coe, one_mul]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have h2 := (Finset.mem_erase.mp hi).1
      have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [turn_apply]
      simp [h1, h2]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end PlaneField

end BukhRate
