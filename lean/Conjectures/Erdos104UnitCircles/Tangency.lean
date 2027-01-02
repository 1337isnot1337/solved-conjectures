import Conjectures.Erdos104UnitCircles.SheetPoly
import Mathlib.Tactic.FieldSimp

/-!
# Sites near a tangential center

The center runs through the points at unit normal distance from a generic point `(a, b)` of a
curve. The sites over such a center, other than `(a, b)` and the opposite site, are simple, and
`(a, b)` is at most a double site.
-/

open Polynomial

namespace Erdos104UnitCircles

variable {𝕜 k : Type*} [Field 𝕜] [Field k] [Algebra 𝕜 k]

/-- The vector `(α, β)` is a unit normal at a nonconstant point `(a, b)`, and the center
`(a + α, b + β)` is not constant. -/
structure Tangency (δ : Derivation 𝕜 k k) (a b α β : k) : Prop where
  unit : α * β = 1
  tan : α * δ b + β * δ a = 0
  moving : δ a ≠ 0
  center : δ (a + α) ≠ 0

namespace Tangency

variable {δ : Derivation 𝕜 k k} {a b α β : k}

lemma ne_zero (T : Tangency δ a b α β) : α ≠ 0 := left_ne_zero_of_mul (by rw [T.unit]; exact one_ne_zero)

lemma der_unit (T : Tangency δ a b α β) : α * δ β + β * δ α = 0 := by
  have := congrArg δ T.unit
  rwa [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at this

lemma der_snd (T : Tangency δ a b α β) : δ (b + β) * α ^ 2 = - δ (a + α) := by
  rw [map_add, map_add]
  linear_combination α * T.tan + α * T.der_unit - (δ a + δ α) * T.unit

lemma der_snd_ne (T : Tangency δ a b α β) : δ (b + β) ≠ 0 := by
  intro h
  have := T.der_snd
  rw [h, zero_mul] at this
  exact T.center (neg_eq_zero.mp this.symm)

end Tangency

open PowerSeries in
lemma order_der (δ : Derivation 𝕜 k k) {h : k⟦X⟧} {n : ℕ} (hn : (PowerSeries.X : k⟦X⟧) ^ (n + 1) ∣ h) :
    (PowerSeries.X : k⟦X⟧) ^ n ∣ coefD δ h ∧ (PowerSeries.X : k⟦X⟧) ^ n ∣ derX 𝕜 h := by
  obtain ⟨g, rfl⟩ := hn
  constructor
  · rw [Derivation.leibniz, Derivation.leibniz_pow, coefD_X]
    simp only [smul_eq_mul]
    exact Dvd.intro_left (coefD δ g * PowerSeries.X) (by ring)
  · rw [Derivation.leibniz, Derivation.leibniz_pow, derX_X]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    exact ⟨PowerSeries.X * derX 𝕜 g + g * ((n + 1 : ℕ) : k⟦X⟧), by push_cast; ring⟩

/-- Moving along the curve through a site over a moving center. -/
lemma local_identity (δ : Derivation 𝕜 k k) (f : 𝕜[X][X]) (z w A : k) (i : PowerSeries k)
    (hi : (PowerSeries.C (z - A) - PowerSeries.X) * i = 1) :
    coefD δ (ev (algebraMap 𝕜 (PowerSeries k)) (PowerSeries.C A + PowerSeries.X) (PowerSeries.C w - i) f)
      - PowerSeries.C (δ A) *
        derX 𝕜 (ev (algebraMap 𝕜 (PowerSeries k)) (PowerSeries.C A + PowerSeries.X) (PowerSeries.C w - i) f)
      = ev (algebraMap 𝕜 (PowerSeries k)) (PowerSeries.C A + PowerSeries.X) (PowerSeries.C w - i)
          (derivative f) * (PowerSeries.C (δ w) + i ^ 2 * PowerSeries.C (δ z)) := by
  have h1 : coefD δ ((PowerSeries.C (z - A) - PowerSeries.X) * i) = coefD δ 1 := by rw [hi]
  have h2 : derX 𝕜 ((PowerSeries.C (z - A) - PowerSeries.X) * i) = derX 𝕜 1 := by rw [hi]
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, map_sub (coefD δ), coefD_C, coefD_X,
    map_sub δ] at h1
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, map_sub (derX 𝕜 (k := k)), derX_C, derX_X] at h2
  simp only [smul_eq_mul, map_sub] at h1 h2 hi
  have h3 : coefD δ i = - (i ^ 2 * (PowerSeries.C (δ z) - PowerSeries.C (δ A))) := by
    linear_combination i * h1 - coefD δ i * hi
  have h4 : derX 𝕜 i = i ^ 2 := by
    linear_combination i * h2 - derX 𝕜 i * hi
  rw [der_ev, der_ev]
  simp only [map_add, map_sub, coefD_C, coefD_X, derX_C, derX_X, h3, h4]
  ring

/-- A multiple root of the sheet polynomial makes the curve vanish to the same order. -/
lemma order_of_root (f : 𝕜[X][X]) (z w A : k) (i : PowerSeries k)
    (hi : (PowerSeries.C (z - A) - PowerSeries.X) * i = 1) {r : ℕ}
    (h : (X - C A) ^ r ∣ sheetPoly f z w) :
    (PowerSeries.X : PowerSeries k) ^ r ∣
      ev (algebraMap 𝕜 (PowerSeries k)) (PowerSeries.C A + PowerSeries.X) (PowerSeries.C w - i) f := by
  let g : k →ₐ[𝕜] PowerSeries k := ⟨PowerSeries.C, fun r => (PowerSeries.algebraMap_apply).symm⟩
  have h1 := map_dvd (Polynomial.mapRingHom (g : k →+* PowerSeries k)) h
  rw [coe_mapRingHom, sheetPoly_map] at h1
  have h2 := eval_dvd (x := PowerSeries.C A + PowerSeries.X) h1
  have h3 : (g z - (PowerSeries.C A + PowerSeries.X)) * (g w - (PowerSeries.C w - i)) = 1 := by
    change (PowerSeries.C z - (PowerSeries.C A + PowerSeries.X))
      * (PowerSeries.C w - (PowerSeries.C w - i)) = 1
    rw [← hi, map_sub]; ring
  rw [eval_sheetPoly f h3] at h2
  have hu : IsUnit ((g z - (PowerSeries.C A + PowerSeries.X)) ^ f.natDegree) :=
    (IsUnit.of_mul_eq_one _ h3).pow _
  have h4 := (hu.dvd_mul_left).mp h2
  have h5 : eval (PowerSeries.C A + PowerSeries.X) (Polynomial.map (g : k →+* PowerSeries k) ((X - C A) ^ r))
      = PowerSeries.X ^ r := by
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_pow, eval_sub,
      eval_X, eval_C]
    congr 1
    change PowerSeries.C A + PowerSeries.X - PowerSeries.C A = PowerSeries.X
    ring
  rwa [h5] at h4

lemma exists_local_inv {v : k} (hv : v ≠ 0) :
    ∃ i : PowerSeries k, (PowerSeries.C v - PowerSeries.X) * i = 1 ∧ PowerSeries.constantCoeff i = v⁻¹ := by
  have hu : IsUnit (PowerSeries.C v - PowerSeries.X : PowerSeries k) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simpa using hv
  obtain ⟨i, hi⟩ := hu.exists_right_inv
  refine ⟨i, hi, ?_⟩
  have := congrArg PowerSeries.constantCoeff hi
  simp only [map_mul, map_sub, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, sub_zero,
    map_one] at this
  exact eq_inv_of_mul_eq_one_right this

lemma const_ev (f : 𝕜[X][X]) (A w : k) (i : PowerSeries k) :
    PowerSeries.constantCoeff (ev (algebraMap 𝕜 (PowerSeries k)) (PowerSeries.C A + PowerSeries.X)
      (PowerSeries.C w - i) f) = ev (algebraMap 𝕜 k) A (w - PowerSeries.constantCoeff i) f := by
  have h1 : (PowerSeries.constantCoeff (R := k)).comp (algebraMap 𝕜 (PowerSeries k)) = algebraMap 𝕜 k := by
    ext r
    rw [RingHom.comp_apply, PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C]
  rw [map_ev, h1, map_add, map_sub, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_X, add_zero]

variable [IsAlgClosed 𝕜] [CharZero 𝕜] {δ : Derivation 𝕜 k k} {a b α β : k}

omit [CharZero 𝕜] in
/-- A site over the tangential center is not constant. -/
lemma IsCurve.site_moving {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e)
    (hδ : ∀ x : k, δ x = 0 ↔ x ∈ acl 𝕜 (∅ : Set k)) (T : Tangency δ a b α β) {A B : k}
    (hs : (a + α - A) * (b + β - B) = 1) (h : ev (algebraMap 𝕜 k) A B f = 0)
    (hv : (a + α - A) ^ 2 ≠ α ^ 2) : A ∉ acl 𝕜 (∅ : Set k) := by
  intro hA
  have hB : B ∈ acl 𝕜 (∅ : Set k) := acl_le (Set.singleton_subset_iff.mpr hA) (hf.mem_acl h)
  have h1 := congrArg δ hs
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, map_sub, map_sub, (hδ A).mpr hA,
    (hδ B).mpr hB, sub_zero, sub_zero, smul_eq_mul, smul_eq_mul] at h1
  have h2 : δ (b + β) * ((a + α - A) ^ 2 - α ^ 2) = 0 := by
    linear_combination (a + α - A) * h1 - δ (a + α) * hs - T.der_snd
  exact (mul_ne_zero T.der_snd_ne (sub_ne_zero.mpr hv)) h2

/-- Every root other than the two tangential ones is simple. -/
lemma IsCurve.simple_root {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e)
    (hδ : ∀ x : k, δ x = 0 ↔ x ∈ acl 𝕜 (∅ : Set k)) (T : Tangency δ a b α β) {A : k}
    (h : (sheetPoly f (a + α) (b + β)).eval A = 0) (hv : (a + α - A) ^ 2 ≠ α ^ 2) :
    (derivative (sheetPoly f (a + α) (b + β))).eval A ≠ 0 := by
  intro h'
  have hz : a + α ∉ acl 𝕜 (∅ : Set k) := fun h0 => T.center ((hδ _).mpr h0)
  have hw : b + β ∉ acl 𝕜 (∅ : Set k) := fun h0 => T.der_snd_ne ((hδ _).mpr h0)
  obtain ⟨s1, s2, s3⟩ := hf.site_of_root hz h
  have hA := hf.site_moving hδ T s2 s3 hv
  obtain ⟨i, hi, hic⟩ := exists_local_inv s1
  have hP0 := (hf.sheetPoly_natDegree (z := a + α) hw).2
  have h1 : (X - C A) ^ 2 ∣ sheetPoly f (a + α) (b + β) := by
    rw [← le_rootMultiplicity_iff hP0]
    exact (one_lt_rootMultiplicity_iff_isRoot hP0).mpr ⟨h, h'⟩
  have h2 := order_der δ (order_of_root f _ _ _ i hi h1)
  have h3 := (dvd_sub h2.1 (h2.2.mul_left (PowerSeries.C (δ A))))
  rw [local_identity δ f _ _ A i hi, pow_one, PowerSeries.X_dvd_iff, map_mul, const_ev, hic] at h3
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact hf.smooth hA s3 h4
  · simp only [map_add, map_mul, map_pow, PowerSeries.constantCoeff_C, hic] at h4
    rw [← map_add, ← map_add] at h4
    have h5 : δ (b + β) * ((a + α - A) ^ 2 - α ^ 2) = 0 := by
      have h6 : (a + α - A) ^ 2 * ((a + α - A)⁻¹) ^ 2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ s1, one_pow]
      linear_combination (a + α - A) ^ 2 * h4 - δ (a + α) * h6 - T.der_snd
    exact (mul_ne_zero T.der_snd_ne (sub_ne_zero.mpr hv)) h5

omit [IsAlgClosed 𝕜] in
/-- The point of tangency is at most a double root. -/
lemma IsCurve.tangent_root {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e)
    (hδ : ∀ x : k, δ x = 0 ↔ x ∈ acl 𝕜 (∅ : Set k)) (T : Tangency δ a b α β) :
    (sheetPoly f (a + α) (b + β)).rootMultiplicity a ≤ 2 := by
  by_contra hlt
  push Not at hlt
  have hα := T.ne_zero
  have hz : a + α ∉ acl 𝕜 (∅ : Set k) := fun h0 => T.center ((hδ _).mpr h0)
  have hw : b + β ∉ acl 𝕜 (∅ : Set k) := fun h0 => T.der_snd_ne ((hδ _).mpr h0)
  have hP0 := (hf.sheetPoly_natDegree (z := a + α) hw).2
  have h0 : (sheetPoly f (a + α) (b + β)).eval a = 0 :=
    (rootMultiplicity_pos hP0).mp (by omega)
  obtain ⟨s1, s2, s3⟩ := hf.site_of_root hz h0
  obtain ⟨i, hi, hic⟩ := exists_local_inv s1
  have h1 : (X - C a) ^ 3 ∣ sheetPoly f (a + α) (b + β) := (le_rootMultiplicity_iff hP0).mp hlt
  have h2 := order_der δ (order_of_root f _ _ _ i hi h1)
  have h3 := (dvd_sub h2.1 (h2.2.mul_left (PowerSeries.C (δ a))))
  rw [local_identity δ f _ _ a i hi] at h3
  have hu : IsUnit (ev (algebraMap 𝕜 (PowerSeries k)) (PowerSeries.C a + PowerSeries.X)
      (PowerSeries.C (b + β) - i) (derivative f)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, const_ev, isUnit_iff_ne_zero, hic]
    exact hf.smooth (fun h => T.moving ((hδ _).mpr h)) s3
  have h4 := (hu.dvd_mul_left.mp h3).mul_left ((PowerSeries.C (a + α - a) - PowerSeries.X) ^ 2)
  have h5 : (PowerSeries.C (a + α - a) - PowerSeries.X) ^ 2 *
      (PowerSeries.C (δ (b + β)) + i ^ 2 * PowerSeries.C (δ (a + α)))
      = PowerSeries.C (δ (b + β)) * (PowerSeries.C α ^ 2 + PowerSeries.X * (PowerSeries.X
        - PowerSeries.C (2 * α))) + PowerSeries.C (δ (a + α)) := by
    rw [add_sub_cancel_left] at hi ⊢
    have : (PowerSeries.C (2 * α) : PowerSeries k) = 2 * PowerSeries.C α := by
      rw [map_mul]; rfl
    rw [this]
    linear_combination PowerSeries.C (δ (a + α)) * ((PowerSeries.C α - PowerSeries.X) * i + 1) * hi
  rw [h5] at h4
  have h6 := PowerSeries.X_pow_dvd_iff.mp h4 1 (by norm_num)
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap 𝕜 k).injective
  rw [map_add (PowerSeries.coeff 1), PowerSeries.coeff_C_mul, map_add (PowerSeries.coeff 1), ← map_pow, PowerSeries.coeff_C, PowerSeries.coeff_C,
    PowerSeries.coeff_succ_X_mul] at h6
  simp at h6
  rcases h6 with h6 | h6
  · exact T.der_snd_ne (by rw [map_add]; exact h6)
  · exact hα h6

end Erdos104UnitCircles
