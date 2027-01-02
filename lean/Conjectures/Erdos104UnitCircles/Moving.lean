import Conjectures.Erdos104UnitCircles.Lifts
import Conjectures.Erdos104UnitCircles.Obstruction

/-!
# Jacobians along families of sites
-/

open Polynomial

namespace Erdos104UnitCircles

variable {𝕜 k : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [Field k] [Algebra 𝕜 k]
  {δ : Derivation 𝕜 k k} {a b α β : k}

omit [IsAlgClosed 𝕜] [CharZero 𝕜] in
lemma der_cenZ (a α : k) : coefD δ (cenZ a α) = PowerSeries.C (δ a) + PowerSeries.C (δ α) * (1 + PowerSeries.X)
    ∧ derX 𝕜 (cenZ a α) = PowerSeries.C α := by
  constructor
  · simp only [cenZ, map_add, Derivation.leibniz, coefD_C, coefD_X, Derivation.map_one_eq_zero, smul_eq_mul]
    ring
  · simp only [cenZ, map_add, Derivation.leibniz, derX_C, derX_X, Derivation.map_one_eq_zero, smul_eq_mul]
    ring

omit [IsAlgClosed 𝕜] [CharZero 𝕜] in
lemma der_cenW (b β : k) :
    coefD δ (cenW b β) = PowerSeries.C (δ b) + PowerSeries.C (δ β) * (1 + PowerSeries.X)⁻¹
    ∧ derX 𝕜 (cenW b β) = - (PowerSeries.C β * (1 + PowerSeries.X)⁻¹ ^ 2) := by
  set i : PowerSeries k := (1 + PowerSeries.X)⁻¹ with hi
  have h0 : (1 + PowerSeries.X : PowerSeries k) * i = 1 := one_add_X_mul_inv
  have h1 : coefD δ ((1 + PowerSeries.X : PowerSeries k) * i) = coefD δ 1 := by rw [h0]
  have h2 : derX 𝕜 ((1 + PowerSeries.X : PowerSeries k) * i) = derX 𝕜 1 := by rw [h0]
  simp only [map_add, Derivation.leibniz, coefD_X, Derivation.map_one_eq_zero, smul_eq_mul, add_zero,
    mul_zero] at h1
  simp only [map_add, Derivation.leibniz, derX_X, Derivation.map_one_eq_zero, smul_eq_mul, zero_add,
    mul_one] at h2
  have h3 : coefD δ i = 0 := by linear_combination i * h1 - coefD δ i * h0
  have h4 : derX 𝕜 i = - i ^ 2 := by linear_combination i * h2 - derX 𝕜 i * h0
  constructor
  · simp only [cenW, map_add, Derivation.leibniz, coefD_C, smul_eq_mul, ← hi, h3]; ring
  · simp only [cenW, map_add, Derivation.leibniz, derX_C, smul_eq_mul, ← hi, h4]; ring

omit [IsAlgClosed 𝕜] in
/-- The two coordinates of the moving center have a nonzero Jacobian. -/
lemma Tangency.jac_center (T : Tangency δ a b α β) :
    jac (coefD δ) (derX 𝕜) (cenZ a α) (cenW b β) ≠ 0 := by
  intro h
  rw [jac, (der_cenZ a α).1, (der_cenZ (δ := δ) a α).2, (der_cenW b β).1, (der_cenW (δ := δ) b β).2] at h
  set i : PowerSeries k := (1 + PowerSeries.X)⁻¹ with hi
  have h0 : (1 + PowerSeries.X : PowerSeries k) * i = 1 := one_add_X_mul_inv
  have h1 : (PowerSeries.C α : PowerSeries k) * PowerSeries.C (δ b) + PowerSeries.C β * PowerSeries.C (δ a) = 0 := by
    rw [← map_mul, ← map_mul, ← map_add, T.tan, map_zero]
  have h2 : (PowerSeries.C α : PowerSeries k) * PowerSeries.C (δ β) + PowerSeries.C β * PowerSeries.C (δ α) = 0 := by
    rw [← map_mul, ← map_mul, ← map_add, T.der_unit, map_zero]
  have h3 : (PowerSeries.C (β * δ a) : PowerSeries k) * (PowerSeries.X * (PowerSeries.X + PowerSeries.C 2)) = 0 := by
    have h4 : (PowerSeries.C 2 : PowerSeries k) = 2 := rfl
    have h5 : (1 + PowerSeries.X : PowerSeries k) ^ 2 * i ^ 2 = 1 := by rw [← mul_pow, h0, one_pow]
    rw [map_mul, h4]
    linear_combination (1 + PowerSeries.X) ^ 2 * h
      + (PowerSeries.C β * (PowerSeries.C (δ a) + PowerSeries.C (δ α) * (1 + PowerSeries.X))) * h5
      + (1 + PowerSeries.X) ^ 2 * h1 + (1 + PowerSeries.X) * h2
      + (1 + PowerSeries.X) * PowerSeries.C α * PowerSeries.C (δ β) * h0
  have hc : CharZero k := charZero_of_injective_algebraMap (algebraMap 𝕜 k).injective
  rcases mul_eq_zero.mp h3 with h4 | h4
  · rw [← map_zero (PowerSeries.C (R := k))] at h4
    exact mul_ne_zero (right_ne_zero_of_mul (by rw [T.unit]; exact one_ne_zero)) T.moving
      (PowerSeries.C_injective h4)
  · rcases mul_eq_zero.mp h4 with h5 | h5
    · exact PowerSeries.X_ne_zero h5
    · have := congrArg PowerSeries.constantCoeff h5
      simp at this

/-- At the tangential center the two derivatives of a family of sites are proportional. -/
lemma GoodSite.der {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e)
    (hδ : ∀ x : k, δ x = 0 ↔ x ∈ acl 𝕜 (∅ : Set k)) (T : Tangency δ a b α β) {A B : PowerSeries k}
    (h : GoodSite f a b α β A B) :
    δ (PowerSeries.constantCoeff A) = δ (a + α) / α * PowerSeries.constantCoeff (derX 𝕜 A) ∧
    δ (PowerSeries.constantCoeff B) = δ (a + α) / α * PowerSeries.constantCoeff (derX 𝕜 B) := by
  have hα := T.ne_zero
  have g1 := congrArg PowerSeries.constantCoeff h.dist
  have g3 := congrArg (fun u => PowerSeries.constantCoeff (coefD δ u)) h.dist
  have g4 := congrArg (fun u => PowerSeries.constantCoeff (derX 𝕜 u)) h.dist
  have g5 := congrArg (fun u => PowerSeries.constantCoeff (coefD δ u)) h.mem
  have g6 := congrArg (fun u => PowerSeries.constantCoeff (derX 𝕜 u)) h.mem
  have hce : ∀ (A B : PowerSeries k) (f : 𝕜[X][X]),
      PowerSeries.constantCoeff (ev (algebraMap 𝕜 (PowerSeries k)) A B f)
        = ev (algebraMap 𝕜 k) (PowerSeries.constantCoeff A) (PowerSeries.constantCoeff B) f := by
    intro A B f
    have := map_ev (algebraMap 𝕜 (PowerSeries k)) ((constHom 𝕜 k : _ →ₐ[𝕜] k) : PowerSeries k →+* k) A B f
    rw [AlgHom.comp_algebraMap] at this
    exact this
  have g2 : ev (algebraMap 𝕜 k) (PowerSeries.constantCoeff A) (PowerSeries.constantCoeff B) f = 0 := by
    rw [← hce, h.mem, map_zero]
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, map_mul, map_zero,
    Derivation.map_one_eq_zero, der_ev, hce, constantCoeff_coefD, const_cenZ, const_cenW,
    (der_cenZ (δ := δ) a α).2, (der_cenW (δ := δ) b β).2, map_neg, map_pow,
    PowerSeries.constantCoeff_C, map_one] at g1 g3 g4 g5 g6
  have hi : PowerSeries.constantCoeff ((1 + PowerSeries.X : PowerSeries k)⁻¹) = 1 := by simp
  rw [hi] at g4
  set A0 := PowerSeries.constantCoeff A
  set B0 := PowerSeries.constantCoeff B
  set A1 := PowerSeries.constantCoeff (derX 𝕜 A)
  set B1 := PowerSeries.constantCoeff (derX 𝕜 B)
  have hA0 := hf.site_moving hδ T (by rw [← g1]) g2 h.away
  have hfb := hf.smooth hA0 g2
  set p := ev (algebraMap 𝕜 k) B0 A0 (derivative (Bivariate.swap f))
  set q := ev (algebraMap 𝕜 k) A0 B0 (derivative f)
  have hsnd := T.der_snd
  rw [map_add, map_add] at hsnd
  have hv0 : a + α - A0 ≠ 0 := left_ne_zero_of_mul (by rw [g1]; exact one_ne_zero)
  have hdA : δ A0 ≠ 0 := fun h0 => hA0 ((hδ _).mp h0)
  -- the normal functional of the unit circle does not vanish on the tangent vector
  have hL : (b + β - B0) * q - (a + α - A0) * p ≠ 0 := by
    intro hL
    have e1 : (b + β - B0) * (δ a + δ α) + (a + α - A0) * (δ b + δ β) = 0 := by
      have : q * ((b + β - B0) * (δ a + δ α) + (a + α - A0) * (δ b + δ β)) = 0 := by
        linear_combination q * g3 + (a + α - A0) * g5 + δ A0 * hL
      exact (mul_eq_zero.mp this).resolve_left hfb
    have e2 : (δ b + δ β) * ((a + α - A0) ^ 2 - α ^ 2) = 0 := by
      linear_combination (a + α - A0) * e1 - (δ a + δ α) * g1 - hsnd
    exact mul_ne_zero (by rw [← map_add]; exact T.der_snd_ne) (sub_ne_zero.mpr h.away) e2
  have hk : δ (a + α) / α * α = δ a + δ α := by rw [div_mul_cancel₀ _ hα, map_add]
  set κ := δ (a + α) / α
  have hk2 : κ * β = -(δ b + δ β) := by
    have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
    apply mul_left_cancel₀ hα2
    linear_combination κ * α * T.unit + hk + hsnd
  have hA : δ A0 - κ * A1 = 0 := by
    have : ((b + β - B0) * q - (a + α - A0) * p) * (δ A0 - κ * A1) = 0 := by
      linear_combination -q * g3 + κ * q * g4 - (a + α - A0) * (g5 - κ * g6)
        - q * (b + β - B0) * hk + q * (a + α - A0) * hk2
    exact (mul_eq_zero.mp this).resolve_left hL
  have hB : δ B0 - κ * B1 = 0 := by
    have : q * (δ B0 - κ * B1) = 0 := by linear_combination g5 - κ * g6 - p * hA
    exact (mul_eq_zero.mp this).resolve_left hfb
  exact ⟨sub_eq_zero.mp hA, sub_eq_zero.mp hB⟩

omit [IsAlgClosed 𝕜] in
/-- If the center is algebraic over two families, their Jacobian is not zero. -/
lemma jac_ne_zero {N : Type*} [Field N] [Algebra 𝕜 N] (j : PowerSeries k →ₐ[𝕜] N)
    (d e : Derivation 𝕜 (PowerSeries k) (PowerSeries k)) (d1 e1 : Derivation 𝕜 N N)
    (hj : Function.Injective j) (hd : ∀ u, d1 (j u) = j (d u)) (he : ∀ u, e1 (j u) = j (e u))
    {x y z w : PowerSeries k} (hx : d x ≠ 0) (hz : j z ∈ acl 𝕜 {j x, j y}) (hw : j w ∈ acl 𝕜 {j x, j y})
    (h : jac d e z w ≠ 0) : jac d e x y ≠ 0 := by
  intro h0
  rw [jac] at h0
  let D : Derivation 𝕜 N N := j (e x) • d1 - j (d x) • e1
  have hD : ∀ u, D (j u) = j (e x * d u - d x * e u) := by
    intro u
    change j (e x) * d1 (j u) - j (d x) * e1 (j u) = _
    rw [hd, he, map_sub, map_mul, map_mul]
  have hS : ∀ s ∈ ({j x, j y} : Set N), D s = 0 := by
    intro s hs
    rcases hs with rfl | rfl
    · rw [hD]; convert map_zero j using 2; ring
    · rw [hD]; convert map_zero j using 2; linear_combination -h0
  have h1 := der_acl D hS hz
  have h2 := der_acl D hS hw
  rw [hD, map_eq_zero_iff j hj] at h1 h2
  apply h
  rw [jac]
  apply mul_left_cancel₀ hx
  linear_combination d w * h1 - d z * h2

end Erdos104UnitCircles
