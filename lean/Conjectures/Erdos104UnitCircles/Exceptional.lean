import Conjectures.Erdos104UnitCircles.Charts
import Conjectures.Erdos104UnitCircles.Sites
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Conjugation, lines and circles
-/

open Polynomial ComplexConjugate

namespace Erdos104UnitCircles

/-- Conjugation of polynomials in the isotropic coordinates: the two variables are exchanged and the
coefficients conjugated. -/
noncomputable def star2 : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (starRingEnd ℂ)) ![MvPolynomial.X 1, MvPolynomial.X 0]

lemma star2_star2 (G : MvPolynomial (Fin 2) ℂ) : star2 (star2 G) = G := by
  have h : star2.comp star2 = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [star2]
    · fin_cases i <;> simp [star2]
  exact congrArg (fun g : MvPolynomial (Fin 2) ℂ →+* _ => g G) h

lemma eval_star2 (a b : ℂ) (G : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.aeval ![a, b] (star2 G) = conj (MvPolynomial.aeval ![conj b, conj a] G) := by
  have h : ((MvPolynomial.aeval ![a, b] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ) : _ →+* ℂ).comp star2
      = (starRingEnd ℂ).comp
        ((MvPolynomial.aeval ![conj b, conj a] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ) : _ →+* ℂ) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [star2]
    · fin_cases i <;> simp [star2]
  exact congrArg (fun g : MvPolynomial (Fin 2) ℂ →+* ℂ => g G) h

lemma irreducible_star2 {G : MvPolynomial (Fin 2) ℂ} (h : Irreducible G) : Irreducible (star2 G) := by
  let e : MvPolynomial (Fin 2) ℂ ≃+* MvPolynomial (Fin 2) ℂ :=
    { star2 with invFun := star2, left_inv := star2_star2, right_inv := star2_star2 }
  exact (MulEquiv.irreducible_iff e).mpr h

lemma toCurve_star2 (G : MvPolynomial (Fin 2) ℂ) :
    toCurve (star2 G) = (Bivariate.swap (toCurve G)).map (mapRingHom (starRingEnd ℂ)) := by
  have h : toCurve.comp star2 = ((mapRingHom (mapRingHom (starRingEnd ℂ))).comp
      ((Bivariate.swap (R := ℂ) : ℂ[X][X] ≃ₐ[ℂ] ℂ[X][X]) : ℂ[X][X] →+* ℂ[X][X])).comp toCurve := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [star2, toCurve, Polynomial.algebraMap_apply, Bivariate.swap_C_C]
    · fin_cases i <;> simp [star2, toCurve, Bivariate.swap_X, Bivariate.swap_Y]
  exact congrArg (fun g : MvPolynomial (Fin 2) ℂ →+* ℂ[X][X] => g G) h

lemma coeff_star2 (G : MvPolynomial (Fin 2) ℂ) (i j : ℕ) :
    ((toCurve (star2 G)).coeff i).coeff j = conj (((toCurve G).coeff j).coeff i) := by
  rw [toCurve_star2, coeff_map, coe_mapRingHom, coeff_map, coeff_coeff_swap]

/-- A factor that divides its conjugate agrees with it up to a constant. -/
lemma exists_conj_const {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G) (h : G ∣ star2 G) :
    ∃ κ : ℂ, κ ≠ 0 ∧ toCurve (star2 G) = C (C κ) * toCurve G := by
  obtain ⟨u, hu⟩ := (hG.associated_of_dvd (irreducible_star2 hG) h)
  obtain ⟨p, hp, hpu⟩ := Polynomial.isUnit_iff.mp (u.isUnit.map toCurve)
  obtain ⟨κ, hκ, rfl⟩ := Polynomial.isUnit_iff.mp hp
  exact ⟨κ, hκ.ne_zero, by rw [← hu, map_mul, mul_comm, ← hpu]⟩

/-- Factors that agree with their conjugates are curves with equal degrees in the two coordinates. -/
lemma isCurve_of_dvd_star2 {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G) (h : G ∣ star2 G) :
    IsCurve (toCurve G) (toCurve G).natDegree := by
  obtain ⟨κ, hκ, hk⟩ := exists_conj_const hG h
  have hirr := irreducible_toCurve hG
  have h1 : (Bivariate.swap (toCurve G)).natDegree = (toCurve G).natDegree := by
    have h2 := congrArg natDegree hk
    rw [toCurve_star2, natDegree_map_eq_of_injective
      (Polynomial.map_injective _ (starRingEnd ℂ).injective),
      natDegree_C_mul (by simpa using hκ)] at h2
    exact h2
  refine ⟨hirr, rfl, h1, Nat.pos_of_ne_zero fun h0 => ?_⟩
  rw [eq_C_of_natDegree_eq_zero h0] at hirr h1
  rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective, natDegree_C] at h1
  rw [eq_C_of_natDegree_eq_zero h1] at hirr
  have h2 : ((toCurve G).coeff 0).coeff 0 ≠ 0 := by
    intro h0; rw [h0] at hirr; simp at hirr
  exact hirr.not_isUnit ((isUnit_C.mpr (isUnit_C.mpr (isUnit_iff_ne_zero.mpr h2))))

/-- The general bilinear form in the isotropic coordinates. -/
noncomputable def bil (a b c e : ℂ) : ℂ[X][X] := C (C a * X + C b) * X + C (C c * X + C e)

lemma ev_bil (a b c e x y : ℂ) :
    ev (algebraMap ℂ ℂ) x y (bil a b c e) = a * x * y + b * y + c * x + e := by
  simp only [bil, ev, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, coe_eval₂RingHom, Algebra.algebraMap_self,
    RingHom.id_apply]
  ring

lemma IsCurve.eq_bil {f : ℂ[X][X]} (hf : IsCurve f 1) : ∃ a b c e, f = bil a b c e ∧
    a = (f.coeff 1).coeff 1 ∧ b = (f.coeff 1).coeff 0 ∧ c = (f.coeff 0).coeff 1 ∧
    (a ≠ 0 ∨ b ≠ 0) ∧ (a ≠ 0 ∨ c ≠ 0) := by
  have hd : ∀ i, (f.coeff i).natDegree ≤ 1 := by
    intro i
    refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [← coeff_coeff_swap]
    have h0 : (Bivariate.swap f).coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hf.degA]; exact hj)
    rw [h0, coeff_zero]
  have h1 : f.coeff 1 = C ((f.coeff 1).coeff 1) * X + C ((f.coeff 1).coeff 0) :=
    eq_X_add_C_of_natDegree_le_one (hd 1)
  have h0 : f.coeff 0 = C ((f.coeff 0).coeff 1) * X + C ((f.coeff 0).coeff 0) :=
    eq_X_add_C_of_natDegree_le_one (hd 0)
  refine ⟨_, _, _, (f.coeff 0).coeff 0, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · rw [bil, ← h1, ← h0]; exact eq_X_add_C_of_natDegree_le_one hf.degB.le
  · by_contra hcon
    push Not at hcon
    rw [hcon.1, hcon.2] at h1
    have : f.coeff 1 ≠ 0 := by
      have := leadingCoeff_ne_zero.mpr hf.irr.ne_zero
      rwa [leadingCoeff, hf.degB] at this
    exact this (by rw [h1]; simp)
  · by_contra hcon
    push Not at hcon
    have h2 : (Bivariate.swap f).coeff 1 ≠ 0 := by
      have := leadingCoeff_ne_zero.mpr hf.swap.irr.ne_zero
      rwa [leadingCoeff, hf.degA] at this
    apply h2
    have h3 : ((Bivariate.swap f).coeff 1).natDegree ≤ 1 := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
      rw [coeff_coeff_swap]
      have h0 : f.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hf.degB]; exact hj)
      rw [h0, coeff_zero]
    rw [eq_X_add_C_of_natDegree_le_one h3, coeff_coeff_swap, coeff_coeff_swap, hcon.1, hcon.2]
    simp

/-- A line or circle through three distinct points of a unit circle is that circle. -/
lemma IsCurve.dvd_circ_of_three {f : ℂ[X][X]} (hf : IsCurve f 1) {p : Fin 3 → ℂ}
    (hp : Function.Injective p) {c : ℂ} (h : ∀ i, ‖c - p i‖ = 1)
    (h0 : ∀ i, ev (algebraMap ℂ ℂ) (p i) (conj (p i)) f = 0) : f ∣ circ c (conj c) 1 := by
  obtain ⟨a, b, d, e, hfe, -, -, -, hab, -⟩ := hf.eq_bil
  have h1 : ∀ i, (c - p i) * (conj c - conj (p i)) = 1 := fun i => norm_sub_eq_one_iff.mp (h i)
  simp only [hfe, ev_bil] at h0
  have hdist : ∀ i i', i ≠ i' → p i - p i' ≠ 0 ∧ conj (p i) - conj (p i') ≠ 0 := fun i i' hne =>
    ⟨sub_ne_zero.mpr (hp.ne hne), sub_ne_zero.mpr ((starRingEnd ℂ).injective.ne (hp.ne hne))⟩
  set q : Fin 3 → ℂ := fun i => conj (p i) with hq
  set c' := conj c
  have hn : (p 1 - p 0) * (p 2 - p 0) * (q 2 - q 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hdist 1 0 (by decide)).1 (hdist 2 0 (by decide)).1) (hdist 2 1 (by decide)).2
  have hD : (p 1 - p 0) * (q 2 - q 0) - (p 2 - p 0) * (q 1 - q 0) ≠ 0 := by
    intro h0
    apply hn
    linear_combination (c - p 0) * h0 + (p 2 - p 1) * h1 0 + (p 0 - p 2) * h1 1 + (p 1 - p 0) * h1 2
  have l : ∀ i, (d + a * c') * p i + (b + a * c) * q i + (e - a * (c * c' - 1)) = 0 := fun i => by
    linear_combination h0 i - a * h1 i
  have e1 : d + a * c' = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_right hD
    linear_combination (q 2 - q 0) * (l 1 - l 0) - (q 1 - q 0) * (l 2 - l 0)
  have e2 : b + a * c = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_right hD
    linear_combination (p 1 - p 0) * (l 2 - l 0) - (p 2 - p 0) * (l 1 - l 0)
  have e3 : e - a * (c * c' - 1) = 0 := by
    have := l 0
    rw [e1, e2] at this; linear_combination this
  have ha : a ≠ 0 := by
    rintro rfl
    rcases hab with h | h
    · exact h rfl
    · exact h (by linear_combination e2)
  refine ⟨C (C a⁻¹), ?_⟩
  have hb : b = -(a * c) := by linear_combination e2
  have hd : d = -(a * c') := by linear_combination e1
  have he : e = a * (c * c' - 1) := by linear_combination e3
  have haa : (C (C a⁻¹) : ℂ[X][X]) * C (C a) = 1 := by
    rw [← C_mul, ← C_mul, inv_mul_cancel₀ ha, C_1, C_1]
  rw [hfe, hb, hd, he]
  simp only [bil, circ, map_neg, map_mul, map_add, map_sub, map_one] at *
  linear_combination (-((C X - C (C c)) * (X - C (C c')) - 1)) * haa

/-- Coefficients of a line or circle that agrees with its conjugate. -/
lemma line_or_circle {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G) (h : G ∣ star2 G)
    (hf : IsCurve (toCurve G) 1) {p₀ : ℂ} (h0 : MvPolynomial.aeval ![p₀, conj p₀] G = 0) :
    (∃ (c : ℂ) (r : ℝ), 0 < r ∧ Associated (circ c (conj c) ((r : ℂ) ^ 2)) (toCurve G)) ∨
      ∃ s s' r α : ℂ, s ≠ 0 ∧ s' ≠ 0 ∧ s * α ^ 2 = s' ∧ ‖α‖ = 1 ∧ Associated (lin s s' r) (toCurve G) := by
  obtain ⟨κ, hκ, hk⟩ := exists_conj_const hG h
  obtain ⟨a, b, d, e, hfe, ha, hb, hd, hab, had⟩ := hf.eq_bil
  have hc : ∀ i j, conj (((toCurve G).coeff j).coeff i) = κ * ((toCurve G).coeff i).coeff j := by
    intro i j
    rw [← coeff_star2, hk, coeff_C_mul, coeff_C_mul]
  have h11 := hc 1 1
  have h10 := hc 1 0
  have h01 := hc 0 1
  rw [← ha] at h11
  rw [← hb, ← hd] at h10 h01
  have hev : a * p₀ * conj p₀ + b * conj p₀ + d * p₀ + e = 0 := by
    rw [← ev_bil, ← hfe, ev_toCurve]; exact h0
  by_cases ha0 : a = 0
  · right
    have hb0 : b ≠ 0 := hab.resolve_left (not_not.mpr ha0)
    have hd0 : d ≠ 0 := had.resolve_left (not_not.mpr ha0)
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (b / d) (n := 2) (by norm_num)
    have n1 : ‖d‖ = ‖κ‖ * ‖b‖ := by rw [← norm_mul, ← h10, RCLike.norm_conj]
    have n2 : ‖b‖ = ‖κ‖ * ‖d‖ := by rw [← norm_mul, ← h01, RCLike.norm_conj]
    have pb := norm_pos_iff.mpr hb0
    have pd := norm_pos_iff.mpr hd0
    have nb : ‖b‖ = ‖d‖ := by
      have : ‖b‖ * ‖b‖ = ‖d‖ * ‖d‖ := by
        calc ‖b‖ * ‖b‖ = (‖κ‖ * ‖d‖) * ‖b‖ := by rw [← n2]
          _ = ‖d‖ * (‖κ‖ * ‖b‖) := by ring
          _ = ‖d‖ * ‖d‖ := by rw [← n1]
      nlinarith
    refine ⟨d, b, e, α, hd0, hb0, by rw [hα]; field_simp, ?_, ?_⟩
    · have h1 : ‖α‖ ^ 2 = 1 := by rw [← norm_pow, hα, norm_div, nb, div_self pd.ne']
      have := norm_nonneg α
      nlinarith
    · rw [hfe, ha0]
      have : lin d b e = bil 0 b d e := by simp only [lin, bil, C_0, zero_mul, zero_add]
      rw [this]
  · left
    have hcc : conj (-(b / a)) = -(d / a) := by
      have h2 : conj a ≠ 0 := by simpa using ha0
      rw [map_neg, map_div₀, h01, h11, mul_div_mul_left _ _ hκ]
    have hK : (p₀ - -(b / a)) * conj (p₀ - -(b / a)) = b * d / a ^ 2 - e / a := by
      rw [map_sub, hcc]
      field_simp
      linear_combination a * hev
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hK
    push_cast at hK
    have hfac : C (C a⁻¹) * toCurve G = circ (-(b / a)) (conj (-(b / a))) ((‖p₀ - -(b / a)‖ : ℂ) ^ 2) := by
      have haa : (C (C a⁻¹) : ℂ[X][X]) * C (C a) = 1 := by
        rw [← C_mul, ← C_mul, inv_mul_cancel₀ ha0, C_1, C_1]
      rw [hcc, hK, hfe]
      simp only [bil, circ, div_eq_mul_inv, map_neg, map_mul, map_add, map_sub]
      simp only [pow_two, mul_inv, map_mul]
      linear_combination (C X * X) * haa
    have hunit : IsUnit (C (C a⁻¹) : ℂ[X][X]) :=
      isUnit_C.mpr (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero ha0)))
    refine ⟨-(b / a), ‖p₀ - -(b / a)‖, norm_pos_iff.mpr fun h0 => ?_, ?_⟩
    · rw [h0, norm_zero] at hfac
      have hirr : Irreducible (C (C a⁻¹) * toCurve G) := (irreducible_isUnit_mul hunit).mpr hf.irr
      rw [hfac, circ] at hirr
      simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, C_0,
        sub_zero] at hirr
      rcases hirr.isUnit_or_isUnit rfl with h | h
      · exact not_isUnit_X_sub_C _ (isUnit_C.mp h)
      · exact not_isUnit_X_sub_C _ h
    · rw [← hfac]
      exact associated_unit_mul_left _ _ hunit

end Erdos104UnitCircles
