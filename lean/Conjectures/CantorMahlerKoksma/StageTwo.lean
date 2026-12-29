import Conjectures.CantorMahlerKoksma.StageAlg

/-!
# Splitting data for the second row and for degree one
-/

namespace CantorMahlerKoksma

open Polynomial Filter Topology

noncomputable section

set_option maxHeartbeats 1000000 in
/-- **Second row.** Height exponent `k (1 + u)` and separation exponent `2 - δ`. -/
theorem split_two {b k a c M : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) (ha : 0 < a)
    (hc0 : 0 < c) (hM0 : 0 < M) {L u δ : ℝ} (hu0 : 0 < u)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∃ x0 : ℕ, ∀ x y z t P : ℕ, x0 ≤ x → StageData b k M L u δ x y z t P →
      (∃ p : ℕ, p.Prime ∧ p ∣ (b ^ y) ^ k + a ∧ ¬ p ^ 2 ∣ (b ^ y) ^ k + a) →
      ∃ Z D N g, Split b k (k * (1 + u)) (2 - δ) κ x (alphaTwo b k a c M x y z t P)
        (intMinpoly (alphaTwo b k a c M x y z t P)) Z D N g := by
  have hk0 : 0 < k := by omega
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc0
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM0
  obtain ⟨κ1, k10, hsize⟩ := size_BZ (a := a) hb hk0 δ L
  obtain ⟨κ2, k20, hgap⟩ := unity_gap hb1 hk0
  obtain ⟨κ3, k30, hκ3⟩ := exists_rpow_ge hb1 (2 * M : ℝ)
  obtain ⟨κ4, k40, hκ4⟩ := exists_rpow_ge hb1 (8 * c : ℝ)
  obtain ⟨κ5, k50, hκ5⟩ := exists_rpow_ge hb1 (1 + 2 * c : ℝ)
  obtain ⟨κ6, k60, hκ6⟩ := exists_rpow_ge hb1 ((c ^ k * M ^ (2 * k) * a : ℕ) : ℝ)
  obtain ⟨x1, hx1⟩ := slope_ge (ε := u) hu0 (L + a + 1)
  obtain ⟨x2, hx2⟩ := slope_ge (ε := δ / k) (by positivity) (L + a + 1)
  obtain ⟨x3, hx3⟩ := slope_ge (ε := 1 - δ) (by linarith) (κ1 + 1)
  refine ⟨κ1 + κ2 + κ3 + κ4 + κ5 + κ6 + |L| + 2, by positivity, max (max x1 x2) (max x3 a),
    fun x y z t P hx h ⟨p, hp, hp1, hp2⟩ => ?_⟩
  set κ := κ1 + κ2 + κ3 + κ4 + κ5 + κ6 + |L| + 2 with hκ
  have hL0 := abs_nonneg L
  have mono : ∀ {r s : ℝ}, r ≤ s → (b : ℝ) ^ r ≤ (b : ℝ) ^ s := fun h =>
    Real.rpow_le_rpow_of_exponent_le hb1.le h
  have hL1 := hx1 x (by omega)
  have hL2 := hx2 x (by omega)
  have hL3 := hx3 x (by omega)
  have hx0 : (0 : ℝ) ≤ x := by positivity
  have hta : a + 1 ≤ t := by
    have := (abs_le.1 h.ht).1
    have h2 : (a : ℝ) + 1 ≤ t := by linarith
    exact_mod_cast h2
  have hya : a + 1 ≤ y := by
    have := (abs_le.1 h.hy).1
    have h2 : (a : ℝ) + 1 ≤ y := by linarith
    exact_mod_cast h2
  have hz0 : z ≠ 0 := by
    have := (abs_le.1 h.hz).1
    have h3 : (1 : ℝ) / k ≤ 1 / 2 := by gcongr
    have h4 : δ / k * x ≤ (1 - 1 / k) * δ * x := by
      have : δ / k ≤ (1 - 1 / k) * δ := by
        rw [div_eq_mul_one_div]; nlinarith
      gcongr
    have h2 : (1 : ℝ) ≤ z := by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
    intro h0; rw [h0] at h2; norm_num at h2
  obtain ⟨zb1, zb2⟩ := rootZ_bounds (a := a) (y := y) (by omega : 0 < b) hk0
  obtain ⟨s1, s2⟩ := hsize h
  have hn := rootZ_pow (a := a) (y := y) (by omega : 0 < b) hk0
  set Z := rootZ b k a y with hZdef
  set B : ℝ := 1 + (b : ℝ) ^ z with hB
  set X : ℝ := (b : ℝ) ^ x with hX
  have hXr : X = (b : ℝ) ^ (x : ℝ) := (Real.rpow_natCast _ _).symm
  have hX0 : 0 < X := by positivity
  have hB0 : 0 < B := by positivity
  have hY0 : 0 < (b : ℝ) ^ y := by positivity
  have hZ0 : 0 < Z := hY0.trans_le zb1
  set w := B * Z with hw
  have hw0 : 0 < w := by positivity
  have hwX : 2 * w ≤ X := by
    have h1 : w ≤ (b : ℝ) ^ ((x : ℝ) - 1) := s2.trans (mono (by linarith))
    rw [Real.rpow_sub hb0, Real.rpow_one, ← hXr, le_div_iff₀ hb0] at h1
    nlinarith
  set Q : ℝ := M * (b : ℝ) ^ t with hQ
  have hQ0 : 0 < Q := by positivity
  set α := alphaTwo b k a c M x y z t P with hα
  let p0 : ℤ := P * b ^ x + c * (M * b ^ t)
  let p1 : ℤ := -(P * (1 + b ^ z))
  let q0 : ℤ := M * b ^ t * b ^ x
  let q1 : ℤ := -(M * b ^ t * (1 + b ^ z))
  have ep0 : (p0 : ℝ) = P * X + c * Q := by simp [p0, hX, hQ]
  have ep1 : (p1 : ℝ) = -(P * B) := by simp [p1, hB]
  have eq0 : (q0 : ℝ) = Q * X := by simp [q0, hX, hQ]
  have eq1 : (q1 : ℝ) = -(Q * B) := by simp [q1, hB, hQ]
  have hXw : X - w ≠ 0 := by linarith
  have hαe : α = P / Q + c / (X - w) := rfl
  have hrel : α * ((q0 : ℝ) + q1 * Z) = p0 + p1 * Z := by
    rw [ep0, ep1, eq0, eq1, hαe, show Q * X + -(Q * B) * Z = Q * (X - w) by rw [hw]; ring]
    field_simp
    rw [hw]; ring
  have hirr := irreducible_pow_sub hk0 hp hp1 hp2
  have hP0 : P ≠ 0 := by
    rintro rfl
    have := h.cop; rw [Nat.coprime_zero_left] at this; omega
  obtain ⟨halg, hdeg⟩ := algDegree_mobius hirr hk0 hn (p0 := p0) (p1 := p1) (q0 := q0) (q1 := q1)
    (by
      have : p1 * q0 - p0 * q1 = c * (M * b ^ t) * (M * b ^ t * (1 + b ^ z)) := by
        simp only [p0, p1, q0, q1]; ring
      rw [this]; positivity)
    (by
      rw [eq0, eq1, show Q * X + -(Q * B) * Z = Q * (X - w) by rw [hw]; ring]
      exact mul_ne_zero hQ0.ne' hXw) hrel
  have hBn : (1 + b ^ z).Coprime b := coprime_one_add_pow hz0
  have hp1c : p1.natAbs.Coprime b := by
    have : p1.natAbs = P * (1 + b ^ z) := by
      have : p1 = -((P * (1 + b ^ z) : ℕ) : ℤ) := by simp only [p1]; push_cast; ring
      rw [this, Int.natAbs_neg, Int.natAbs_natCast]
    rw [this]
    exact Nat.Coprime.mul_left h.cop hBn
  -- the denominators
  have hDeq : ∀ ζ : ℂ, (q0 : ℂ) + ζ * Z * q1 = (Q : ℂ) * (X - ζ * w) := by
    intro ζ
    have h3 : (q0 : ℂ) = ((Q * X : ℝ) : ℂ) := by rw [← eq0]; simp
    have h4 : (q1 : ℂ) = ((-(Q * B) : ℝ) : ℂ) := by rw [← eq1]; simp
    rw [h3, h4, hw]; push_cast; ring
  have hNeq : ∀ ζ : ℂ, (p0 : ℂ) + ζ * Z * p1 = P * (X - ζ * w) + c * Q := by
    intro ζ
    have h3 : (p0 : ℂ) = ((P * X + c * Q : ℝ) : ℂ) := by rw [← ep0]; simp
    have h4 : (p1 : ℂ) = ((-(P * B) : ℝ) : ℂ) := by rw [← ep1]; simp
    rw [h3, h4, hw]; push_cast; ring
  have hnw : ∀ ζ : ℂ, ζ ^ k = 1 → X / 2 ≤ ‖(X : ℂ) - ζ * w‖ ∧ ‖(X : ℂ) - ζ * w‖ ≤ 2 * X := by
    intro ζ hζ
    have e1 : ‖ζ * (w : ℂ)‖ = w := by
      rw [norm_mul, (hgap ζ hζ).1, one_mul, Complex.norm_real, Real.norm_of_nonneg hw0.le]
    have e2 : ‖(X : ℂ)‖ = X := by rw [Complex.norm_real, Real.norm_of_nonneg hX0.le]
    constructor
    · have := norm_sub_norm_le (X : ℂ) (ζ * w)
      rw [e1, e2] at this; linarith
    · have := norm_sub_le (X : ℂ) (ζ * w)
      rw [e1, e2] at this; linarith
  have hQC : ‖(Q : ℂ)‖ = Q := by rw [Complex.norm_real, Real.norm_of_nonneg hQ0.le]
  have hbt : (b : ℝ) ^ (u * x - |L|) ≤ (b : ℝ) ^ t ∧ (b : ℝ) ^ t ≤ (b : ℝ) ^ (u * x + |L|) := by
    have := abs_le.1 h.ht
    have := le_abs_self L
    rw [← Real.rpow_natCast]
    exact ⟨mono (by linarith), mono (by linarith)⟩
  have hAk : (k : ℝ) * (1 + u) / k * x = x + u * x := by field_simp
  have hne : ∀ ζ : ℂ, ζ ^ k = 1 → (X : ℂ) - ζ * w ≠ 0 := fun ζ hζ => by
    rw [← norm_pos_iff]; exact lt_of_lt_of_le (by positivity) (hnw ζ hζ).1
  have hQC0 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ0.ne'
  suffices H : ∃ g, Split b k (k * (1 + u)) (2 - δ) κ x α (intMinpoly α) (nthRootsFinset k (1 : ℂ))
      (fun ζ => (q0 : ℂ) + ζ * Z * q1) (fun ζ => (p0 : ℂ) + ζ * Z * p1) g from
    ⟨_, _, _, H⟩
  refine split_mobius hb1 hk0 (n := (b ^ y) ^ k + a) hn hrel halg hdeg
    (γ := c ^ k * M ^ (2 * k) * a) ?_ (by positivity) (hκ6.trans (mono (by linarith))) ?_ ?_ ?_ ?_
  · intro g hg
    refine dvd_of_local (E := t * (2 * k)) (τ := a) (b := b) ha ?_ (fun h' h1 h2 => ?_)
      Nat.lt_two_pow_self
    · have h1 := dvd_homogeneous hg P (Q := M * b ^ t) (by positivity)
      have e : (q0 * P - p0 * (M * b ^ t)) ^ k - (((b ^ y) ^ k + a : ℕ) : ℤ) *
          (p1 * (M * b ^ t) - q1 * P) ^ k = (-((c * (M * b ^ t) ^ 2 : ℕ) : ℤ)) ^ k := by
        have e1 : q0 * P - p0 * (M * b ^ t) = -((c * (M * b ^ t) ^ 2 : ℕ) : ℤ) := by
          simp only [q0, p0]; push_cast; ring
        have e2 : p1 * (M * b ^ t) - q1 * P = 0 := by simp only [q1, p1]; ring
        rw [e1, e2, zero_pow hk0.ne', mul_zero, sub_zero]
      rw [e] at h1
      have h3 := Int.natAbs_dvd_natAbs.2 h1
      rw [Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_natCast] at h3
      have h4 : (c * (M * b ^ t) ^ 2) ^ k = c ^ k * M ^ (2 * k) * b ^ (t * (2 * k)) := by
        rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul, mul_assoc]
      rwa [h4] at h3
    · have hxa : a ≤ x := by omega
      refine local_const hk0 (q0 := q0) (q1 := q1) (p0 := p0) (p1 := p1) (y := y) ?_ (by omega)
        hp1c h2 ?_
      · refine dvd_add (Dvd.dvd.mul_left (pow_dvd_pow _ hxa) _)
          (Dvd.dvd.mul_left (Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _) _)
      · refine (C_dvd_iff_dvd_coeff _ _).2 fun i => ?_
        have h5 := (C_dvd_iff_dvd_coeff _ _).1 hg i
        exact (Int.natCast_dvd.2 h1).trans h5
  · intro ζ hζ
    rw [hDeq, norm_mul, hQC, hAk]
    calc (b : ℝ) ^ (x + u * x - κ) ≤ (b : ℝ) ^ (u * x - |L|) * (b : ℝ) ^ ((x : ℝ) - 1) := by
          rw [← Real.rpow_add hb0]; exact mono (by linarith)
      _ ≤ Q * (X / 2) := by
          rw [Real.rpow_sub hb0 (x : ℝ), Real.rpow_one, ← hXr]
          gcongr
          exact hbt.1.trans (le_mul_of_one_le_left (by positivity) hMR)
      _ ≤ _ := by gcongr; exact (hnw ζ hζ).1
  · intro ζ hζ
    rw [hDeq, norm_mul, hQC, hAk]
    calc _ ≤ Q * (2 * X) := by gcongr; exact (hnw ζ hζ).2
      _ = (2 * M) * ((b : ℝ) ^ t * X) := by rw [hQ]; ring
      _ ≤ (b : ℝ) ^ κ3 * ((b : ℝ) ^ (u * x + |L|) * (b : ℝ) ^ (x : ℝ)) := by
          rw [← hXr]; gcongr; exact hbt.2
      _ = (b : ℝ) ^ (κ3 + (u * x + |L| + x)) := by
          rw [Real.rpow_add hb0 κ3, Real.rpow_add hb0 (u * x + |L|)]
      _ ≤ _ := mono (by linarith)
  · intro ζ hζ
    have h1 := hnw ζ hζ
    rw [hNeq, hDeq]
    have hr : (P : ℝ) ≤ Q := by simp only [hQ]; exact_mod_cast h.le
    have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
    calc _ ≤ ‖(P : ℂ) * (X - ζ * w)‖ + ‖(c : ℂ) * Q‖ := norm_add_le _ _
      _ = P * ‖(X : ℂ) - ζ * w‖ + c * Q := by
          rw [norm_mul, norm_mul, hQC, Complex.norm_natCast, Complex.norm_natCast]
      _ ≤ Q * ‖(X : ℂ) - ζ * w‖ + c * Q * (2 * ‖(X : ℂ) - ζ * w‖) := by
          have h2 : 1 ≤ 2 * ‖(X : ℂ) - ζ * w‖ := by linarith [h1.1]
          exact add_le_add (by gcongr) (le_mul_of_one_le_right (by positivity) h2)
      _ = (1 + 2 * c) * (Q * ‖(X : ℂ) - ζ * w‖) := by ring
      _ ≤ (b : ℝ) ^ κ * (Q * ‖(X : ℂ) - ζ * w‖) := by
          gcongr; exact hκ5.trans (mono (by linarith))
      _ = _ := by rw [norm_mul, hQC]
  · intro ζ hζ hne1
    obtain ⟨g1, g2⟩ := hgap ζ hζ
    obtain ⟨n1, n2⟩ := hnw ζ hζ
    have hXwC : ((X : ℂ) - w) ≠ 0 := by exact_mod_cast hXw
    have hd : ((p0 : ℂ) + ζ * Z * p1) / ((q0 : ℂ) + ζ * Z * q1) - α =
        ((c * w / (X - w) : ℝ) : ℂ) * (ζ - 1) / (X - ζ * w) := by
      have := hne ζ hζ
      rw [hNeq, hDeq, hαe]; push_cast
      field_simp
      ring
    have hXw' : 0 < X - w := by linarith
    have hq0 : 0 ≤ c * w / (X - w) := by positivity
    rw [hd, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0]
    have b1 : w / X ≤ c * w / (X - w) := by
      gcongr
      · exact le_mul_of_one_le_left hw0.le hcR
      · linarith
    have b2 : c * w / (X - w) ≤ 2 * c * w / X := by
      rw [div_le_div_iff₀ hXw' hX0]; nlinarith [mul_pos hw0 (by linarith : (0 : ℝ) < c)]
    have b3 : (b : ℝ) ^ (-(2 - δ) * x) = (b : ℝ) ^ (δ * x) / X / X := by
      rw [hXr, ← Real.rpow_sub hb0, ← Real.rpow_sub hb0]; congr 1; ring
    constructor
    · calc (b : ℝ) ^ (-(2 - δ) * x - κ) ≤ (b : ℝ) ^ (-(2 - δ) * x - κ1 - κ2 - 1) :=
            mono (by linarith)
        _ = (b : ℝ) ^ (δ * x - κ1) / X * (b : ℝ) ^ (-κ2) / (b * X) := by
            rw [Real.rpow_sub hb0 _ 1, Real.rpow_sub hb0 _ κ2, Real.rpow_sub hb0 _ κ1, b3,
              Real.rpow_one, Real.rpow_neg hb0.le, Real.rpow_sub hb0]
            field_simp
        _ ≤ w / X * ‖ζ - 1‖ / ‖(X : ℂ) - ζ * w‖ := by
            have n3 : ‖(X : ℂ) - ζ * w‖ ≤ b * X := n2.trans (by gcongr)
            have n4 := g2 hne1
            have n5 : 0 < ‖(X : ℂ) - ζ * w‖ := norm_pos_iff.2 (hne ζ hζ)
            gcongr
        _ ≤ _ := by gcongr
    · have b4 : ‖ζ - 1‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_; rw [g1, norm_one]; norm_num
      calc _ ≤ 2 * c * w / X * 2 / (X / 2) := by gcongr
        _ = 8 * c * (w / X / X) := by field_simp; ring
        _ ≤ (b : ℝ) ^ κ4 * ((b : ℝ) ^ (δ * x + κ1) / X / X) := by gcongr
        _ = (b : ℝ) ^ (κ4 + κ1 + -(2 - δ) * x) := by
            rw [Real.rpow_add hb0 (δ * x), Real.rpow_add hb0 (κ4 + κ1), Real.rpow_add hb0 κ4, b3]
            ring
        _ ≤ _ := mono (by linarith)

/-- **Degree one.** The rational number itself, with height exponent `u`. -/
theorem split_deg_one {b M : ℕ} (hb : 2 ≤ b) (hM0 : 0 < M) (L u : ℝ) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ x t P : ℕ, |(t : ℝ) - u * x| ≤ L → P.Coprime b → P ≤ M * b ^ t →
      ∃ Z D N g, Split b 1 u 0 κ x (startRat b M t P) (intMinpoly (startRat b M t P)) Z D N g := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM0
  obtain ⟨κ3, k30, hκ3⟩ := exists_rpow_ge hb1 (M : ℝ)
  refine ⟨κ3 + |L|, by positivity, fun x t P ht hcop hle => ?_⟩
  have mono : ∀ {r s : ℝ}, r ≤ s → (b : ℝ) ^ r ≤ (b : ℝ) ^ s := fun h =>
    Real.rpow_le_rpow_of_exponent_le hb1.le h
  have hL0 := abs_nonneg L
  have hbt : (b : ℝ) ^ (u * x - |L|) ≤ (b : ℝ) ^ t ∧ (b : ℝ) ^ t ≤ (b : ℝ) ^ (u * x + |L|) := by
    have := abs_le.1 ht
    have := le_abs_self L
    rw [← Real.rpow_natCast]
    exact ⟨mono (by linarith), mono (by linarith)⟩
  set α := startRat b M t P with hα
  have hαq : α = ((P / (M * b ^ t) : ℚ) : ℝ) := by rw [hα, startRat]; push_cast; rfl
  have hmin : minpoly ℚ α = X - C (P / (M * b ^ t) : ℚ) := by
    rw [hαq]; exact minpoly.eq_X_sub_C ℝ _
  have halg : IsAlgebraic ℚ α := by rw [hαq]; exact isAlgebraic_algebraMap (R := ℚ) (A := ℝ) _
  have hdeg : algDegree α = 1 := by rw [algDegree, hmin, natDegree_X_sub_C]
  let q0 : ℤ := M * b ^ t
  have eq0 : (q0 : ℝ) = M * (b : ℝ) ^ t := by simp [q0]
  have hrel : α * ((q0 : ℝ) + ((0 : ℤ) : ℝ) * 1) = ((P : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * 1 := by
    rw [eq0, hα, startRat]; push_cast; field_simp; ring
  have hnormD : ∀ ζ : ℂ, ‖(q0 : ℂ) + ζ * ((1 : ℝ) : ℂ) * (0 : ℤ)‖ = M * (b : ℝ) ^ t := by
    intro ζ
    have : (q0 : ℂ) = ((M * (b : ℝ) ^ t : ℝ) : ℂ) := by rw [← eq0]; simp
    rw [this, Int.cast_zero, mul_zero, add_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  suffices H : ∃ g, Split b 1 u 0 (κ3 + |L|) x α (intMinpoly α) (nthRootsFinset 1 (1 : ℂ))
      (fun ζ => (q0 : ℂ) + ζ * ((1 : ℝ) : ℂ) * (0 : ℤ))
      (fun ζ => ((P : ℤ) : ℂ) + ζ * ((1 : ℝ) : ℂ) * (0 : ℤ)) g from ⟨_, _, _, H⟩
  refine split_mobius hb1 one_pos (n := 1) (by simp) hrel halg hdeg (γ := M * 1) ?_
    (by omega) (by rw [mul_one]; exact hκ3.trans (mono (by linarith))) ?_ ?_ ?_ ?_
  · intro g hg
    refine dvd_of_local (E := t) (τ := 1) (b := b) one_pos ?_ (fun h' h1 h2 => ?_) (by norm_num)
    · have h1 := (C_dvd_iff_dvd_coeff _ _).1 hg 1
      rw [mobPoly_coeff_top one_pos, pow_one] at h1
      have h3 := Int.natAbs_dvd_natAbs.2 h1
      have : q0 = ((M * b ^ t : ℕ) : ℤ) := by simp [q0]
      rwa [this, Int.natAbs_natCast] at h3
    · have h1' := (C_dvd_iff_dvd_coeff _ _).1 hg 0
      rw [coeff_zero_eq_eval_zero] at h1'
      have h3 : g ∣ (P : ℤ) := by simpa [mobPoly] using h1'
      have h4 : h' ∣ P := h1.trans (Int.natAbs_dvd_natAbs.2 h3)
      rw [pow_one] at h2
      have := Nat.dvd_gcd h4 h2
      rwa [Nat.Coprime.gcd_eq_one hcop] at this
  · intro ζ _
    rw [hnormD, Nat.cast_one, div_one]
    exact (mono (by linarith)).trans (hbt.1.trans (le_mul_of_one_le_left (by positivity) hMR))
  · intro ζ _
    rw [hnormD, Nat.cast_one, div_one]
    calc _ ≤ (b : ℝ) ^ κ3 * (b : ℝ) ^ (u * x + |L|) := by gcongr; exact hbt.2
      _ = (b : ℝ) ^ (κ3 + (u * x + |L|)) := (Real.rpow_add hb0 _ _).symm
      _ ≤ _ := mono (by linarith)
  · intro ζ _
    rw [hnormD]
    have : ‖((P : ℤ) : ℂ) + ζ * ((1 : ℝ) : ℂ) * (0 : ℤ)‖ = P := by simp
    rw [this]
    have h1 : (1 : ℝ) ≤ (b : ℝ) ^ (κ3 + |L|) := Real.one_le_rpow hb1.le (by positivity)
    have h2 : (P : ℝ) ≤ M * (b : ℝ) ^ t := by exact_mod_cast hle
    exact h2.trans (le_mul_of_one_le_left (by positivity) h1)
  · intro ζ hζ hne
    exact absurd (by simpa using hζ) hne

end

end CantorMahlerKoksma
