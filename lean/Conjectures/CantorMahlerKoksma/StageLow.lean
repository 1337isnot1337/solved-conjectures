import Conjectures.CantorMahlerKoksma.StageForm

/-!
# The lower-degree bound at the algebraic numbers of a stage
-/

namespace CantorMahlerKoksma

open Polynomial

noncomputable section

/-- Sizes of the integers in one stage. -/
theorem stage_sizes {b k a c M : ℕ} (hb : 2 ≤ b) (hk : 0 < k) {L u δ : ℝ} (hu : u ≤ 1 / 2)
    (hδ1 : δ ≤ 1) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ x y z t P : ℕ, StageData b k M L u δ x y z t P →
      ((M : ℝ) * c * ((1 + (b : ℝ) ^ z) * (b : ℝ) ^ y) ≤ (b : ℝ) ^ (x + κ) ∧
        (P : ℝ) ≤ (b : ℝ) ^ (x + κ) ∧ (M : ℝ) * (b : ℝ) ^ t ≤ (b : ℝ) ^ (x + κ) ∧
        (c : ℝ) * (M * (b : ℝ) ^ t) ≤ (b : ℝ) ^ (x + κ) ∧
        (1 + (b : ℝ) ^ z) * (b : ℝ) ^ y ≤ (b : ℝ) ^ (x + κ)) ∧
      (b : ℝ) ^ (δ * x - κ) ≤ ((b : ℝ) ^ y) ^ k ∧ ((b : ℝ) ^ y) ^ k ≤ (b : ℝ) ^ (x + κ) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have mono : ∀ {r s : ℝ}, r ≤ s → (b : ℝ) ^ r ≤ (b : ℝ) ^ s := fun h =>
    Real.rpow_le_rpow_of_exponent_le hb1.le h
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨κ1, k1, h1⟩ := size_BZ (a := a) hb hk δ L
  obtain ⟨κ2, k2, h2⟩ := exists_rpow_ge hb1 ((M : ℝ) * c)
  obtain ⟨κ3, k3, h3⟩ := exists_rpow_ge hb1 (M : ℝ)
  refine ⟨κ1 + κ2 + κ3 + |L| + k * |L|, by positivity, fun x y z t P h => ?_⟩
  have hL := abs_nonneg L
  have hkL : 0 ≤ k * |L| := by positivity
  have hx0 : (0 : ℝ) ≤ x := by positivity
  have hBY : (1 + (b : ℝ) ^ z) * (b : ℝ) ^ y ≤ (b : ℝ) ^ (x + κ1) := by
    refine le_trans (by gcongr; exact (rootZ_bounds (by omega) hk).1) ((h1 h).2.trans (mono ?_))
    have : δ * x ≤ 1 * x := by gcongr
    linarith
  have ht : (b : ℝ) ^ t ≤ (b : ℝ) ^ (x + |L|) := by
    rw [← Real.rpow_natCast]
    refine mono ?_
    have h5 := (abs_le.1 h.ht).2
    have : u * x ≤ 1 * x := by gcongr; linarith
    linarith [le_abs_self L]
  have hMt : (M : ℝ) * (b : ℝ) ^ t ≤ (b : ℝ) ^ (κ3 + (x + |L|)) := by
    rw [Real.rpow_add hb0]; gcongr
  have hy1 := abs_le.1 h.hy
  have e : ((b : ℝ) ^ y) ^ k = (b : ℝ) ^ (k * y : ℝ) := by
    rw [← pow_mul, ← Real.rpow_natCast]; push_cast; rw [mul_comm]
  have e2 : k * (δ / k * x) = δ * x := by field_simp
  have b1 := mul_le_mul_of_nonneg_left hy1.1 hkR.le
  have b2 := mul_le_mul_of_nonneg_left hy1.2 hkR.le
  rw [mul_sub, e2] at b1 b2
  have b3 : k * L ≤ k * |L| := by gcongr; exact le_abs_self L
  refine ⟨⟨?_, ?_, hMt.trans (mono (by linarith)), ?_, hBY.trans (mono (by linarith))⟩, ?_, ?_⟩
  · calc _ ≤ (b : ℝ) ^ κ2 * (b : ℝ) ^ (x + κ1) := by gcongr
      _ = (b : ℝ) ^ (κ2 + (x + κ1)) := (Real.rpow_add hb0 _ _).symm
      _ ≤ _ := mono (by linarith)
  · have : (P : ℝ) ≤ M * (b : ℝ) ^ t := by exact_mod_cast h.le
    exact this.trans (hMt.trans (mono (by linarith)))
  · calc _ = (M : ℝ) * c * (b : ℝ) ^ t := by ring
      _ ≤ (b : ℝ) ^ κ2 * (b : ℝ) ^ (x + |L|) := by gcongr
      _ = (b : ℝ) ^ (κ2 + (x + |L|)) := (Real.rpow_add hb0 _ _).symm
      _ ≤ _ := mono (by linarith)
  · rw [e]; exact mono (by linarith)
  · rw [e]
    refine mono ?_
    have : δ * x ≤ 1 * x := by gcongr
    linarith

theorem low_one {b k a c M m : ℕ} (hb : 2 ≤ b) (hm : 0 < m) (hmk : m < k) (ha : 0 < a)
    (hM0 : 0 < M) {L u δ : ℝ} (hu : u ≤ 1 / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (E : ℝ) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∃ x0 : ℕ, ∀ x y z t P : ℕ, x0 ≤ x → StageData b k M L u δ x y z t P →
      ∀ G : ℤ[X], G.natDegree = m → aeval (alphaOne b k a c M x y z t P) G ≠ 0 →
        (height G : ℝ) ≤ (b : ℝ) ^ (E * x) →
        (b : ℝ) ^ (-(3 * m ^ 2 + 6 * m : ℝ) * x - κ) ≤
          (height G : ℝ) ^ m * |aeval (alphaOne b k a c M x y z t P) G| := by
  have hk0 : 0 < k := by omega
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have mono : ∀ {r s : ℝ}, r ≤ s → (b : ℝ) ^ r ≤ (b : ℝ) ^ s := fun h =>
    Real.rpow_le_rpow_of_exponent_le hb1.le h
  obtain ⟨κ0, k0, hs⟩ := stage_sizes (a := a) (c := c) (M := M) hb hk0 (L := L) hu hδ1
  obtain ⟨κ, k1, x1, hx1⟩ := form_bound hb hm hmk ha hδ (κ0 := κ0 + 1) (by positivity) E
  obtain ⟨x2, hx2⟩ := slope_ge (ε := 1 / 2) (by norm_num) (L + κ0 + 1)
  refine ⟨κ, k1, max x1 x2, fun x y z t P hx h G hG hGα hH => ?_⟩
  obtain ⟨⟨s1, s2, s3, s4, s5⟩, s6, s7⟩ := hs x y z t P h
  have hL2 := hx2 x (by omega)
  have hx0 : (0 : ℝ) ≤ x := by positivity
  have h2 : (t : ℝ) ≤ x := by
    have := (abs_le.1 h.ht).2
    have : u * x ≤ 1 / 2 * x := by gcongr
    linarith
  have hκx : κ0 + 1 ≤ x := by
    have := (abs_nonneg _).trans h.hy
    linarith
  have hxt : t ≤ x := by exact_mod_cast h2
  have two : ∀ r : ℝ, 2 * (b : ℝ) ^ r ≤ (b : ℝ) ^ (r + 1) := fun r => by
    rw [Real.rpow_add hb0, Real.rpow_one, mul_comm]; gcongr
  have hXr : (b : ℝ) ^ x = (b : ℝ) ^ (x : ℝ) := (Real.rpow_natCast _ _).symm
  set M' : ℝ := (M : ℝ) * (b : ℝ) ^ t with hM'
  have hbx : (b : ℝ) ^ x = (b : ℝ) ^ (x - t) * (b : ℝ) ^ t := by rw [← pow_add]; congr 1; omega
  have hq0 : ((M * b ^ x : ℤ) : ℝ) = M * (b : ℝ) ^ x := by push_cast; rfl
  have hM0R : (0 : ℝ) < M := by exact_mod_cast hM0
  refine hx1 x y (by omega) ?_ ?_ (P * b ^ (x - t) - M * c * ((1 + b ^ z) * b ^ y))
    (M * c * ((1 + b ^ z) * b ^ y)) (M * b ^ x) 0 _ ?_ ?_ ?_ ?_ ?_ ?_ G hG hGα hH
  · push_cast; exact (mono (by linarith)).trans s6
  · push_cast; exact s7.trans (mono (by linarith))
  · push_cast
    have a1 : (P : ℝ) * (b : ℝ) ^ (x - t) ≤ (b : ℝ) ^ (x + κ0 + x) := by
      rw [Real.rpow_add hb0, ← hXr]
      exact mul_le_mul s2 (pow_le_pow_right₀ hb1.le (by omega)) (by positivity) (by positivity)
    calc _ ≤ |(P : ℝ) * (b : ℝ) ^ (x - t)| + |(M : ℝ) * c * ((1 + (b : ℝ) ^ z) * (b : ℝ) ^ y)| :=
          abs_sub _ _
      _ ≤ (b : ℝ) ^ (x + κ0 + x) + (b : ℝ) ^ (x + κ0 + x) := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          exact add_le_add a1 (s1.trans (mono (by linarith)))
      _ = 2 * (b : ℝ) ^ (x + κ0 + x) := by ring
      _ ≤ _ := (two _).trans (mono (by linarith))
  · push_cast
    rw [abs_of_nonneg (by positivity)]
    exact s1.trans (mono (by linarith))
  · rw [hq0, abs_of_nonneg (by positivity)]
    have : (M : ℝ) ≤ (b : ℝ) ^ (x + κ0) :=
      (le_mul_of_one_le_right hM0R.le (one_le_pow₀ hb1.le)).trans s3
    calc _ ≤ (b : ℝ) ^ (x + κ0) * (b : ℝ) ^ (x : ℝ) := by rw [hXr]; gcongr
      _ = (b : ℝ) ^ (x + κ0 + x) := (Real.rpow_add hb0 _ _).symm
      _ ≤ _ := mono (by linarith)
  · simp; positivity
  · rw [hq0, alphaOne, startRat, rootZ, hbx]
    push_cast; field_simp; ring
  · rw [hq0, Int.cast_zero, zero_mul, add_zero]; positivity

theorem low_two {b k a c M m : ℕ} (hb : 2 ≤ b) (hm : 0 < m) (hmk : m < k) (ha : 0 < a)
    (hM0 : 0 < M) {L u δ : ℝ} (hu : u ≤ 1 / 2) (hδ : 0 < δ) (hδ1 : δ < 1) (E : ℝ) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∃ x0 : ℕ, ∀ x y z t P : ℕ, x0 ≤ x → StageData b k M L u δ x y z t P →
      ∀ G : ℤ[X], G.natDegree = m → aeval (alphaTwo b k a c M x y z t P) G ≠ 0 →
        (height G : ℝ) ≤ (b : ℝ) ^ (E * x) →
        (b : ℝ) ^ (-(3 * m ^ 2 + 6 * m : ℝ) * x - κ) ≤
          (height G : ℝ) ^ m * |aeval (alphaTwo b k a c M x y z t P) G| := by
  have hk0 : 0 < k := by omega
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have mono : ∀ {r s : ℝ}, r ≤ s → (b : ℝ) ^ r ≤ (b : ℝ) ^ s := fun h =>
    Real.rpow_le_rpow_of_exponent_le hb1.le h
  obtain ⟨κ0, k0, hs⟩ := stage_sizes (a := a) (c := c) (M := M) hb hk0 (L := L) hu hδ1.le
  obtain ⟨κ3, k3, hsz⟩ := size_BZ (a := a) hb hk0 δ L
  obtain ⟨κ, k1, x1, hx1⟩ := form_bound hb hm hmk ha hδ (κ0 := 2 * κ0 + 1) (by positivity) E
  obtain ⟨x2, hx2⟩ := slope_ge (ε := 1) (by norm_num) κ0
  obtain ⟨x3, hx3⟩ := slope_ge (ε := 1 - δ) (by linarith) (κ3 + 1)
  refine ⟨κ, k1, max x1 (max x2 x3), fun x y z t P hx h G hG hGα hH => ?_⟩
  obtain ⟨⟨s1, s2, s3, s4, s5⟩, s6, s7⟩ := hs x y z t P h
  have hL2 := hx2 x (by omega)
  have hL3 := hx3 x (by omega)
  have hx0 : (0 : ℝ) ≤ x := by positivity
  have two : ∀ r : ℝ, 2 * (b : ℝ) ^ r ≤ (b : ℝ) ^ (r + 1) := fun r => by
    rw [Real.rpow_add hb0, Real.rpow_one, mul_comm]; gcongr
  have hXr : (b : ℝ) ^ x = (b : ℝ) ^ (x : ℝ) := (Real.rpow_natCast _ _).symm
  have hM0R : (0 : ℝ) < M := by exact_mod_cast hM0
  have hlt : (1 + (b : ℝ) ^ z) * rootZ b k a y < (b : ℝ) ^ x := by
    refine lt_of_le_of_lt (hsz h).2 ?_
    rw [hXr]; exact Real.rpow_lt_rpow_of_exponent_lt hb1 (by linarith)
  have hne : (b : ℝ) ^ x - (1 + (b : ℝ) ^ z) * rootZ b k a y ≠ 0 := by linarith
  rw [rootZ] at hne
  refine hx1 x y (by omega) ?_ ?_ (P * b ^ x + c * (M * b ^ t)) (-(P * ((1 + b ^ z) * b ^ y)))
    (M * b ^ t * b ^ x) (-(M * b ^ t * ((1 + b ^ z) * b ^ y))) _ ?_ ?_ ?_ ?_ ?_ ?_ G hG hGα hH
  · push_cast; exact (mono (by linarith)).trans s6
  · push_cast; exact s7.trans (mono (by linarith))
  · push_cast
    rw [abs_of_nonneg (by positivity)]
    calc _ ≤ (b : ℝ) ^ (x + κ0) * (b : ℝ) ^ (x : ℝ) + (b : ℝ) ^ (x + κ0) * (b : ℝ) ^ (x : ℝ) := by
          rw [hXr]
          have : (1 : ℝ) ≤ (b : ℝ) ^ (x : ℝ) := Real.one_le_rpow hb1.le hx0
          exact add_le_add (by gcongr) (s4.trans (le_mul_of_one_le_right (by positivity) this))
      _ = 2 * (b : ℝ) ^ (x + κ0 + x) := by rw [← Real.rpow_add hb0]; ring
      _ ≤ _ := (two _).trans (mono (by linarith))
  · push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
    calc _ ≤ (b : ℝ) ^ (x + κ0) * (b : ℝ) ^ (x + κ0) := by gcongr
      _ = (b : ℝ) ^ (x + κ0 + (x + κ0)) := (Real.rpow_add hb0 _ _).symm
      _ ≤ _ := mono (by linarith)
  · push_cast
    rw [abs_of_nonneg (by positivity)]
    calc _ ≤ (b : ℝ) ^ (x + κ0) * (b : ℝ) ^ (x : ℝ) := by rw [hXr]; gcongr
      _ = (b : ℝ) ^ (x + κ0 + x) := (Real.rpow_add hb0 _ _).symm
      _ ≤ _ := mono (by linarith)
  · push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
    calc _ ≤ (b : ℝ) ^ (x + κ0) * (b : ℝ) ^ (x + κ0) := by gcongr
      _ = (b : ℝ) ^ (x + κ0 + (x + κ0)) := (Real.rpow_add hb0 _ _).symm
      _ ≤ _ := mono (by linarith)
  · rw [alphaTwo, startRat, rootZ]
    push_cast
    generalize radical k a (((b : ℝ) ^ y) ^ k) = θ at hne ⊢
    generalize hW : (b : ℝ) ^ x - (1 + (b : ℝ) ^ z) * ((b : ℝ) ^ y * θ) = W at hne ⊢
    have e1 : (M : ℝ) * (b : ℝ) ^ t * (b : ℝ) ^ x +
        -((M : ℝ) * (b : ℝ) ^ t * ((1 + (b : ℝ) ^ z) * (b : ℝ) ^ y)) * θ =
        M * (b : ℝ) ^ t * W := by rw [← hW]; ring
    have e2 : (P : ℝ) * (b : ℝ) ^ x + c * (M * (b : ℝ) ^ t) +
        -((P : ℝ) * ((1 + (b : ℝ) ^ z) * (b : ℝ) ^ y)) * θ =
        P * W + c * (M * (b : ℝ) ^ t) := by rw [← hW]; ring
    rw [e1, e2]
    field_simp
  · push_cast
    have e : ∀ θ : ℝ, (M : ℝ) * (b : ℝ) ^ t * (b : ℝ) ^ x +
        -((M : ℝ) * (b : ℝ) ^ t * ((1 + (b : ℝ) ^ z) * (b : ℝ) ^ y)) * θ =
        M * (b : ℝ) ^ t * ((b : ℝ) ^ x - (1 + (b : ℝ) ^ z) * ((b : ℝ) ^ y * θ)) := fun θ => by ring
    rw [e]
    exact mul_ne_zero (by positivity) hne

end

end CantorMahlerKoksma
