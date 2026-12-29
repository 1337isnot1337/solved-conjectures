import Conjectures.CantorMahlerKoksma.Heights
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Polynomials with a known splitting

An irreducible integer polynomial with a known splitting over `ℂ`, a bounded integer factor and known
distances between its roots. We compute its height and its values near a root, and bound other
polynomials at that root by a resultant.
-/

namespace CantorMahlerKoksma

open Polynomial

noncomputable section

/-- Splitting data at scale `b^x`. The polynomial `g F` is the product of the linear forms
`D ζ T - N ζ`, the leading coefficients have size `b^(A x / k)`, and the root `α` of index `1` has
distance about `b^(-s x)` from the others. -/
structure Split (b : ℝ) (k : ℕ) (A s κ x α : ℝ) (F : ℤ[X]) (Z : Finset ℂ) (D N : ℂ → ℂ)
    (g : ℤ) : Prop where
  card : Z.card = k
  one_mem : (1 : ℂ) ∈ Z
  irr : Irreducible F
  deg : F.natDegree = k
  root : aeval α F = 0
  fac : (C g * F).map (Int.castRingHom ℂ) = ∏ ζ ∈ Z, (C (D ζ) * X - C (N ζ))
  g_ne : g ≠ 0
  g_le : |(g : ℝ)| ≤ b ^ κ
  D_ge : ∀ ζ ∈ Z, b ^ (A / k * x - κ) ≤ ‖D ζ‖
  D_le : ∀ ζ ∈ Z, ‖D ζ‖ ≤ b ^ (A / k * x + κ)
  N_le : ∀ ζ ∈ Z, ‖N ζ‖ ≤ b ^ κ * ‖D ζ‖
  alpha : (α : ℂ) = N 1 / D 1
  sep_ge : ∀ ζ ∈ Z, ζ ≠ 1 → b ^ (-s * x - κ) ≤ ‖N ζ / D ζ - α‖
  sep_le : ∀ ζ ∈ Z, ζ ≠ 1 → ‖N ζ / D ζ - α‖ ≤ b ^ (-s * x + κ)

variable {b : ℝ} {k : ℕ} {A s κ x α : ℝ} {F : ℤ[X]} {Z : Finset ℂ} {D N : ℂ → ℂ} {g : ℤ}

theorem one_le_abs_int {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ |(z : ℝ)| := by
  rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz

/-- A constant is a power of `b`. -/
theorem exists_rpow_ge (hb : 1 < b) (C : ℝ) : ∃ κ : ℝ, 0 ≤ κ ∧ C ≤ b ^ κ := by
  refine ⟨max 0 (Real.logb b (max C 1)), le_max_left _ _, (le_max_left C 1).trans ?_⟩
  rw [← Real.logb_le_iff_le_rpow hb (by positivity)]
  exact le_max_right _ _

namespace Split

theorem D_ne (hb : 1 < b) (h : Split b k A s κ x α F Z D N g) {ζ : ℂ} (hζ : ζ ∈ Z) : D ζ ≠ 0 := by
  intro h0
  have h1 := h.D_ge ζ hζ
  rw [h0, norm_zero] at h1
  exact absurd h1 (not_le.2 (by positivity))

theorem prod_D_le (hb : 1 < b) (h : Split b k A s κ x α F Z D N g) (hk : k ≠ 0) :
    ∏ ζ ∈ Z, ‖D ζ‖ ≤ b ^ (A * x + k * κ) := by
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) h.D_le).trans (le_of_eq ?_)
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [Finset.prod_const, h.card, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  congr 1; field_simp

theorem prod_D_ge (hb : 1 < b) (h : Split b k A s κ x α F Z D N g) (hk : k ≠ 0) :
    b ^ (A * x - k * κ) ≤ ∏ ζ ∈ Z, ‖D ζ‖ := by
  refine le_trans (le_of_eq ?_)
    (Finset.prod_le_prod₀ (fun _ _ => by positivity) h.D_ge)
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [Finset.prod_const, h.card, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  congr 1; field_simp

theorem mm_eq (hb : 1 < b) (h : Split b k A s κ x α F Z D N g) :
    |(g : ℝ)| * mm F = ∏ ζ ∈ Z, max ‖D ζ‖ ‖N ζ‖ := by
  have h1 : mm (C g * F) = |(g : ℝ)| * mm F := by
    rw [mm_mul, mm, map_C, mahlerMeasure_const]; simp
  rw [← h1, mm, h.fac, Finset.prod_eq_multiset_prod, prod_mahlerMeasure_eq_mahlerMeasure_prod,
    Multiset.map_map, Finset.prod_eq_multiset_prod]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun ζ hζ => ?_)
  have hD := h.D_ne hb (Finset.mem_def.2 hζ)
  simp only [Function.comp_apply]
  rw [sub_eq_add_neg, ← C_neg, mahlerMeasure_C_mul_X_add_C hD, norm_neg]

/-- The height of `F` has size `b^(A x)`. -/
theorem height_bounds (hb : 1 < b) (hk : k ≠ 0) (κ : ℝ) :
    ∃ κ' : ℝ, 0 ≤ κ' ∧ ∀ {A s x α F Z D N g}, Split b k A s κ x α F Z D N g →
      b ^ (A * x - κ') ≤ height F ∧ (height F : ℝ) ≤ b ^ (A * x + κ') := by
  have hb0 : 0 < b := by linarith
  obtain ⟨κ1, h0, h1⟩ := exists_rpow_ge hb (k + 1)
  obtain ⟨κ2, h0', h2⟩ := exists_rpow_ge hb (2 ^ k)
  refine ⟨κ1 + κ2 + (2 * k + 1) * |κ|, by positivity, ?_⟩
  intro A s x α F Z D N g h
  have hg := one_le_abs_int h.g_ne
  have hmm := h.mm_eq hb
  have hm1 := one_le_mm h.irr.ne_zero
  have u1 : ∏ ζ ∈ Z, max ‖D ζ‖ ‖N ζ‖ ≤ b ^ (A * x + 2 * k * |κ|) := by
    have : ∀ ζ ∈ Z, max ‖D ζ‖ ‖N ζ‖ ≤ b ^ |κ| * ‖D ζ‖ := by
      intro ζ hζ
      have h3 : 1 ≤ b ^ |κ| := Real.one_le_rpow hb.le (abs_nonneg _)
      refine max_le (le_mul_of_one_le_left (norm_nonneg _) h3) ((h.N_le ζ hζ).trans ?_)
      gcongr
      · exact hb.le
      · exact le_abs_self κ
    refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) this).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, h.card, ← Real.rpow_natCast,
      ← Real.rpow_mul hb0.le]
    refine (mul_le_mul_of_nonneg_left (h.prod_D_le hb hk) (by positivity)).trans ?_
    rw [← Real.rpow_add hb0]
    refine Real.rpow_le_rpow_of_exponent_le hb.le ?_
    nlinarith [le_abs_self κ, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have u2 : b ^ (A * x - k * |κ|) ≤ ∏ ζ ∈ Z, max ‖D ζ‖ ‖N ζ‖ := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hb.le ?_) ((h.prod_D_ge hb hk).trans
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => le_max_left _ _))
    nlinarith [le_abs_self κ, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have u3 : |(g : ℝ)| ≤ b ^ |κ| :=
    h.g_le.trans (Real.rpow_le_rpow_of_exponent_le hb.le (le_abs_self _))
  have l1 : mm F ≤ (k + 1) * height F := by simpa [h.deg] using mm_le F
  have l2 : (height F : ℝ) ≤ 2 ^ k * mm F := by simpa [h.deg] using height_le_mm F
  constructor
  · have e : b ^ (A * x - (κ1 + κ2 + (2 * k + 1) * |κ|)) * (b ^ κ1 * b ^ |κ|) ≤ height F *
        (b ^ κ1 * b ^ |κ|) := by
      calc _ = b ^ (A * x - κ2 - 2 * k * |κ|) := by
            rw [← Real.rpow_add hb0, ← Real.rpow_add hb0]; congr 1; ring
        _ ≤ b ^ (A * x - k * |κ|) := by
            refine Real.rpow_le_rpow_of_exponent_le hb.le ?_
            nlinarith [abs_nonneg κ, (Nat.cast_nonneg k : (0 : ℝ) ≤ k),
              mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (abs_nonneg κ)]
        _ ≤ |(g : ℝ)| * mm F := by rw [hmm]; exact u2
        _ ≤ b ^ |κ| * ((k + 1) * height F) := by gcongr
        _ ≤ b ^ |κ| * (b ^ κ1 * height F) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right e (by positivity)
  · calc (height F : ℝ) ≤ 2 ^ k * mm F := l2
      _ ≤ b ^ κ2 * (|(g : ℝ)| * mm F) := by
        gcongr; exact le_mul_of_one_le_left (by linarith) hg
      _ ≤ b ^ κ2 * b ^ (A * x + 2 * k * |κ|) := by rw [hmm]; gcongr
      _ = b ^ (κ2 + (A * x + 2 * k * |κ|)) := (Real.rpow_add hb0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hb.le (by linarith [abs_nonneg κ])

theorem aeval_ofReal (P : ℤ[X]) (y : ℝ) : aeval (y : ℂ) P = ((aeval y P : ℝ) : ℂ) := by
  simpa using (Polynomial.aeval_algebraMap_apply ℂ y P)

theorem aeval_eq (h : Split b k A s κ x α F Z D N g) (z : ℂ) :
    (g : ℂ) * aeval z F = ∏ ζ ∈ Z, (D ζ * z - N ζ) := by
  have h1 := congrArg (eval z) h.fac
  rw [eval_map, eval_prod] at h1
  have h2 : eval₂ (Int.castRingHom ℂ) z (C g * F) = (g : ℂ) * aeval z F := by
    rw [eval₂_mul, eval₂_C, aeval_def]; rfl
  rw [h2] at h1
  simpa using h1

/-- Other real roots are far from `α`. -/
theorem other_root (hb : 1 < b) (h : Split b k A s κ x α F Z D N g) {γ : ℝ} (hγ : aeval γ F = 0)
    (hne : γ ≠ α) : b ^ (-s * x - κ) ≤ |γ - α| := by
  have h1 := h.aeval_eq (γ : ℂ)
  rw [aeval_ofReal, hγ, Complex.ofReal_zero, mul_zero] at h1
  obtain ⟨ζ, hζ, h2⟩ := Finset.prod_eq_zero_iff.1 h1.symm
  have h3 : (γ : ℂ) = N ζ / D ζ := by
    rw [eq_div_iff (h.D_ne hb hζ), mul_comm]; exact sub_eq_zero.1 h2
  have h4 : ζ ≠ 1 := by
    rintro rfl
    exact hne (by exact_mod_cast h3.trans h.alpha.symm)
  have h5 := h.sep_ge ζ hζ h4
  rwa [← h3, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h5

/-- The value of `F` at a point much closer to `α` than the other roots. -/
theorem value_bounds (hb : 1 < b) (hk : k ≠ 0) (κ : ℝ) :
    ∃ κ' : ℝ, 0 ≤ κ' ∧ ∀ {A s x α F Z D N g}, Split b k A s κ x α F Z D N g → ∀ ξ : ℝ,
      |ξ - α| ≤ b ^ (-s * x - κ) / 2 →
      b ^ ((A - (k - 1) * s) * x - κ') * |ξ - α| ≤ |aeval ξ F| ∧
        |aeval ξ F| ≤ b ^ ((A - (k - 1) * s) * x + κ') * |ξ - α| := by
  have hb0 : 0 < b := by linarith
  obtain ⟨κ1, h0, h1⟩ := exists_rpow_ge hb 2
  refine ⟨(k - 1) * (|κ| + κ1) + k * |κ| + |κ|, ?_, ?_⟩
  · have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
    have := abs_nonneg κ
    have : 0 ≤ ((k : ℝ) - 1) := by linarith
    positivity
  intro A s x α F Z D N g h ξ hξ
  have hk1 : (((k - 1 : ℕ) : ℝ)) = k - 1 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hk)]; simp
  have hκ : κ ≤ |κ| := le_abs_self κ
  have hg := one_le_abs_int h.g_ne
  have e0 : |(g : ℝ)| * |aeval ξ F| = (∏ ζ ∈ Z, ‖D ζ‖) * ∏ ζ ∈ Z, ‖(ξ : ℂ) - N ζ / D ζ‖ := by
    have h2 := congrArg norm (h.aeval_eq (ξ : ℂ))
    rw [aeval_ofReal, norm_mul, norm_prod, Complex.norm_real, Complex.norm_intCast] at h2
    rw [← Real.norm_eq_abs (aeval ξ F), h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ζ hζ => ?_
    have := h.D_ne hb hζ
    rw [← norm_mul]; congr 1; field_simp
  have e1 : ∏ ζ ∈ Z, ‖(ξ : ℂ) - N ζ / D ζ‖ =
      |ξ - α| * ∏ ζ ∈ Z.erase 1, ‖(ξ : ℂ) - N ζ / D ζ‖ := by
    rw [← Finset.mul_prod_erase _ _ h.one_mem, ← h.alpha, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  have hc : (Z.erase 1).card = k - 1 := by rw [Finset.card_erase_of_mem h.one_mem, h.card]
  have hdist : ∀ ζ ∈ Z.erase 1, b ^ (-s * x - |κ| - κ1) ≤ ‖(ξ : ℂ) - N ζ / D ζ‖ ∧
      ‖(ξ : ℂ) - N ζ / D ζ‖ ≤ b ^ (-s * x + |κ| + κ1) := by
    intro ζ hζ
    obtain ⟨h2, h3⟩ := Finset.mem_erase.1 hζ
    have a1 := h.sep_ge ζ h3 h2
    have a2 := h.sep_le ζ h3 h2
    have a3 : ‖(ξ : ℂ) - α‖ = |ξ - α| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have a4 : (ξ : ℂ) - N ζ / D ζ = (ξ - α) - (N ζ / D ζ - α) := by ring
    have a5 : ‖(ξ : ℂ) - N ζ / D ζ‖ ≤ |ξ - α| + ‖N ζ / D ζ - α‖ := by
      rw [a4, ← a3]; exact norm_sub_le ((ξ : ℂ) - α) (N ζ / D ζ - α)
    have a6 : ‖N ζ / D ζ - α‖ - |ξ - α| ≤ ‖(ξ : ℂ) - N ζ / D ζ‖ := by
      rw [a4, ← a3, norm_sub_rev ((ξ : ℂ) - α)]
      exact norm_sub_norm_le _ _
    have a7 : b ^ (-s * x - κ) ≤ b ^ (-s * x + κ) := a1.trans a2
    constructor
    · refine le_trans ?_ ((by linarith : b ^ (-s * x - κ) / 2 ≤ _).trans a6)
      rw [le_div_iff₀ two_pos]
      calc b ^ (-s * x - |κ| - κ1) * 2 ≤ b ^ (-s * x - |κ| - κ1) * b ^ κ1 := by gcongr
        _ = b ^ (-s * x - |κ|) := by rw [← Real.rpow_add hb0]; congr 1; ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hb.le (by linarith)
    · calc _ ≤ 2 * b ^ (-s * x + κ) := by
            have : 0 < b ^ (-s * x + κ) := by positivity
            linarith
        _ ≤ b ^ κ1 * b ^ (-s * x + |κ|) := by
            gcongr
            exact hb.le
        _ = _ := by rw [← Real.rpow_add hb0]; congr 1; ring
  have p1 : ∏ ζ ∈ Z.erase 1, ‖(ξ : ℂ) - N ζ / D ζ‖ ≤ b ^ ((k - 1) * (-s * x + |κ| + κ1)) := by
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ζ hζ => (hdist ζ hζ).2).trans
      (le_of_eq ?_)
    rw [Finset.prod_const, hc, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le, hk1]
    congr 1; ring
  have p2 : b ^ ((k - 1) * (-s * x - |κ| - κ1)) ≤ ∏ ζ ∈ Z.erase 1, ‖(ξ : ℂ) - N ζ / D ζ‖ := by
    refine le_trans (le_of_eq ?_)
      (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun ζ hζ => (hdist ζ hζ).1)
    rw [Finset.prod_const, hc, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le, hk1]
    congr 1; ring
  have d1 := h.prod_D_le hb hk
  have d2 := h.prod_D_ge hb hk
  have hkκ : k * κ ≤ k * |κ| := mul_le_mul_of_nonneg_left hκ (Nat.cast_nonneg k)
  have g1 : |(g : ℝ)| ≤ b ^ |κ| := h.g_le.trans (Real.rpow_le_rpow_of_exponent_le hb.le hκ)
  have hd0 : 0 ≤ |ξ - α| := abs_nonneg _
  constructor
  · have : b ^ |κ| * (b ^ ((A - (k - 1) * s) * x - ((k - 1) * (|κ| + κ1) + k * |κ| + |κ|)) *
        |ξ - α|) ≤ b ^ |κ| * |aeval ξ F| := by
      calc _ = b ^ (A * x - k * |κ|) * (|ξ - α| * b ^ ((k - 1) * (-s * x - |κ| - κ1))) := by
            rw [← mul_assoc, mul_comm |ξ - α|, ← mul_assoc, ← Real.rpow_add hb0,
              ← Real.rpow_add hb0]
            congr 2; ring
        _ ≤ (∏ ζ ∈ Z, ‖D ζ‖) * (|ξ - α| * ∏ ζ ∈ Z.erase 1, ‖(ξ : ℂ) - N ζ / D ζ‖) := by
            gcongr
            exact (Real.rpow_le_rpow_of_exponent_le hb.le (by linarith)).trans d2
        _ = |(g : ℝ)| * |aeval ξ F| := by rw [e0, e1]
        _ ≤ _ := by gcongr
    exact le_of_mul_le_mul_left this (by positivity)
  · calc |aeval ξ F| ≤ |(g : ℝ)| * |aeval ξ F| := le_mul_of_one_le_left (abs_nonneg _) hg
      _ = (∏ ζ ∈ Z, ‖D ζ‖) * (|ξ - α| * ∏ ζ ∈ Z.erase 1, ‖(ξ : ℂ) - N ζ / D ζ‖) := by rw [e0, e1]
      _ ≤ b ^ (A * x + k * |κ|) * (|ξ - α| * b ^ ((k - 1) * (-s * x + |κ| + κ1))) := by
          gcongr
          exact d1.trans (Real.rpow_le_rpow_of_exponent_le hb.le (by linarith))
      _ = b ^ (A * x + k * |κ| + (k - 1) * (-s * x + |κ| + κ1)) * |ξ - α| := by
          rw [Real.rpow_add hb0 (A * x + k * |κ|)]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hb.le ?_) hd0
          nlinarith [abs_nonneg κ]

/-- **The resultant bound.** Another irreducible polynomial cannot be too small at `α`. -/
theorem resultant_bound (hb : 1 < b) (hk : k ≠ 0) (κ : ℝ) {m : ℕ} (hm : m ≠ 0) :
    ∃ κ' : ℝ, 0 ≤ κ' ∧ ∀ {A s x α F Z D N g}, Split b k A s κ x α F Z D N g → ∀ G : ℤ[X],
      Irreducible G → G.natDegree = m → G ≠ F → G ≠ -F →
      b ^ (-(m * A) * x - κ') ≤ (height G : ℝ) ^ (k - 1) * |aeval α G| := by
  have hb0 : 0 < b := by linarith
  obtain ⟨κ1, h0, h1⟩ := exists_rpow_ge hb (m + 1)
  refine ⟨m * (k * |κ|) + (k - 1 : ℕ) * (κ1 + m * |κ|), by positivity, ?_⟩
  intro A s x α F Z D N g h G hG hGm hGF hGF'
  have hinjQ := RingHom.injective_int (Int.castRingHom ℚ)
  have hinjC := RingHom.injective_int (Int.castRingHom ℂ)
  have hg0 : (C g : ℤ[X]) ≠ 0 := C_ne_zero.2 h.g_ne
  set F0 := C g * F with hF0
  have hdF0 : F0.natDegree = k := by rw [hF0, natDegree_C_mul h.g_ne, h.deg]
  -- the resultant is a nonzero integer
  have hR : resultant F0 G ≠ 0 := by
    intro h2
    have h3 : resultant (F0.map (Int.castRingHom ℚ)) (G.map (Int.castRingHom ℚ)) = 0 := by
      have := resultant_map_map F0 G F0.natDegree G.natDegree (Int.castRingHom ℚ)
      rw [h2, map_zero] at this
      rwa [natDegree_map_eq_of_injective hinjQ, natDegree_map_eq_of_injective hinjQ]
    refine resultant_ne_zero _ _ ?_ h3
    have hcop : IsCoprime (F.map (Int.castRingHom ℚ)) (G.map (Int.castRingHom ℚ)) := by
      refine (irreducible_mapQ h.irr (by rw [h.deg]; exact hk)).coprime_iff_not_dvd.2 fun hd => ?_
      have hd' : F ∣ G := ((h.irr.isPrimitive (by rw [h.deg]; exact hk)
        ).dvd_iff_fraction_map_dvd_fraction_map ℚ).2 hd
      obtain ⟨u, hu⟩ := h.irr.associated_of_dvd hG hd'
      obtain ⟨r, hr, hru⟩ := isUnit_iff.1 u.isUnit
      rcases Int.isUnit_iff.1 hr with rfl | rfl
      · exact hGF (by rw [← hu, ← hru]; simp)
      · exact hGF' (by rw [← hu, ← hru]; simp)
    rw [hF0, Polynomial.map_mul, map_C]
    refine (isCoprime_mul_unit_left_left (isUnit_C.2 ?_) _ _).2 hcop
    exact (show ((Int.castRingHom ℚ) g) ≠ 0 by simpa using h.g_ne).isUnit
  -- its value over the complex numbers
  have hval : ((resultant F0 G : ℤ) : ℂ) = ∏ ζ ∈ Z, (D ζ ^ m * aeval (N ζ / D ζ) G) := by
    have h2 := resultant_map_map F0 G F0.natDegree G.natDegree (Int.castRingHom ℂ)
    have h3 := resultant_eq_prod_eval (F0.map (Int.castRingHom ℂ)) (G.map (Int.castRingHom ℂ))
      G.natDegree natDegree_map_le (IsAlgClosed.splits _)
    rw [natDegree_map_eq_of_injective hinjC] at h3
    have h4 : (F0.map (Int.castRingHom ℂ)).roots = Z.val.map fun ζ => N ζ / D ζ := by
      rw [h.fac, roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun ζ hζ => ?_)]
      · rw [← Multiset.bind_singleton]
        refine Multiset.bind_congr fun ζ hζ => ?_
        rw [sub_eq_add_neg, ← C_neg, roots_C_mul_X_add_C _ (h.D_ne hb (Finset.mem_def.2 hζ))]
        congr 1; rw [mul_neg, neg_neg, div_eq_inv_mul]
      · intro h5
        have := congrArg (fun P => coeff P 1) h5
        simp at this
        exact h.D_ne hb hζ this
    have h5 : (F0.map (Int.castRingHom ℂ)).leadingCoeff = ∏ ζ ∈ Z, D ζ := by
      rw [h.fac, leadingCoeff_prod]
      refine Finset.prod_congr rfl fun ζ hζ => ?_
      rw [sub_eq_add_neg, ← C_neg, leadingCoeff_linear (h.D_ne hb hζ)]
    rw [h4, h5, Multiset.map_map] at h3
    have h6 : ((resultant F0 G : ℤ) : ℂ) = (Int.castRingHom ℂ) (resultant F0 G) := rfl
    rw [h6, ← h2, h3, hGm, Finset.prod_mul_distrib, Finset.prod_pow]
    congr 1
    rw [Finset.prod_eq_multiset_prod]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun ζ _ => ?_)
    simp only [Function.comp_apply, eval_map, aeval_def]
    rfl
  have h7 : 1 ≤ ∏ ζ ∈ Z, (‖D ζ‖ ^ m * ‖aeval (N ζ / D ζ) G‖) := by
    have h8 := congrArg norm hval
    rw [norm_prod, Complex.norm_intCast] at h8
    simp only [norm_mul, norm_pow] at h8
    rw [← h8]; exact one_le_abs_int hR
  rw [Finset.prod_mul_distrib, Finset.prod_pow,
    ← Finset.mul_prod_erase Z (fun ζ => ‖aeval (N ζ / D ζ) G‖) h.one_mem, ← h.alpha,
    aeval_ofReal, Complex.norm_real, Real.norm_eq_abs] at h7
  have hκ : κ ≤ |κ| := le_abs_self κ
  have h9 : ∏ ζ ∈ Z.erase 1, ‖aeval (N ζ / D ζ) G‖ ≤ (b ^ (κ1 + m * |κ|) * height G) ^ (k - 1) := by
    have hc : (Z.erase 1).card = k - 1 := by rw [Finset.card_erase_of_mem h.one_mem, h.card]
    rw [← hc, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ζ hζ => ?_
    have hζ' := (Finset.mem_erase.1 hζ).2
    have hz : ‖N ζ / D ζ‖ ≤ b ^ |κ| := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (h.D_ne hb hζ'))]
      refine (h.N_le ζ hζ').trans ?_
      gcongr
      exact hb.le
    refine (norm_aeval_le G hGm.le (Real.one_le_rpow hb.le (abs_nonneg κ)) hz).trans ?_
    rw [Real.rpow_add hb0, mul_comm (m : ℝ), Real.rpow_mul hb0.le, Real.rpow_natCast]
    gcongr
  have h10 : (∏ ζ ∈ Z, ‖D ζ‖) ^ m ≤ b ^ (m * A * x + m * (k * |κ|)) := by
    refine (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (h.prod_D_le hb hk) m).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    refine Real.rpow_le_rpow_of_exponent_le hb.le ?_
    have := mul_le_mul_of_nonneg_left hκ (by positivity : (0 : ℝ) ≤ m * k)
    nlinarith
  have h11 : 1 ≤ b ^ (m * A * x + m * (k * |κ|)) * (|aeval α G| *
      (b ^ (κ1 + m * |κ|) * height G) ^ (k - 1)) := by
    refine h7.trans ?_
    gcongr
  rw [mul_pow, ← Real.rpow_natCast (b ^ _), ← Real.rpow_mul hb0.le] at h11
  have h12 := mul_le_mul_of_nonneg_left h11 (by positivity : 0 ≤ b ^ (-(m * A) * x -
    (m * (k * |κ|) + (k - 1 : ℕ) * (κ1 + m * |κ|))))
  rw [mul_one] at h12
  refine h12.trans (le_of_eq ?_)
  calc _ = (b ^ (-(m * A) * x - (m * (k * |κ|) + (k - 1 : ℕ) * (κ1 + m * |κ|))) *
        b ^ (m * A * x + m * (k * |κ|)) * b ^ ((κ1 + m * |κ|) * (k - 1 : ℕ))) *
        ((height G : ℝ) ^ (k - 1) * |aeval α G|) := by ring
    _ = _ := by
      rw [← Real.rpow_add hb0, ← Real.rpow_add hb0]
      have : -(m * A) * x - (m * (k * |κ|) + (k - 1 : ℕ) * (κ1 + m * |κ|)) +
        (m * A * x + m * (k * |κ|)) + (κ1 + m * |κ|) * (k - 1 : ℕ) = 0 := by ring
      rw [this, Real.rpow_zero, one_mul]

end Split

end

end CantorMahlerKoksma
