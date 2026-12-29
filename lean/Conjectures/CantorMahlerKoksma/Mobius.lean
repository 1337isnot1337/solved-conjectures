import Conjectures.CantorMahlerKoksma.Split
import Conjectures.CantorMahlerKoksma.Radical
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Fractional linear images of a radical

For a real `Z` with `Z^k = n` and integers `p₀, p₁, q₀, q₁` the number
`α = (p₀ + p₁ Z)/(q₀ + q₁ Z)` has an explicit integer polynomial with an explicit splitting. We also
bound the content of such a polynomial.
-/

namespace CantorMahlerKoksma

open Polynomial

noncomputable section

theorem intMinpoly_dvd {α : ℝ} (hα : IsAlgebraic ℚ α) {P : ℤ[X]} (hP : aeval α P = 0) :
    intMinpoly α ∣ P := by
  obtain ⟨h1, h2, h3, h4⟩ := intMinpoly_spec hα
  refine (h1.dvd_iff_fraction_map_dvd_fraction_map ℚ).2 ?_
  have hd : (intMinpoly α).natDegree ≠ 0 := by rw [h3]; exact (algDegree_pos hα).ne'
  have h5 : minpoly ℚ α ∣ P.map (Int.castRingHom ℚ) := minpoly.dvd _ _ (by rwa [aeval_mapQ])
  have h6 := minpoly.eq_of_irreducible (irreducible_mapQ h2 hd) (by rwa [aeval_mapQ])
  rw [← h6] at h5
  exact (dvd_mul_right _ _).trans h5

/-- The integer polynomial attached to a fractional linear image of a `k`-th root of `n`. -/
def mobPoly (k : ℕ) (n p0 p1 q0 q1 : ℤ) : ℤ[X] :=
  (C q0 * X - C p0) ^ k - C n * (C p1 - C q1 * X) ^ k

theorem mobPoly_splits {k : ℕ} (hk : 0 < k) {n : ℤ} {Z : ℝ} (hZ : Z ^ k = n) (p0 p1 q0 q1 : ℤ) :
    (mobPoly k n p0 p1 q0 q1).map (Int.castRingHom ℂ) =
      ∏ ζ ∈ nthRootsFinset k (1 : ℂ), (C ((q0 : ℂ) + ζ * Z * q1) * X - C ((p0 : ℂ) + ζ * Z * p1)) := by
  refine Polynomial.funext fun z => ?_
  have h1 := (Complex.isPrimitiveRoot_exp k hk.ne').pow_sub_pow_eq_prod_sub_mul
    ((q0 : ℂ) * z - p0) (Z * (p1 - q1 * z)) hk
  rw [eval_prod, mobPoly]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, map_C, map_X, eval_sub,
    eval_pow, eval_mul, eval_C, eval_X]
  simp only [eq_intCast]
  have h2 : (Z : ℂ) ^ k = n := by exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) hZ
  rw [← h2, ← mul_pow, h1]
  exact Finset.prod_congr rfl fun ζ _ => by ring

theorem mobPoly_root {k : ℕ} {n : ℤ} {Z : ℝ} (hZ : Z ^ k = n) {p0 p1 q0 q1 : ℤ} {α : ℝ}
    (hα : α * (q0 + q1 * Z) = p0 + p1 * Z) : aeval α (mobPoly k n p0 p1 q0 q1) = 0 := by
  simp only [mobPoly, map_sub, map_pow, map_mul, aeval_X, aeval_C, algebraMap_int_eq]
  simp only [eq_intCast]
  rw [← hZ, ← mul_pow, sub_eq_zero]
  congr 1; linarith

/-- The degree of a fractional linear image of a radical. -/
theorem algDegree_mobius {k n : ℕ} (hirr : Irreducible (X ^ k - C (n : ℚ))) (hk : 0 < k) {Z : ℝ}
    (hZ : Z ^ k = n) {p0 p1 q0 q1 : ℤ} (hdet : p1 * q0 - p0 * q1 ≠ 0)
    (hq : (q0 : ℝ) + q1 * Z ≠ 0) {α : ℝ} (hα : α * (q0 + q1 * Z) = p0 + p1 * Z) :
    IsAlgebraic ℚ α ∧ algDegree α = k := by
  have hroot : aeval Z (X ^ k - C (n : ℚ)) = 0 := by simp [hZ]
  have hint : IsIntegral ℚ Z := ⟨_, monic_X_pow_sub_C (n : ℚ) hk.ne', hroot⟩
  have hmin : minpoly ℚ Z = X ^ k - C (n : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot (monic_X_pow_sub_C _ hk.ne')).symm
  have hq' : (p1 : ℝ) - q1 * α ≠ 0 := by
    intro h
    have : ((p1 * q0 - p0 * q1 : ℤ) : ℝ) = 0 := by
      push_cast; linear_combination (q0 + q1 * Z : ℝ) * h + q1 * hα
    exact hdet (by exact_mod_cast this)
  have intmem : ∀ (K : IntermediateField ℚ ℝ) (z : ℤ), (z : ℝ) ∈ K := fun K z => intCast_mem K z
  have h1 : IntermediateField.adjoin ℚ {α} = IntermediateField.adjoin ℚ {Z} := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      have hm := IntermediateField.mem_adjoin_simple_self ℚ Z
      rw [eq_div_of_mul_eq hq hα]
      exact div_mem (add_mem (intmem _ _) (mul_mem (intmem _ _) hm))
        (add_mem (intmem _ _) (mul_mem (intmem _ _) hm))
    · rw [IntermediateField.adjoin_simple_le_iff]
      have hm := IntermediateField.mem_adjoin_simple_self ℚ α
      have : Z = (q0 * α - p0) / (p1 - q1 * α) := by
        rw [eq_div_iff hq']; linarith
      rw [this]
      exact div_mem (sub_mem (mul_mem (intmem _ _) hm) (intmem _ _))
        (sub_mem (intmem _ _) (mul_mem (intmem _ _) hm))
  have halg : IsIntegral ℚ α := by
    have hf : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {Z}) :=
      IntermediateField.adjoin.finiteDimensional hint
    rw [← h1] at hf
    have h2 := IsIntegral.of_finite ℚ (IntermediateField.AdjoinSimple.gen ℚ α)
    exact h2.algebraMap (B := ℝ)
  refine ⟨halg.isAlgebraic, ?_⟩
  rw [algDegree, ← IntermediateField.adjoin.finrank halg, h1, IntermediateField.adjoin.finrank hint,
    hmin, natDegree_X_pow_sub_C]

/-- A divisibility criterion for bounded content: `g` divides `N b^E`, and the
common divisors of `g` and `b^τ` divide `a < 2^τ`. -/
theorem dvd_of_local {g N E b a τ : ℕ} (ha : 0 < a)
    (hg : g ∣ N * b ^ E) (hloc : ∀ h, h ∣ g → h ∣ b ^ τ → h ∣ a) (hτ : a < 2 ^ τ) :
    g ∣ N * a := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpe
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  by_cases hpb : p ∣ b
  · refine Dvd.dvd.mul_left ?_ _
    by_cases heτ : e ≤ τ
    · exact hloc _ hpe ((pow_dvd_pow p heτ).trans (pow_dvd_pow_of_dvd hpb τ))
    · exfalso
      have h1 := hloc (p ^ τ) ((pow_dvd_pow p (not_le.1 heτ).le).trans hpe)
        (pow_dvd_pow_of_dvd hpb τ)
      have h2 := Nat.le_of_dvd ha h1
      have h3 : 2 ^ τ ≤ p ^ τ := Nat.pow_le_pow_left hp.two_le τ
      omega
  · refine Dvd.dvd.mul_right ?_ _
    have h1 : (p ^ e).Coprime (b ^ E) :=
      Nat.Coprime.pow _ _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpb)
    exact h1.dvd_of_dvd_mul_right (hpe.trans hg)

/-- The explicit polynomial is an integer multiple of the primitive minimal polynomial. -/
theorem exists_content {k : ℕ} {P : ℤ[X]} {α : ℝ} (hα : IsAlgebraic ℚ α) (hdeg : algDegree α = k)
    (hP : aeval α P = 0) (hP0 : P ≠ 0) (hPd : P.natDegree ≤ k) :
    ∃ g : ℤ, g ≠ 0 ∧ C g * intMinpoly α = P := by
  obtain ⟨h1, h2, h3, h4⟩ := intMinpoly_spec hα
  obtain ⟨Q, hQ⟩ := intMinpoly_dvd hα hP
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ; exact hP0 hQ
  have h5 : Q.natDegree = 0 := by
    have := natDegree_mul h2.ne_zero hQ0
    rw [← hQ, h3, hdeg] at this; omega
  rw [eq_C_of_natDegree_eq_zero h5] at hQ hQ0
  exact ⟨Q.coeff 0, fun h => hQ0 (by rw [h, C_0]), by rw [hQ, mul_comm]⟩

theorem mobPoly_natDegree_le (k : ℕ) (n p0 p1 q0 q1 : ℤ) :
    (mobPoly k n p0 p1 q0 q1).natDegree ≤ k := by
  have h1 : ∀ r s : ℤ, (C r * X - C s).natDegree ≤ 1 := by
    intro r s
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))
  have h2 : (C p1 - C q1 * X).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_pow_le.trans ?_
    simpa using Nat.mul_le_mul_left k (h1 q0 p0)
  · refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
    simpa using Nat.mul_le_mul_left k h2

theorem mobPoly_coeff_top {k : ℕ} (hk : 0 < k) (n p0 p1 q0 : ℤ) :
    (mobPoly k n p0 p1 q0 0).coeff k = q0 ^ k := by
  have e : mobPoly k n p0 p1 q0 0 = (C q0 * X + C (-p0)) ^ k - C (n * p1 ^ k) := by
    rw [mobPoly, C_0, zero_mul, sub_zero, C_neg, ← sub_eq_add_neg, C_mul, C_pow]
  rw [e, coeff_sub, coeff_C, ite_eq_right hk.ne', sub_zero]
  have := coeff_pow_of_natDegree_le (p := C q0 * X + C (-p0)) (n := 1) (m := k) natDegree_linear_le
  rw [mul_one] at this
  rw [this, coeff_add, coeff_C_mul, coeff_X_one, coeff_C_succ, mul_one, add_zero]

/-- Homogeneous values of a multiple of `g` are divisible by `g`. -/
theorem dvd_homogeneous {k : ℕ} {g n p0 p1 q0 q1 : ℤ} (hg : C g ∣ mobPoly k n p0 p1 q0 q1) (P : ℤ)
    {Q : ℤ} (hQ : Q ≠ 0) : g ∣ (q0 * P - p0 * Q) ^ k - n * (p1 * Q - q1 * P) ^ k := by
  have hQ' : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ
  have key : (((q0 * P - p0 * Q) ^ k - n * (p1 * Q - q1 * P) ^ k : ℤ) : ℚ) =
      (Q : ℚ) ^ k * aeval ((P : ℚ) / Q) (mobPoly k n p0 p1 q0 q1) := by
    simp only [mobPoly, map_sub, map_pow, map_mul, aeval_X, aeval_C, algebraMap_int_eq]
    simp only [eq_intCast]
    push_cast
    rw [mul_sub, mul_left_comm, ← mul_pow, ← mul_pow]
    congr 2
    · field_simp
    · field_simp
  obtain ⟨R, hR⟩ := hg
  by_cases hg0 : g = 0
  · subst hg0
    rw [hR, C_0, zero_mul, map_zero, mul_zero] at key
    rw [show (q0 * P - p0 * Q) ^ k - n * (p1 * Q - q1 * P) ^ k = 0 by exact_mod_cast key]
  have hd : R.natDegree ≤ k := by
    rw [← natDegree_C_mul hg0, ← hR]; exact mobPoly_natDegree_le _ _ _ _ _ _
  refine ⟨∑ i ∈ Finset.range (k + 1), R.coeff i * (P ^ i * Q ^ (k - i)), ?_⟩
  have : (Q : ℚ) ^ k * aeval ((P : ℚ) / Q) R =
      ((∑ i ∈ Finset.range (k + 1), R.coeff i * (P ^ i * Q ^ (k - i)) : ℤ) : ℚ) := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : k = i + (k - i) := by simp at hi; omega
    rw [zsmul_eq_mul, div_pow]
    conv_lhs => rw [hi', pow_add]
    field_simp
  rw [hR, map_mul, aeval_C, mul_left_comm, this, algebraMap_int_eq, eq_intCast] at key
  exact_mod_cast key

/-- Splitting data for a fractional linear image of a radical, from size estimates. -/
theorem split_mobius {b : ℝ} (hb : 1 < b) {k n : ℕ} (hk : 0 < k) {Z : ℝ} (hZ : Z ^ k = n)
    {p0 p1 q0 q1 : ℤ} {α : ℝ} (hα : α * (q0 + q1 * Z) = p0 + p1 * Z) (halg : IsAlgebraic ℚ α)
    (hdeg : algDegree α = k) {A s κ x : ℝ} {γ : ℕ}
    (hcont : ∀ g : ℤ, C g ∣ mobPoly k n p0 p1 q0 q1 → g.natAbs ∣ γ) (hγ0 : γ ≠ 0)
    (hγ : (γ : ℝ) ≤ b ^ κ)
    (hD1 : ∀ ζ : ℂ, ζ ^ k = 1 → b ^ (A / k * x - κ) ≤ ‖(q0 : ℂ) + ζ * Z * q1‖)
    (hD2 : ∀ ζ : ℂ, ζ ^ k = 1 → ‖(q0 : ℂ) + ζ * Z * q1‖ ≤ b ^ (A / k * x + κ))
    (hN : ∀ ζ : ℂ, ζ ^ k = 1 → ‖(p0 : ℂ) + ζ * Z * p1‖ ≤ b ^ κ * ‖(q0 : ℂ) + ζ * Z * q1‖)
    (hsep : ∀ ζ : ℂ, ζ ^ k = 1 → ζ ≠ 1 →
      b ^ (-s * x - κ) ≤ ‖((p0 : ℂ) + ζ * Z * p1) / ((q0 : ℂ) + ζ * Z * q1) - α‖ ∧
      ‖((p0 : ℂ) + ζ * Z * p1) / ((q0 : ℂ) + ζ * Z * q1) - α‖ ≤ b ^ (-s * x + κ)) :
    ∃ g : ℤ, Split b k A s κ x α (intMinpoly α) (nthRootsFinset k (1 : ℂ))
      (fun ζ => (q0 : ℂ) + ζ * Z * q1) (fun ζ => (p0 : ℂ) + ζ * Z * p1) g := by
  have hZ' : Z ^ k = ((n : ℤ) : ℝ) := by rw [hZ]; simp
  have hmem : ∀ ζ : ℂ, ζ ∈ nthRootsFinset k (1 : ℂ) ↔ ζ ^ k = 1 := fun ζ => mem_nthRootsFinset hk 1
  have hDne : ∀ ζ : ℂ, ζ ^ k = 1 → (q0 : ℂ) + ζ * Z * q1 ≠ 0 := by
    intro ζ hζ h0
    have := hD1 ζ hζ
    rw [h0, norm_zero] at this
    exact absurd this (not_le.2 (by positivity))
  have hfac := mobPoly_splits hk hZ' p0 p1 q0 q1
  have hP0 : mobPoly k n p0 p1 q0 q1 ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hfac
    obtain ⟨ζ, hζ, h1⟩ := Finset.prod_eq_zero_iff.1 hfac.symm
    have e1 := congrArg (eval 1) h1
    have e0 := congrArg (eval 0) h1
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_zero] at e1 e0
    exact hDne ζ ((hmem ζ).1 hζ) (by linear_combination e1 - e0)
  obtain ⟨g, hg0, hg⟩ := exists_content halg hdeg (mobPoly_root hZ' hα) hP0
    (mobPoly_natDegree_le _ _ _ _ _ _)
  obtain ⟨h1, h2, h3, h4⟩ := intMinpoly_spec halg
  have h11 : (1 : ℂ) ^ k = 1 := one_pow k
  refine ⟨g, ?_, (hmem 1).2 h11, h2, h3.trans hdeg, h4, by rw [hg, hfac], hg0, ?_,
    fun ζ hζ => hD1 ζ ((hmem ζ).1 hζ), fun ζ hζ => hD2 ζ ((hmem ζ).1 hζ),
    fun ζ hζ => hN ζ ((hmem ζ).1 hζ), ?_, fun ζ hζ hne => (hsep ζ ((hmem ζ).1 hζ) hne).1,
    fun ζ hζ hne => (hsep ζ ((hmem ζ).1 hζ) hne).2⟩
  · exact (Complex.isPrimitiveRoot_exp k hk.ne').card_nthRootsFinset
  · refine le_trans ?_ hγ
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hγ0) (hcont g ⟨_, hg.symm⟩)
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast this
  · have h5 := hDne 1 h11
    rw [eq_div_iff h5]
    have := congrArg (fun r : ℝ => (r : ℂ)) hα
    push_cast at this
    linear_combination this

end

end CantorMahlerKoksma
