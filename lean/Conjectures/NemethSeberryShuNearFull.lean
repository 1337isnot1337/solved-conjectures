import Conjectures.NemethSeberryShuAsymptoticReduction
import Conjectures.NemethSeberryShuSwapLipschitz

/-! A fixed interval of near-full row sums suitable for the finite rook bounds. -/

open Finset
open scoped Matrix

namespace NemethSeberryShu

/-- Integer row sums with density between `1-1/8192` and `1-1/16384`. -/
def nearFullRowSums (p : ℕ) : Finset ℕ :=
  Icc ((16382 * p + 16383) / 16384) (16383 * p / 16384)

theorem nearFullRowSums_lt {p k : ℕ} (hp : 0 < p) (hk : k ∈ nearFullRowSums p) :
    k < p := by
  simp only [nearFullRowSums, mem_Icc] at hk
  omega

theorem nearFullRowSums_card_lower {p : ℕ} (hp : 65536 ≤ p) :
    p ≤ 32768 * (nearFullRowSums p).card := by
  simp only [nearFullRowSums, Nat.card_Icc]
  omega

theorem nearFullRowDensity {p k : ℕ} (hp : 0 < p) (hk : k ∈ nearFullRowSums p) :
    (k : ℝ) / p ∈ Set.Icc (1 - 1 / 8192 : ℝ) (1 - 1 / 16384) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  simp only [nearFullRowSums, mem_Icc] at hk
  have h₁ : 16382 * p ≤ 16384 * k := by omega
  have h₂ : 16384 * k ≤ 16383 * p := by omega
  have h₁' : 16382 * (p : ℝ) ≤ 16384 * (k : ℝ) := by exact_mod_cast h₁
  have h₂' : 16384 * (k : ℝ) ≤ 16383 * (p : ℝ) := by exact_mod_cast h₂
  exact ⟨(le_div_iff₀ hp').2 (by linarith), (div_le_iff₀ hp').2 (by linarith)⟩

noncomputable section

variable {p : ℕ} [NeZero p]

private theorem nearFull_circulant_entry (S : Finset (ZMod p))
    (hS : S.card ∈ nearFullRowSums p) (i j : ZMod p) :
    |centeredCirculant S i j| =
      if j - i ∈ S then (S.card : ℝ)⁻¹ - (p : ℝ)⁻¹ else (p : ℝ)⁻¹ := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hr := nearFullRowDensity hp hS
  have hk : 0 < (S.card : ℝ) := by
    have h := (le_div_iff₀ hp').1 hr.1
    linarith
  have hkq : (S.card : ℝ) ≤ p := by exact_mod_cast (nearFullRowSums_lt hp hS).le
  simp only [centeredCirculant, normalizedCirculant, Matrix.sub_apply, Matrix.of_apply,
    binaryCirculant, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  split_ifs
  · rw [mul_one, abs_of_nonneg]
    exact sub_nonneg.mpr ((inv_le_inv₀ hp' hk).2 hkq)
  · rw [mul_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]

theorem nearFull_circulant_entry_bound (S : Finset (ZMod p))
    (hS : S.card ∈ nearFullRowSums p) (i j : ZMod p) :
    |centeredCirculant S i j| ≤ (p : ℝ)⁻¹ := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have h := (le_div_iff₀ hp').1 (nearFullRowDensity hp hS).1
  have hk : 0 < (S.card : ℝ) := by linarith
  rw [nearFull_circulant_entry S hS]
  split_ifs
  · have he : (S.card : ℝ)⁻¹ ≤ 2 * (p : ℝ)⁻¹ := by
      rw [← one_div, ← div_eq_mul_inv]
      exact (div_le_div_iff₀ hk hp').2 (by linarith)
    linarith
  · exact le_rfl

theorem nearFull_circulant_absolute_sums (S : Finset (ZMod p))
    (hS : S.card ∈ nearFullRowSums p) :
    (∀ i, (∑ j, |centeredCirculant S i j|) ≤ 1 / 4096) ∧
      (∀ j, (∑ i, |centeredCirculant S i j|) ≤ 1 / 4096) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have h := (nearFullRowDensity hp hS).1
  have hk : 0 < (S.card : ℝ) := by linarith [(le_div_iff₀ hp').1 h]
  let f (i : ZMod p) := if i ∈ S then (S.card : ℝ)⁻¹ - (p : ℝ)⁻¹ else (p : ℝ)⁻¹
  have hsum : (∑ i, f i) ≤ 1 / 4096 := by
    have hf (i : ZMod p) : f i = (if i ∈ S then (S.card : ℝ)⁻¹ - 2 * (p : ℝ)⁻¹ else 0) +
        (p : ℝ)⁻¹ := by
      by_cases hi : i ∈ S
      · simp [f, hi]
        ring
      · simp [f, hi]
    rw [sum_congr rfl fun i _ => hf i, sum_add_distrib, sum_ite_mem]
    simp only [univ_inter, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    have hk' : (S.card : ℝ) * ((S.card : ℝ)⁻¹ - 2 * (p : ℝ)⁻¹) +
        (p : ℝ) * (p : ℝ)⁻¹ = 2 * (1 - (S.card : ℝ) / p) := by
      field_simp
      ring
    rw [hk']
    linarith
  constructor
  · intro i
    simp_rw [nearFull_circulant_entry S hS]
    exact ((Equiv.sum_comp (Equiv.subRight i) f).trans_le hsum)
  · intro j
    simp_rw [nearFull_circulant_entry S hS]
    exact ((Equiv.sum_comp (Equiv.subLeft j) f).trans_le hsum)

/-- Centering a nonempty normalized circulant makes both sets of sums zero. -/
theorem centeredCirculant_sum_eq_zero (S : Finset (ZMod p)) (hS : S.Nonempty) :
    (∀ i, (∑ j, centeredCirculant S i j) = 0) ∧
      (∀ j, (∑ i, centeredCirculant S i j) = 0) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  obtain ⟨_, hrow, hcol⟩ := mem_doublyStochastic_iff_sum.mp
    (normalizedCirculant_doublyStochastic S hS)
  constructor
  · intro i
    simp only [centeredCirculant, Matrix.sub_apply, Matrix.of_apply, sum_sub_distrib,
      hrow, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_inv_cancel₀ hp, sub_self]
  · intro j
    simp only [centeredCirculant, Matrix.sub_apply, Matrix.of_apply, sum_sub_distrib,
      hcol, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_inv_cancel₀ hp, sub_self]

/-- Every support of a near-full row sum has the same useful spectral bound. -/
theorem nearFull_centeredFourier_bound (S : Finset (ZMod p))
    (hS : S.card ∈ nearFullRowSums p) (l : ZMod p) :
    ‖centeredFourier S l‖ ≤ 1 / 2 := by
  by_cases hl : l = 0
  · simp [centeredFourier, hl]
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hcard : S.card ≤ p := (nearFullRowSums_lt hp hS).le
  have h := (le_div_iff₀ hp').1 (nearFullRowDensity hp hS).1
  have hk : 0 < (S.card : ℝ) := by linarith
  have hcompl : supportFourier S l = -supportFourier Sᶜ l := by
    have hsum := sum_add_sum_compl S (fun i => (ZMod.stdAddChar (l * i) : ℂ))
    rw [standardCharacter_sum, ite_eq_right hl] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  have hnorm : ‖supportFourier Sᶜ l‖ ≤ (p : ℝ) - S.card := by
    unfold supportFourier
    apply (norm_sum_le _ _).trans
    simp [ZMod.stdAddChar_apply, card_compl, ZMod.card, Nat.cast_sub hcard]
  rw [centeredFourier, ite_eq_right hl, hcompl, norm_mul, norm_inv, Complex.norm_natCast, norm_neg]
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ hk).2 (hnorm.trans (by linarith))

private theorem nearFull_bias_admissible {ρ a : ℝ}
    (hρ : ρ ∈ Set.Icc (1 - 1 / 8192 : ℝ) (1 - 1 / 16384))
    (ha : a ∈ Set.Icc (1 / 262144 : ℝ) (1 / 131072))
    (i : ZMod p) : inclusionProbability ρ a i ∈ Set.Icc (0 : ℝ) 1 := by
  have hn : ‖ZMod.stdAddChar i‖ = 1 := by simp [ZMod.stdAddChar_apply]
  have h := abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hn)
  have ha0 : 0 ≤ 2 * a := by linarith [ha.1]
  have hL := mul_le_mul_of_nonneg_left h.1 ha0
  have hU := mul_le_mul_of_nonneg_left h.2 ha0
  unfold inclusionProbability
  exact ⟨by linarith [hρ.1, ha.2], by linarith [hρ.2, ha.2]⟩

private theorem nearFull_profile_gap :
    ∃ ε > (0 : ℝ), ∀ ρ ∈ Set.Icc (1 - 1 / 8192 : ℝ) (1 - 1 / 16384),
      ε ≤ permanentLogProfile ρ (1 / 131072) - permanentLogProfile ρ (1 / 262144) := by
  let a : ℝ := 1 / 262144
  let b : ℝ := 1 / 131072
  refine ⟨a ^ 2 * (b ^ 2 - a ^ 2), by norm_num [a, b], fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  have hρ1 : ρ ≤ 1 := by linarith [hρ.2]
  have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
  have ha : a ≤ a / ρ := (le_div_iff₀ hρ0).2 (by
    exact (mul_le_of_le_one_right (by positivity) hρ1))
  have ha' : a ^ 2 ≤ (a / ρ) ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
  have hb' : 0 < b / ρ := by positivity
  have hb : b / ρ < 1 := (div_lt_one₀ hρ0).2 (by dsimp [b]; linarith [hρ.1])
  have hb2 : (b / ρ) ^ 2 < 1 := by
    nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < 1 + b / ρ by linarith)]
  have hdiff : b ^ 2 - a ^ 2 ≤ (b / ρ) ^ 2 - (a / ρ) ^ 2 := by
    rw [show (b / ρ) ^ 2 = b ^ 2 / ρ ^ 2 from div_pow _ _ _,
      show (a / ρ) ^ 2 = a ^ 2 / ρ ^ 2 from div_pow _ _ _, ← sub_div]
    apply (le_div_iff₀ (by positivity : 0 < ρ ^ 2)).2
    exact mul_le_of_le_one_right (by norm_num [a, b]) hρ2
  have hdiff' : (a / ρ) ^ 2 ≤ (b / ρ) ^ 2 := by
    have hn : 0 ≤ b ^ 2 - a ^ 2 := by norm_num [a, b]
    linarith
  have hprod := mul_le_mul ha' hdiff (by norm_num [a, b] : 0 ≤ b ^ 2 - a ^ 2) (sq_nonneg _)
  have hcor := logModeCorrection_sub_lower (sq_nonneg (a / ρ)) hdiff' hb2
  change _ ≤ permanentLogProfile ρ b - permanentLogProfile ρ a
  unfold permanentLogProfile
  linarith

/-- Two determinant values have a fixed positive log gap in every near-full row. -/
theorem nearFull_logDeterminant_endpoints :
    ∃ ε > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      ∀ k ∈ nearFullRowSums q.val, ∃ S T : Finset (ZMod q.val),
        S.card = k ∧ T.card = k ∧ ε ≤ logDeterminantCorrection T - logDeterminantCorrection S := by
  obtain ⟨δ, hδ, hgap⟩ := nearFull_profile_gap
  obtain ⟨N, hN⟩ := uniform_logDeterminant_profile_of_admissible (δ / 4) (by positivity)
  refine ⟨δ / 2, by positivity, N, fun q hq k hk => ?_⟩
  have hρ := nearFullRowDensity q.property.pos hk
  have hρ0 : 0 < (k : ℝ) / q.val := by linarith [hρ.1]
  have hρ' : 1 / 3 ≤ (k : ℝ) / q.val := by linarith [hρ.1]
  have ha (a : ℝ) (ha : a ∈ Set.Icc (1 / 262144 : ℝ) (1 / 131072)) :
      a / ((k : ℝ) / q.val) ∈ Set.Icc 0 (1 / 4) := by
    exact ⟨div_nonneg (by linarith [ha.1]) hρ0.le,
      (div_le_iff₀ hρ0).2 (by linarith [hρ.1, ha.2])⟩
  have get (a : ℝ) (ham : a ∈ Set.Icc (1 / 262144 : ℝ) (1 / 131072)) :=
    hN q hq k (nearFullRowSums_lt q.property.pos hk).le hρ' a (ha a ham)
      (fun i => nearFull_bias_admissible hρ ham i)
  obtain ⟨S, hS, _, hSe⟩ := get (1 / 262144) (by constructor <;> norm_num)
  obtain ⟨T, hT, _, hTe⟩ := get (1 / 131072) (by constructor <;> norm_num)
  have hg := hgap ((k : ℝ) / q.val) hρ
  exact ⟨S, T, hS, hT, by linarith [(abs_le.mp hSe).2, (abs_le.mp hTe).1]⟩

end

end NemethSeberryShu
