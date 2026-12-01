import Conjectures.NemethSeberryShuProfile

/-! The exact logarithmic Gram determinant changes by order `1 / p` under one
support exchange in the dense, uniformly bounded Fourier regime. -/

open Finset

namespace NemethSeberryShu

noncomputable section

theorem logModeCorrection_lipschitz_weighted {x y : ℝ}
    (hx : x ∈ Set.Icc 0 (1 / 4)) (hy : y ∈ Set.Icc 0 (1 / 4)) :
    |logModeCorrection x - logModeCorrection y| ≤ 2 * max x y * |x - y| := by
  have ordered {u v : ℝ} (hu : u ∈ Set.Icc 0 (1 / 4))
      (hv : v ∈ Set.Icc 0 (1 / 4)) (huv : u ≤ v) :
      0 ≤ logModeCorrection v - logModeCorrection u ∧
        logModeCorrection v - logModeCorrection u ≤ 2 * v * (v - u) := by
    have hu' : 0 < 1 - u := by linarith [hu.2]
    have hv' : 0 < 1 - v := by linarith [hv.2]
    have h₁ := Real.log_le_sub_one_of_pos (div_pos hv' hu')
    have h₂ := Real.log_le_sub_one_of_pos (div_pos hu' hv')
    rw [Real.log_div hv'.ne' hu'.ne'] at h₁
    rw [Real.log_div hu'.ne' hv'.ne'] at h₂
    have h₁' : (1 - v) / (1 - u) - 1 ≤ u - v := by
      rw [div_sub_one hu'.ne', div_le_iff₀ hu']
      nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr huv)]
    have h₂' : (1 - u) / (1 - v) - 1 ≤ (v - u) + 2 * v * (v - u) := by
      rw [div_sub_one hv'.ne', div_le_iff₀ hv']
      have hprod := mul_nonneg (mul_nonneg hv.1 (sub_nonneg.mpr huv))
        (show 0 ≤ 1 - 2 * v by linarith [hv.2])
      nlinarith only [hprod]
    unfold logModeCorrection
    exact ⟨by linarith, by linarith⟩
  rcases le_total x y with h | h
  · obtain ⟨hpos, hle⟩ := ordered hx hy h
    simpa only [abs_sub_comm (logModeCorrection x), abs_sub_comm x,
      abs_of_nonneg hpos, abs_of_nonneg (sub_nonneg.mpr h), max_eq_right h] using hle
  · obtain ⟨hpos, hle⟩ := ordered hy hx h
    simpa only [abs_of_nonneg hpos, abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h] using hle

variable {p : ℕ} [NeZero p]

/-- Subtracting the quadratic term leaves exactly the sum of the scalar corrections. -/
theorem logDeterminantCorrection_eq_sum_mode {S : Finset (ZMod p)}
    (hS : S.Nonempty) (hgap : ∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) :
    logDeterminantCorrection S =
      ((p : ℝ) / S.card - 1 + ∑ l : ZMod p,
        logModeCorrection (‖centeredFourier S l‖ ^ 2)) / 2 := by
  have hpos (l : ZMod p) : 0 < 1 - ‖centeredFourier S l‖ ^ 2 := by
    nlinarith [norm_nonneg (centeredFourier S l), hgap l]
  unfold logDeterminantCorrection
  rw [centeredCirculant_det S hS, Real.log_prod (fun l _ => (hpos l).ne'),
    ← centeredFourier_parseval hS]
  simp only [logModeCorrection, sum_sub_distrib, sum_neg_distrib]
  ring

/-- On a fixed-cardinality slice, Parseval cancels the quadratic contribution
to the difference. The remaining dependence on the perturbation is weighted by
the squared moduli. -/
theorem logDeterminantCorrection_lipschitz_fourier {S T : Finset (ZMod p)}
    (hS : S.Nonempty) (hT : T.Nonempty) (hcard : S.card = T.card)
    (hSgap : ∀ l, ‖centeredFourier S l‖ ≤ 1 / 2)
    (hTgap : ∀ l, ‖centeredFourier T l‖ ≤ 1 / 2) {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ l, ‖centeredFourier S l - centeredFourier T l‖ ≤ δ) :
    |logDeterminantCorrection S - logDeterminantCorrection T| ≤
      2 * δ * ((p : ℝ) / S.card - 1) := by
  let x (l : ZMod p) := ‖centeredFourier S l‖ ^ 2
  let y (l : ZMod p) := ‖centeredFourier T l‖ ^ 2
  have hx (l : ZMod p) : x l ∈ Set.Icc 0 (1 / 4) := by
    refine ⟨sq_nonneg _, ?_⟩
    dsimp [x]
    nlinarith [norm_nonneg (centeredFourier S l), hSgap l]
  have hy (l : ZMod p) : y l ∈ Set.Icc 0 (1 / 4) := by
    refine ⟨sq_nonneg _, ?_⟩
    dsimp [y]
    nlinarith [norm_nonneg (centeredFourier T l), hTgap l]
  have hpoint (l : ZMod p) : |logModeCorrection (x l) - logModeCorrection (y l)| ≤
      2 * δ * (x l + y l) := by
    have hxy : |x l - y l| ≤ δ := by
      have hnonneg : 0 ≤ ‖centeredFourier S l‖ + ‖centeredFourier T l‖ := by positivity
      dsimp [x, y]
      rw [sq_sub_sq, abs_mul, abs_of_nonneg hnonneg]
      calc
        _ ≤ (‖centeredFourier S l‖ + ‖centeredFourier T l‖) * δ :=
          mul_le_mul_of_nonneg_left
            ((abs_norm_sub_norm_le _ _).trans (hclose l)) hnonneg
        _ ≤ δ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (show ‖centeredFourier S l‖ + ‖centeredFourier T l‖ ≤ 1 by
              linarith [hSgap l, hTgap l]) hδ
    have hmax : max (x l) (y l) ≤ x l + y l :=
      max_le (le_add_of_nonneg_right (hy l).1) (le_add_of_nonneg_left (hx l).1)
    calc
      _ ≤ 2 * max (x l) (y l) * |x l - y l| :=
        logModeCorrection_lipschitz_weighted (hx l) (hy l)
      _ ≤ 2 * max (x l) (y l) * δ :=
        mul_le_mul_of_nonneg_left hxy (by positivity)
      _ = (2 * δ) * max (x l) (y l) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmax (by positivity)
  have hsum : |∑ l, (logModeCorrection (x l) - logModeCorrection (y l))| ≤
      2 * δ * (∑ l, (x l + y l)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    exact sum_le_sum (fun l _ => hpoint l)
  rw [sum_add_distrib, show (∑ l, x l) = _ from centeredFourier_parseval hS,
    show (∑ l, y l) = _ from centeredFourier_parseval hT, ← hcard] at hsum
  rw [logDeterminantCorrection_eq_sum_mode hS hSgap,
    logDeterminantCorrection_eq_sum_mode hT hTgap, ← hcard]
  change |((p : ℝ) / S.card - 1 + ∑ l, logModeCorrection (x l)) / 2 -
    ((p : ℝ) / S.card - 1 + ∑ l, logModeCorrection (y l)) / 2| ≤ _
  rw [← sub_div, add_sub_add_left_eq_sub, ← sum_sub_distrib, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

omit [NeZero p] in
private theorem card_eq_of_exchange {S T : Finset (ZMod p)} {a b : ZMod p}
    (ha : a ∈ S) (hb : b ∈ T) (hexchange : S.erase a = T.erase b) : S.card = T.card := by
  have h := congrArg Finset.card hexchange
  rw [card_erase_of_mem ha, card_erase_of_mem hb] at h
  have hS := card_pos.mpr (⟨a, ha⟩ : S.Nonempty)
  have hT := card_pos.mpr (⟨b, hb⟩ : T.Nonempty)
  omega

/-- A single exchange changes each normalized centered Fourier coefficient by at most `2 / k`. -/
theorem centeredFourier_exchange_bound {S T : Finset (ZMod p)} {a b : ZMod p}
    (ha : a ∈ S) (hb : b ∈ T) (hexchange : S.erase a = T.erase b)
    (l : ZMod p) : ‖centeredFourier S l - centeredFourier T l‖ ≤ 2 / S.card := by
  have hcard := card_eq_of_exchange ha hb hexchange
  by_cases hl : l = 0
  · simp [centeredFourier, hl]; positivity
  rw [centeredFourier, centeredFourier, ite_eq_right hl, ite_eq_right hl, ← hcard, ← mul_sub]
  have hdiff : supportFourier S l - supportFourier T l =
      ZMod.stdAddChar (l * a) - ZMod.stdAddChar (l * b) := by
    unfold supportFourier
    rw [← sum_erase_add S _ ha, ← sum_erase_add T _ hb, hexchange]
    abel
  rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast, div_eq_mul_inv, mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ‖ZMod.stdAddChar (l * a)‖ + ‖ZMod.stdAddChar (l * b)‖ := norm_sub_le _ _
    _ = 2 := by simp [ZMod.stdAddChar_apply, one_add_one_eq_two]

/-- Adjacent equal-size supports with uniformly small Fourier modes have nearby
exact logarithmic Gram determinants. -/
theorem logDeterminantCorrection_exchange_bound {S T : Finset (ZMod p)} {a b : ZMod p}
    (ha : a ∈ S) (hb : b ∈ T) (hexchange : S.erase a = T.erase b)
    (hSgap : ∀ l, ‖centeredFourier S l‖ ≤ 1 / 2)
    (hTgap : ∀ l, ‖centeredFourier T l‖ ≤ 1 / 2) :
    |logDeterminantCorrection S - logDeterminantCorrection T| ≤
      (4 / S.card) * ((p : ℝ) / S.card - 1) := by
  have hS : S.Nonempty := ⟨a, ha⟩
  have hT : T.Nonempty := ⟨b, hb⟩
  have hcard := card_eq_of_exchange ha hb hexchange
  convert logDeterminantCorrection_lipschitz_fourier hS hT hcard hSgap hTgap
    (show (0 : ℝ) ≤ 2 / S.card by positivity)
    (centeredFourier_exchange_bound ha hb hexchange) using 1
  ring

/-- The dense-slice bound for one step of a support exchange path. -/
theorem logDeterminantCorrection_dense_exchange_bound {S T : Finset (ZMod p)} {a b : ZMod p}
    (ha : a ∈ S) (hb : b ∈ T) (hexchange : S.erase a = T.erase b)
    (hdense : (p : ℝ) ≤ 3 * S.card)
    (hSgap : ∀ l, ‖centeredFourier S l‖ ≤ 1 / 2)
    (hTgap : ∀ l, ‖centeredFourier T l‖ ≤ 1 / 2) :
    |logDeterminantCorrection S - logDeterminantCorrection T| ≤ 24 / (p : ℝ) := by
  have hScard : 0 < S.card := card_pos.mpr ⟨a, ha⟩
  have hk : (0 : ℝ) < S.card := by exact_mod_cast hScard
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hratio : (p : ℝ) / S.card - 1 ≤ 2 := by
    have hdiv := (div_le_iff₀ hk).2 hdense
    linarith
  calc
    _ ≤ (4 / S.card) * ((p : ℝ) / S.card - 1) :=
      logDeterminantCorrection_exchange_bound ha hb hexchange hSgap hTgap
    _ ≤ (4 / S.card) * 2 := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, show (4 : ℝ) * 2 = 8 by norm_num, div_le_div_iff₀ hk hp]
      linarith

end

end NemethSeberryShu
