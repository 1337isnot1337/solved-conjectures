import Conjectures.APNInverseDistance.Thm63
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # APN distance from the binary inverse: the explicit inequalities

* `ell_add_one_le_dist`: `d ≥ ℓ + 1` (the published Theorem 1.3, reproved from Theorem 6.3);
* `two_ell_le`: `2ℓ ≤ d + √(2Q + (6√Q + 20) d)`;
* `ell_add_two_le_dist_of_large`: `d ≥ ℓ + 2` for `n ≥ 11`;
* `dist_ge_asymptotic`: `d ≥ Q/3 - 9 Q^{3/4}`.
-/

set_option linter.unusedSectionVars false

namespace APNInverseDistance

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {n : ℕ}

/-- **Weil's bound for Kloosterman sums** (hypothesis, in the weak form used in `PROOF.md`):
`|∑_{z ≠ 0} χ(v z + 1/z)| ≤ 2√q + 1` for `v ≠ 0`.  The classical bound is `≤ 2√q`. -/
def KloostermanBound (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) : Prop :=
  ∀ v : F, v ≠ 0 → |(kloosterman n v : ℝ)| ≤ 2 * Real.sqrt (Fintype.card F) + 1

theorem Mmax_le (hK : KloostermanBound F n) (hone : (1 : F) ≠ 0) :
    (Mmax F n : ℝ) ≤ 2 * Real.sqrt (Fintype.card F) + 1 := by
  have hne : (univ.erase (0 : F)).Nonempty := ⟨1, mem_erase.mpr ⟨hone, mem_univ _⟩⟩
  obtain ⟨v, hv, hsup⟩ := exists_mem_eq_sup _ hne (fun v : F => (kloosterman n v).natAbs)
  unfold Mmax
  rw [hsup]
  have := hK v (mem_erase.mp hv).1
  rw [Nat.cast_natAbs]
  push_cast
  exact this

theorem ell_ge (_hcard : Fintype.card F = 2 ^ n) :
    ((Fintype.card F : ℝ) - 5 - Mmax F n) / 6 ≤ (ell F n : ℝ) := by
  have h : ((Fintype.card F : ℚ) - 5 - Mmax F n) / 6 ≤ (ell F n : ℚ) := Int.le_ceil _
  have := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at this
  exact this

theorem changed_pos {G : F → F} (hne : G ≠ fun x => x⁻¹) : 0 < (changed G).card := by
  rw [card_pos]
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  apply hne
  funext x
  by_contra hx
  have : x ∈ changed G := mem_changed.mpr hx
  rw [h] at this
  simp at this

/-- **Theorem 1.3** (Mihaila–Thornburgh), reproved: `d ≥ ℓ + 1`. -/
theorem ell_add_one_le_dist (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {G : F → F}
    (hG : IsAPN G) (hne : G ≠ fun x => x⁻¹) :
    ell F n + 1 ≤ (hammingDist G (fun x : F => x⁻¹) : ℤ) := by
  rw [hammingDist_eq_card_changed]
  obtain ⟨x, hx⟩ := card_pos.mp (changed_pos hne)
  have h1 := card_T_add_one_le hcard hn hG hx
  have h2 := ell_le_card_T hcard hn (mem_changed.mp hx)
  omega

/-- The explicit inequality `2ℓ ≤ d + √(2Q + (6√Q + 20) d)`. -/
theorem two_ell_le (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) (hW : WeilBound F n)
    {G : F → F} (hG : IsAPN G) (hne : G ≠ fun x => x⁻¹) :
    2 * (ell F n : ℝ) ≤ (hammingDist G (fun x : F => x⁻¹) : ℝ) +
      Real.sqrt (2 * Fintype.card F + (6 * Real.sqrt (Fintype.card F) + 20) *
        (hammingDist G (fun x : F => x⁻¹) : ℝ)) := by
  rw [hammingDist_eq_card_changed]
  have hd := changed_pos hne
  by_cases hl : ell F n ≤ 0
  · have : (ell F n : ℝ) ≤ 0 := by exact_mod_cast hl
    have := Real.sqrt_nonneg (2 * (Fintype.card F : ℝ) + (6 * Real.sqrt (Fintype.card F) + 20) *
      ((changed G).card : ℝ))
    have : (0 : ℝ) ≤ (changed G).card := by positivity
    linarith
  push Not at hl
  have hL : ∀ x ∈ changed G, (ell F n).toNat ≤ (T x (G x)).card := by
    intro x hx
    have := ell_le_card_T hcard hn (mem_changed.mp hx)
    omega
  have := main_inequality hcard hn hW hG (ell F n).toNat hL hd
  have he : ((ell F n).toNat : ℝ) = (ell F n : ℝ) := by
    have : ((ell F n).toNat : ℤ) = ell F n := Int.toNat_of_nonneg hl.le
    exact_mod_cast this
  rw [he] at this
  exact this

theorem sqrt_card_ge (hcard : Fintype.card F = 2 ^ n) (hn : 11 ≤ n) :
    (45 : ℝ) ≤ Real.sqrt (Fintype.card F) := by
  rw [hcard]
  have : (2025 : ℝ) ≤ (2 : ℝ) ^ n := by
    have : (2 : ℝ) ^ 11 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    norm_num at this ⊢; linarith
  rw [show (45 : ℝ) = Real.sqrt 2025 by
    rw [show (2025 : ℝ) = 45 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  push_cast
  exact Real.sqrt_le_sqrt this

/-- **Strict inequality for `n ≥ 11`**: `d ≥ ℓ + 2`. -/
theorem ell_add_two_le_dist_of_large (hcard : Fintype.card F = 2 ^ n) (hn : Odd n)
    (hn11 : 11 ≤ n) (hW : WeilBound F n) (hK : KloostermanBound F n) {G : F → F}
    (hG : IsAPN G) (hne : G ≠ fun x => x⁻¹) :
    ell F n + 2 ≤ (hammingDist G (fun x : F => x⁻¹) : ℤ) := by
  have h1 := ell_add_one_le_dist hcard hn hG hne
  by_contra hlt
  have heq : (hammingDist G (fun x : F => x⁻¹) : ℤ) = ell F n + 1 := by omega
  set d : ℝ := (hammingDist G (fun x : F => x⁻¹) : ℝ) with hd
  set u : ℝ := Real.sqrt (Fintype.card F) with hu
  have hu45 : 45 ≤ u := sqrt_card_ge hcard hn11
  have hQ : (Fintype.card F : ℝ) = u ^ 2 := by
    rw [hu, Real.sq_sqrt (by positivity)]
  have hone : (1 : F) ≠ 0 := one_ne_zero
  have hM := Mmax_le hK hone
  have hl := ell_ge (F := F) hcard
  have hdl : d = (ell F n : ℝ) + 1 := by rw [hd]; exact_mod_cast heq
  have h2 := two_ell_le hcard hn hW hG hne
  rw [← hd, ← hu] at h2
  rw [← hu] at hM
  -- `d ≥ (u² - 2u)/6`
  have hdlow : (u ^ 2 - 2 * u) / 6 ≤ d := by rw [hQ] at hl; linarith
  have hd2 : 2 ≤ d := by nlinarith
  -- `d - 2 ≤ √(2Q + (6u + 20) d)`
  have h3 : d - 2 ≤ Real.sqrt (2 * u ^ 2 + (6 * u + 20) * d) := by
    rw [← hQ]; linarith
  have h4 : (d - 2) ^ 2 ≤ 2 * u ^ 2 + (6 * u + 20) * d := by
    have h0 : 0 ≤ d - 2 := by linarith
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * u ^ 2 + (6 * u + 20) * d by positivity)
    nlinarith [pow_le_pow_left₀ h0 h3 2]
  have h5 : d ≤ 6 * u + 38 := by nlinarith
  nlinarith

theorem rpow_quarter_facts (Q : ℝ) (hQ : 0 ≤ Q) :
    (Q ^ ((1 : ℝ) / 4)) ^ 4 = Q ∧ (Q ^ ((1 : ℝ) / 4)) ^ 3 = Q ^ ((3 : ℝ) / 4) ∧
      (Q ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt Q := by
  set w := Q ^ ((1 : ℝ) / 4) with hw
  have hw0 : 0 ≤ w := Real.rpow_nonneg hQ _
  have h4 : w ^ 4 = Q := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hQ]; norm_num
  refine ⟨h4, ?_, ?_⟩
  · rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hQ]; norm_num
  · rw [← h4, show w ^ 4 = (w ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- **The asymptotic bound** `d ≥ Q/3 - 9 Q^{3/4}`, i.e. `d ≥ Q/3 - O(Q^{3/4})`. -/
theorem dist_ge_asymptotic (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) (hW : WeilBound F n)
    (hK : KloostermanBound F n) {G : F → F} (hG : IsAPN G) (hne : G ≠ fun x => x⁻¹) :
    (Fintype.card F : ℝ) / 3 - 9 * (Fintype.card F : ℝ) ^ ((3 : ℝ) / 4) ≤
      (hammingDist G (fun x : F => x⁻¹) : ℝ) := by
  set Q : ℝ := (Fintype.card F : ℝ) with hQdef
  set d : ℝ := (hammingDist G (fun x : F => x⁻¹) : ℝ) with hd
  have hQ0 : 0 ≤ Q := by positivity
  obtain ⟨h4, h3, h2⟩ := rpow_quarter_facts Q hQ0
  set w := Q ^ ((1 : ℝ) / 4) with hw
  have hw0 : 0 ≤ w := Real.rpow_nonneg hQ0 _
  have hQ1 : 1 ≤ Q := by
    rw [hQdef]; exact_mod_cast Fintype.card_pos
  have hw1 : 1 ≤ w := by
    by_contra h; push Not at h
    have : w ^ 4 < 1 := pow_lt_one₀ hw0 h (by norm_num)
    linarith
  have hone : (1 : F) ≠ 0 := one_ne_zero
  have hM := Mmax_le hK hone
  have hl := ell_ge (F := F) hcard
  have h2l := two_ell_le hcard hn hW hG hne
  rw [← hQdef, ← hd] at h2l
  rw [← hQdef] at hM hl
  rw [← h2] at h2l hM
  rw [← h3]
  have hdQ : d ≤ Q := by
    rw [hd, hQdef, hammingDist_eq_card_changed]
    exact_mod_cast card_le_univ _
  have hd0 : 0 ≤ d := by positivity
  -- bound the square root by `6 w³`
  have hs : Real.sqrt (2 * Q + (6 * w ^ 2 + 20) * d) ≤ 6 * w ^ 3 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (6 * w ^ 2 + 20) * d ≤ (6 * w ^ 2 + 20) * Q :=
      mul_le_mul_of_nonneg_left hdQ (by positivity)
    rw [← h4] at this ⊢
    nlinarith [pow_le_pow_right₀ hw1 (show 4 ≤ 6 by norm_num)]
  have hw3 : w ^ 2 ≤ w ^ 3 := pow_le_pow_right₀ hw1 (by norm_num)
  have hw3' : 1 ≤ w ^ 3 := one_le_pow₀ hw1
  nlinarith

end APNInverseDistance
