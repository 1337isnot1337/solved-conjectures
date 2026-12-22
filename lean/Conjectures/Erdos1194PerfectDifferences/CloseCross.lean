import Conjectures.Erdos1194PerfectDifferences.SameLevelEnd

/-!
# Erdős #1194: exact separation between two close levels

For levels `l < k` with `100 (k - l + 1) ≤ l` (and `l ≥ k₀`), no difference of two endpoints
of distinct level-`k` rows equals a difference of two level-`l` endpoints, whatever the free
digits of the two levels.  The levels share two tests; equal signs inside the pairs are
excluded by the tags (a `1` and the base-`q` digits of `k - B_i`), opposite signs by size.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Erdos1194PerfectDifferences

/-! ## Schedule: close levels share two tests -/

theorem blkOf_le_of_le {l k : ℕ} (hl : B0 ≤ l) (h : l ≤ k) : blkOf l ≤ blkOf k := by
  by_contra h'
  push Not at h'
  have a := Bk_blkOf_le hl
  have b := lt_Bk_blkOf_succ k
  have c := Bk_mono (show blkOf k + 1 ≤ blkOf l by omega)
  omega

theorem blkOf_close {l k : ℕ} (hl : B0 ≤ l) (h : l ≤ k) (hc : 100 * (k - l + 1) ≤ l) :
    blkOf k ≤ blkOf l + 1 := by
  by_contra h'
  push Not at h'
  have a := Bk_blkOf_le (le_trans hl h)
  have b := lt_Bk_blkOf_succ l
  have c := Bk_mono (show blkOf l + 2 ≤ blkOf k by omega)
  have d : Bk (blkOf l + 2) = Bk (blkOf l + 1) + Bk (blkOf l + 1) / 100 := Bk_succ _
  omega

theorem act_shared {l k : ℕ} (hl : k0s ≤ l) (h : l ≤ k) (hc : 100 * (k - l + 1) ≤ l) {L : ℕ}
    (hL3 : L < 3) (hL : L ≠ blkOf k % 3) : act k L = act l L := by
  have hB := B0_le_of_k0s hl
  have a := blkOf_le_of_le hB h
  have b := blkOf_close hB h hc
  have c := two_le_blkOf hl
  unfold act
  omega

/-- Two letters whose active tests are shared by the two levels. -/
theorem two_shared {l k : ℕ} (hl : k0s ≤ l) (h : l ≤ k) (hc : 100 * (k - l + 1) ≤ l) :
    ∃ L L', L < 3 ∧ L' < 3 ∧ L ≠ L' ∧ act k L = act l L ∧ act k L' = act l L' := by
  have := Nat.mod_lt (blkOf k) (show 0 < 3 by norm_num)
  have h0 := act_shared hl h hc (L := 0) (by norm_num)
  have h1 := act_shared hl h hc (L := 1) (by norm_num)
  have h2 := act_shared hl h hc (L := 2) (by norm_num)
  rcases (show blkOf k % 3 = 0 ∨ blkOf k % 3 = 1 ∨ blkOf k % 3 = 2 by omega) with e | e | e
  · exact ⟨1, 2, by norm_num, by norm_num, by norm_num, h1 (by omega), h2 (by omega)⟩
  · exact ⟨0, 2, by norm_num, by norm_num, by norm_num, h0 (by omega), h2 (by omega)⟩
  · exact ⟨0, 1, by norm_num, by norm_num, by norm_num, h0 (by omega), h1 (by omega)⟩

/-! ## Algebra with two tags -/

theorem alg_EE2 {R : Type*} [CommRing R] (b2 b3 b4 t u σ τ : R) (hσ : σ ^ 2 = 1)
    (hτ : τ ^ 2 = 1)
    (h : (σ * (b2 + b3 - b4) + t) ^ 2 + (τ * b4 + u) ^ 2 =
      (σ * b2 + t) ^ 2 + (τ * b3 + u) ^ 2) :
    (b3 - b4) * ((2 * b2 - 2 * b4) + 2 * σ * t - 2 * τ * u) = 0 := by
  linear_combination h - (2 * b2 * (b3 - b4) + (b3 - b4) ^ 2) * hσ +
    (b3 - b4) * (b3 + b4) * hτ

section Tags

variable {q : ℕ} [hqp : Fact q.Prime]

theorem tag_coord2 (i k l : ℕ) (y z : ℕ → ZMod q) (P : (ZMod q)[X]) (a b : ℤ) (j : ℕ)
    (hj : tR i + 1 + j < tM i) :
    (bas q i).equivFun (ell i P + (a : Fld q i) * tg i k y + (b : Fld q i) * tg i l z)
      ⟨tR i + 1 + j, hj⟩ = (a : ZMod q) * (((k - Bk i) / q ^ j % q : ℕ) : ZMod q) +
        (b : ZMod q) * (((l - Bk i) / q ^ j % q : ℕ) : ZMod q) := by
  rw [← zsmul_eq_mul, ← zsmul_eq_mul, map_add, map_add, map_zsmul, map_zsmul]
  unfold ell tg
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply]
  have h1 : ¬ tR i + 1 + j < tR i := by omega
  have h2 : tR i + 1 + j ≠ tR i := by omega
  have h3 : tR i + 1 + j - tR i - 1 = j := by omega
  simp [vinPHom, vinP, vinS, h1, h2, h3, zsmul_eq_mul]

theorem tag_coord2_zero (i k l : ℕ) (y z : ℕ → ZMod q) (P : (ZMod q)[X]) (a b : ℤ) :
    (bas q i).equivFun (ell i P + (a : Fld q i) * tg i k y + (b : Fld q i) * tg i l z)
      ⟨tR i, by have := tR_lt_tM i; omega⟩ = (a : ZMod q) + (b : ZMod q) := by
  rw [← zsmul_eq_mul, ← zsmul_eq_mul, map_add, map_add, map_zsmul, map_zsmul]
  unfold ell tg
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply]
  simp [vinPHom, vinP, vinS, zsmul_eq_mul]

variable (hq : 2 ^ Gq ≤ q)
include hq

theorem sub_lt_q_pow (i k : ℕ) (hk3 : k < Bk (i + 3)) : k - Bk i < q ^ (tH i - 1) := by
  have h1 : Bk (i + 3) < 2 ^ (Nat.log 2 (Bk (i + 3)) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hq2 : 2 ≤ q := by have := q_ge hq 1 (by rw [Gq_def]; norm_num); simpa using this
  have h2 : 2 ^ (Nat.log 2 (Bk (i + 3)) + 1) ≤ q ^ (Nat.log 2 (Bk (i + 3)) + 1) :=
    Nat.pow_le_pow_left hq2 _
  have h3 : tH i - 1 = Nat.log 2 (Bk (i + 3)) + 1 := by unfold tH; omega
  rw [h3]; omega

/-- Two tags of a test at different levels, or with different signs, do not cancel. -/
theorem tag2_ne_zero (i k l : ℕ) (hk : Bk i ≤ k) (hl : Bk i ≤ l) (hk3 : k < Bk (i + 3))
    (hl3 : l < Bk (i + 3)) (P : (ZMod q)[X]) (y z : ℕ → ZMod q) {σ τ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (hne : ¬ (k = l ∧ σ = τ)) :
    ell i P + ((2 * σ : ℤ) : Fld q i) * tg i k y + ((-(2 * τ) : ℤ) : Fld q i) * tg i l z ≠ 0 := by
  have hodd := q_odd hq
  have h2 := two_ne_zero_of_odd (q := q) hodd
  intro h0
  have c0 := tag_coord2_zero i k l y z P (2 * σ) (-(2 * τ))
  rw [h0, map_zero, Pi.zero_apply] at c0
  have hst : σ = τ := by
    by_contra hst
    have h4 : (4 : ZMod q) ≠ 0 := by
      have : (4 : ZMod q) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
    · exact hst rfl
    · apply h4; have := c0.symm; push_cast at this; linear_combination this
    · apply h4; have := c0.symm; push_cast at this; linear_combination -this
    · exact hst rfl
  have hkl : k ≠ l := fun e => hne ⟨e, hst⟩
  subst hst
  apply hkl
  have hq0 : 0 < q := q_pos hq
  have hdig : ∀ j < tH i - 1, (k - Bk i) / q ^ j % q = (l - Bk i) / q ^ j % q := by
    intro j hj
    have hj' : tR i + 1 + j < tM i := by unfold tM; omega
    have c := tag_coord2 i k l y z P (2 * σ) (-(2 * σ)) j hj'
    rw [h0, map_zero, Pi.zero_apply] at c
    have hs : (2 * σ : ZMod q) ≠ 0 := by
      rcases hσ with rfl | rfl
      · simpa using h2
      · simpa using h2
    have : ((2 * σ : ℤ) : ZMod q) * ((((k - Bk i) / q ^ j % q : ℕ) : ZMod q) -
        (((l - Bk i) / q ^ j % q : ℕ) : ZMod q)) = 0 := by
      push_cast at c ⊢; linear_combination -c
    rcases mul_eq_zero.mp this with e | e
    · push_cast at e; exact absurd e hs
    · have e' := sub_eq_zero.mp e
      rw [ZMod.natCast_eq_natCast_iff'] at e'
      rwa [Nat.mod_mod, Nat.mod_mod] at e'
  have ek := sub_lt_q_pow hq i k hk3
  have el := sub_lt_q_pow hq i l hl3
  have rk : k - Bk i = ∑ j ∈ range (tH i - 1), (k - Bk i) / q ^ j % q * q ^ j := by
    rw [sum_digits_eq_mod, Nat.mod_eq_of_lt ek]
  have rl : l - Bk i = ∑ j ∈ range (tH i - 1), (l - Bk i) / q ^ j % q * q ^ j := by
    rw [sum_digits_eq_mod, Nat.mod_eq_of_lt el]
  have : k - Bk i = l - Bk i := by
    rw [rk, rl]; exact sum_congr rfl fun j hj => by rw [hdig j (mem_range.mp hj)]
  omega

/-- One shared test, equal signs within each pair, two levels. -/
theorem proj_EE2 (i k l : ℕ) (hk : Bk i ≤ k) (hl : Bk i ≤ l) (hk3 : k < Bk (i + 3))
    (hl3 : l < Bk (i + 3)) (y z : ℕ → ZMod q) {σ τ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hτ : τ = 1 ∨ τ = -1) (hne : ¬ (k = l ∧ σ = τ)) (U₁ U₂ U₃ U₄ : (ZMod q)[X])
    (hU : U₁ - U₂ = U₃ - U₄)
    (hsq : sv q i k y (σ • U₁) ^ 2 + sv q i l z (τ • U₄) ^ 2 =
      sv q i k y (σ • U₂) ^ 2 + sv q i l z (τ • U₃) ^ 2) :
    proj q i (U₁ - U₂) = 0 := by
  simp only [sv_eq, ell_zsmul] at hsq
  have hB : ell i U₁ = ell i U₂ + ell i U₃ - ell i U₄ := by
    have := congrArg (ell i) hU
    simp only [map_sub] at this
    linear_combination this
  rw [hB] at hsq
  have := alg_EE2 (ell i U₂) (ell i U₃) (ell i U₄) (tg i k y) (tg i l z) (σ : Fld q i)
    (τ : Fld q i) (sign_sq hσ _) (sign_sq hτ _) hsq
  rcases mul_eq_zero.mp this with h | h
  · apply proj_eq_zero_of_ell; rw [map_sub, hB]; linear_combination h
  · exfalso
    apply tag2_ne_zero hq i k l hk hl hk3 hl3 (U₁ + U₂ - U₃ - U₄) y z hσ hτ hne
    simp only [map_sub, map_add, hB]; push_cast; linear_combination h

end Tags

end Erdos1194PerfectDifferences
