import Conjectures.MendesFrancePisotCantor.Reduction
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# The phase factor `C` of Section 2 of `ANGLES.md`

For the cubic `X^3 - a X^2 + b X - p` with roots `α, β, β̄` the numbers
`T_i = Tr(α^{1-i} - α^{-i})` (`i ≥ 1`) are rational with reduced denominator exactly `p^i` when
`p` is prime and `0 < b < p`.  Consequently, for `k ≥ 1`, `j = 2 + v_p(k)` and any signs
`δ_i = ± 1`, the number `C = ∑_{i=2}^{j} δ_i T_{i-1}` satisfies `‖k C‖_ℤ ≥ 1/p`: this is the
second half of (4) in `ANGLES.md`.

The traces are written in the real coordinates of `Coeff.lean`: the conjugates of `α^{-j}` are
`β^{-j}, β̄^{-j}`, whose sum is `v_j / r^j` (`traceInv_eq_re`).  The integers
`R_j = (p/α)^j + (p/β)^j + (p/β̄)^j` are the power sums of the roots of
`Y^3 - b Y^2 + a p Y - p^2`.
-/

namespace MendesFrancePisotCantor

open Finset

noncomputable section

/-- Power sums `R_j` of `p/α, p/β, p/β̄`, the roots of `Y^3 - b Y^2 + a p Y - p^2`. -/
def Rseq (a b p : ℤ) : ℕ → ℤ
  | 0 => 3
  | 1 => b
  | 2 => b ^ 2 - 2 * a * p
  | (j + 3) => b * Rseq a b p (j + 2) - a * p * Rseq a b p (j + 1) + p ^ 2 * Rseq a b p j

/-- The trace `α^{-j} + β^{-j} + β̄^{-j}`, written as `α^{-j} + v_j / r^j`. -/
def traceInv (α t r : ℝ) (j : ℕ) : ℝ := (α ^ j)⁻¹ + vseq t r j / r ^ j

/-- `T_i = Tr(α^{1-i} - α^{-i})` for `i ≥ 1`. -/
def Ttr (α t r : ℝ) (i : ℕ) : ℝ := traceInv α t r (i - 1) - traceInv α t r i

variable {α t r : ℝ} {a b : ℤ} {p : ℕ}

/-- The two nonreal terms of `traceInv` are `β^{-j} + β̄^{-j} = 2 Re (β^{-1})^j`. -/
lemma traceInv_eq_re (hd : t ^ 2 < 4 * r) (j : ℕ) :
    traceInv α t r j = (α ^ j)⁻¹ + 2 * ((betaC t r)⁻¹ ^ j).re := by
  have hr0 : 0 < r := by nlinarith [sq_nonneg t]
  unfold traceInv
  congr 1
  have hn : Complex.normSq (betaC t r) = r := by
    rw [← Complex.sq_norm, norm_betaC_sq hd]
  rw [Complex.inv_def, hn, mul_pow, ← map_pow, vseq_eq_re hd]
  rw [← Complex.ofReal_pow, Complex.re_mul_ofReal, Complex.conj_re, inv_pow]
  ring

lemma r_pos (h : Base α t r a b p) : 0 < r := by nlinarith [sq_nonneg t, h.disc]

/-- `R_j = r^j + α^j v_j`: the power sums of `p/α = r` and `p/β = α β̄`, `p/β̄ = α β`. -/
lemma Rseq_eq (h : Base α t r a b p) : ∀ j, r ^ j + α ^ j * vseq t r j = Rseq a b p j
  | 0 => by simp [vseq, Rseq]; norm_num
  | 1 => by simp [vseq, Rseq, ← h.pair_eq]
  | 2 => by
    have hp' : (p : ℝ) = α * r := by have := h.prod_eq; push_cast at this; linarith
    simp only [vseq, Rseq]; push_cast; rw [← h.sum_eq, ← h.pair_eq, hp']; ring
  | (j + 3) => by
    have h0 := Rseq_eq h j
    have h1 := Rseq_eq h (j + 1)
    have h2 := Rseq_eq h (j + 2)
    have hp' : (p : ℝ) = α * r := by have := h.prod_eq; push_cast at this; linarith
    simp only [Rseq]; push_cast
    rw [← h0, ← h1, ← h2, ← h.sum_eq, ← h.pair_eq, hp']
    have e1 : vseq t r (j + 3) = t * vseq t r (j + 2) - r * vseq t r (j + 1) := rfl
    have e2 : vseq t r (j + 2) = t * vseq t r (j + 1) - r * vseq t r j := rfl
    rw [e1, e2]; ring

lemma pow_mul_traceInv (h : Base α t r a b p) (j : ℕ) :
    (p : ℝ) ^ j * traceInv α t r j = Rseq a b p j := by
  have hr0 := r_pos h
  have hα0 : α ≠ 0 := by linarith [h.one_lt]
  have hp : (p : ℝ) = α * r := by have := h.prod_eq; push_cast at this; linarith
  rw [← Rseq_eq h, traceInv, hp, mul_pow]
  field_simp

/-- `p^i T_i = p R_{i-1} - R_i` for `i ≥ 1`. -/
lemma pow_mul_Ttr (h : Base α t r a b p) {i : ℕ} (hi : 1 ≤ i) :
    (p : ℝ) ^ i * Ttr α t r i = ((p * Rseq a b p (i - 1) - Rseq a b p i : ℤ) : ℝ) := by
  have h1 := pow_mul_traceInv h (i - 1)
  have h2 := pow_mul_traceInv h i
  have : (p : ℝ) ^ i = p * p ^ (i - 1) := by rw [← pow_succ']; congr 1; omega
  unfold Ttr
  push_cast
  rw [← h1, ← h2, mul_sub, this]; ring

lemma Rseq_modEq (a b p : ℤ) : ∀ j, Rseq a b p (j + 1) ≡ b ^ (j + 1) [ZMOD p]
  | 0 => by simp [Rseq]
  | 1 => by
    show b ^ 2 - 2 * a * p ≡ b ^ (1 + 1) [ZMOD p]
    exact Int.modEq_iff_dvd.mpr ⟨2 * a, by ring⟩
  | (j + 2) => by
    have h1 := Rseq_modEq a b p (j + 1)
    show b * Rseq a b p (j + 2) - a * p * Rseq a b p (j + 1) + p ^ 2 * Rseq a b p j ≡ _ [ZMOD p]
    have e1 : a * p * Rseq a b p (j + 1) ≡ 0 [ZMOD p] :=
      (Int.modEq_zero_iff_dvd.mpr (Dvd.intro (a * Rseq a b p (j + 1)) (by ring)))
    have e2 : p ^ 2 * Rseq a b p j ≡ 0 [ZMOD p] :=
      (Int.modEq_zero_iff_dvd.mpr (Dvd.intro (p * Rseq a b p j) (by ring)))
    calc b * Rseq a b p (j + 2) - a * p * Rseq a b p (j + 1) + p ^ 2 * Rseq a b p j
        ≡ b * b ^ (j + 2) - 0 + 0 [ZMOD p] := ((h1.mul_left b).sub e1).add e2
      _ = b ^ (j + 2 + 1) := by ring

/-- The numerator `p R_{i-1} - R_i` of `T_i` is prime to `p` (`i ≥ 1`), so the reduced
denominator of `T_i` is exactly `p^i`. -/
theorem Ttr_num_not_dvd (hp : p.Prime) (hb0 : 0 < b) (hbp : b < p) {i : ℕ} (hi : 1 ≤ i) :
    ¬ (p : ℤ) ∣ p * Rseq a b p (i - 1) - Rseq a b p i := by
  intro hdvd
  have h1 : (p : ℤ) ∣ Rseq a b p i := by
    have := dvd_sub (dvd_mul_right (p : ℤ) (Rseq a b p (i - 1))) hdvd
    simpa using this
  have h2 := Rseq_modEq a b p (i - 1)
  rw [Nat.sub_add_cancel hi] at h2
  have h3 : (p : ℤ) ∣ b ^ i := by
    have := dvd_sub h1 h2.symm.dvd
    simpa using this
  have h4 := Int.Prime.dvd_pow' hp h3
  have := Int.le_of_dvd hb0 h4
  omega

/-- `T_i = N_i / p^i` with an integer `N_i` prime to `p`. -/
theorem Ttr_eq_div (h : Base α t r a b p) (hp : p.Prime) (hb0 : 0 < b) (hbp : b < p) {i : ℕ}
    (hi : 1 ≤ i) : ∃ N : ℤ, ¬ (p : ℤ) ∣ N ∧ Ttr α t r i = N / (p : ℝ) ^ i := by
  refine ⟨p * Rseq a b p (i - 1) - Rseq a b p i, Ttr_num_not_dvd (a := a) hp hb0 hbp hi, ?_⟩
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [← pow_mul_Ttr h hi]; field_simp

/-- **(4) of `ANGLES.md`, second half.** For `k ≥ 1`, `j = 2 + v_p(k)` and signs `δ_i = ± 1`,
the number `C = ∑_{i=2}^{j} δ_i T_{i-1}` satisfies `|k C - m| ≥ 1/p` for every integer `m`. -/
theorem one_div_le_dist_kC (h : Base α t r a b p) (hp : p.Prime) (hb0 : 0 < b) (hbp : b < p)
    {k : ℕ} (hk : 0 < k) (δ : ℕ → ℤ) (hδ : ∀ i, δ i = 1 ∨ δ i = -1) (m : ℤ) :
    1 / (p : ℝ) ≤
      |(k : ℝ) * ∑ i ∈ Icc 2 (2 + padicValNat p k), (δ i : ℝ) * Ttr α t r (i - 1) - m| := by
  have := Fact.mk hp
  set v := padicValNat p k with hv
  obtain ⟨k', hk'⟩ : p ^ v ∣ k := pow_padicValNat_dvd
  have hk'p : ¬ p ∣ k' := by
    intro hd
    apply pow_succ_padicValNat_not_dvd (p := p) hk.ne'
    rw [← hv, hk', pow_succ]; exact Nat.mul_dvd_mul_left _ hd
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set N : ℕ → ℤ := fun i => p * Rseq a b p (i - 1) - Rseq a b p i with hN
  have hT : ∀ i, 1 ≤ i → Ttr α t r i = N i / (p : ℝ) ^ i := by
    intro i hi; rw [← pow_mul_Ttr h hi]; field_simp
  -- split off the last summand
  rw [show 2 + v = (1 + v) + 1 by ring, Finset.sum_Icc_succ_top (by omega)]
  set Z : ℤ := ∑ i ∈ Icc 2 (1 + v), δ i * N (i - 1) * p ^ (v - (i - 1)) * k' with hZ
  have hsum : (k : ℝ) * ∑ i ∈ Icc 2 (1 + v), (δ i : ℝ) * Ttr α t r (i - 1) = Z := by
    rw [hZ, Finset.mul_sum]; push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_Icc.mp hi
    rw [hT (i - 1) (by omega)]
    have hkk : (k : ℝ) = (p : ℝ) ^ (v - (i - 1)) * (p : ℝ) ^ (i - 1) * k' := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]; exact_mod_cast hk'
    rw [hkk]; field_simp
  set X : ℤ := δ (1 + v + 1) * N (v + 1) * k' with hX
  have hlast : (k : ℝ) * ((δ (1 + v + 1) : ℝ) * Ttr α t r (1 + v + 1 - 1)) = X / p := by
    rw [show 1 + v + 1 - 1 = v + 1 by omega, hT (v + 1) (by omega), hX]
    have hkk : (k : ℝ) = (p : ℝ) ^ v * k' := by exact_mod_cast hk'
    rw [hkk, pow_succ]; push_cast; field_simp
  have hNv : ¬ (p : ℤ) ∣ N (v + 1) := Ttr_num_not_dvd hp hb0 hbp (by omega)
  have hXd : ¬ (p : ℤ) ∣ X := by
    have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    intro hd
    rw [hX] at hd
    rcases hpp.dvd_or_dvd hd with hd1 | hd1
    · rcases hpp.dvd_or_dvd hd1 with hd2 | hd2
      · rcases hδ (1 + v + 1) with h1 | h1 <;> rw [h1] at hd2
        · exact hpp.not_dvd_one hd2
        · exact hpp.not_dvd_one (by simpa using hd2)
      · exact hNv hd2
    · exact hk'p (Int.natCast_dvd_natCast.mp hd1)
  rw [mul_add, hsum, hlast]
  have hne : X + p * (Z - m) ≠ 0 := by
    intro h0
    apply hXd
    exact ⟨-(Z - m), by linarith⟩
  have h1 : (1 : ℝ) ≤ |((X + p * (Z - m) : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  have e : (Z : ℝ) + X / p - m = ((X + p * (Z - m) : ℤ) : ℝ) / p := by
    push_cast; field_simp; ring
  rw [e, abs_div, abs_of_pos hpR]
  exact div_le_div_of_nonneg_right h1 hpR.le

end

end MendesFrancePisotCantor
