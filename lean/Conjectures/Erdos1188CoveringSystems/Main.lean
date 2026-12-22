import Conjectures.Erdos1188CoveringSystems.Analytic
import Conjectures.Erdos1188CoveringSystems.Mertens

/-!
# The asymptotic formulas for `F x` and `k x`

The main theorem `Erdos1188CoveringSystems.main_theorem` states
`log F(x) ~ (1 - log 2) x log x` and `k(x) ~ (1 - log 2) x`.

The lower bounds (`lower_bound`) are proved unconditionally from the explicit
construction (`Data.lower_bounds`, `build`, `card_E0_ge`) and the elementary
prime-sum estimates of `Mertens.lean` (`smoothPartBound`, `mertens_tail_proved`).

The upper bounds are Martins's theorem, entering as the single hypothesis
`MartinsUpper` of `main_theorem`.
-/

set_option linter.unusedSimpArgs false

namespace Erdos1188CoveringSystems

open Finset Real Filter Topology

/-- **Hypothesis (Martins's upper bounds).** For every `ε > 0`, eventually
`k(x) ≤ (1 - log 2 + ε) x` and `log F(x) ≤ (1 - log 2 + ε) x log x`. -/
def MartinsUpper : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop,
    (k x : ℝ) ≤ (1 - Real.log 2 + ε) * x ∧
      Real.log (F x) ≤ (1 - Real.log 2 + ε) * (x * Real.log x)

theorem log_two_ge_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [one_div, Real.log_inv] at this
  linarith

theorem k_le (x : ℕ) : k x ≤ x := by
  classical
  unfold k
  refine Finset.sup_le fun S _ => ?_
  unfold numClasses
  calc (Finset.univ.filter fun m => (S m).isSome).card ≤ (Finset.univ : Finset (Modulus x)).card :=
        card_le_card (filter_subset _ _)
    _ = (Icc 2 x).card := by rw [card_univ, Fintype.card_coe]
    _ ≤ x := by simp

/-- Size of `x` in terms of `u = ⌊log₂ x⌋ / (2h²)`. -/
theorem x_bounds (h u x : ℕ) (hh : 1 ≤ h) (hx1 : 1 ≤ x)
    (hux : u = Nat.log 2 x / (2 * (h * h))) :
    2 ^ (2 * (h * h * u)) ≤ x ∧ x < 2 ^ (2 * (h * h * u) + 2 * (h * h)) := by
  have hpos : 0 < 2 * (h * h) := by positivity
  have h1 : 2 * (h * h * u) ≤ Nat.log 2 x := by
    have := Nat.div_mul_le_self (Nat.log 2 x) (2 * (h * h))
    rw [← hux] at this
    calc 2 * (h * h * u) = u * (2 * (h * h)) := by ring
      _ ≤ _ := this
  have h2 : Nat.log 2 x < 2 * (h * h * u) + 2 * (h * h) := by
    have := Nat.lt_mul_div_succ (Nat.log 2 x) hpos
    rw [← hux] at this
    calc Nat.log 2 x < 2 * (h * h) * (u + 1) := this
      _ = _ := by ring
  constructor
  · exact (Nat.pow_le_pow_right (by norm_num) h1).trans (Nat.pow_log_le_self 2 (by omega))
  · exact (Nat.lt_pow_succ_log_self (by norm_num) x).trans_le
      (Nat.pow_le_pow_right (by norm_num) h2)

/-- `log x / log Z ≤ 2 + O(1/h)`, in the form used for Mertens. -/
theorem loglog_le (h u x : ℕ) (hh : 100 ≤ h) (hu : h * h ≤ u)
    (hx1 : 2 ^ (2 * (h * h * u)) ≤ x) (hx2 : x < 2 ^ (2 * (h * h * u) + 2 * (h * h))) :
    Real.log (Real.log x) - Real.log (Real.log ((2 ^ (h * h * u - 10 * (h * u)) : ℕ) : ℝ))
      ≤ Real.log 2 + 22 / h := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hhr : (100 : ℝ) ≤ h := by exact_mod_cast hh
  have hA3 : h * h * h ≤ h * u := by
    calc h * h * h = h * (h * h) := by ring
      _ ≤ h * u := Nat.mul_le_mul_left _ hu
  have hAr : (h : ℝ) ^ 3 ≤ ((h * u : ℕ) : ℝ) := by
    have : ((h * h * h : ℕ) : ℝ) ≤ ((h * u : ℕ) : ℝ) := by exact_mod_cast hA3
    push_cast at this ⊢; nlinarith
  set a : ℝ := ((h * u : ℕ) : ℝ) with ha
  have ha0 : 0 < a := by
    have : (0 : ℝ) < (h : ℝ) ^ 3 := by positivity
    linarith
  have h10 : 10 * (h * u) ≤ h * h * u := by
    calc 10 * (h * u) ≤ h * (h * u) := Nat.mul_le_mul_right _ (by omega)
      _ = h * h * u := by ring
  have hZexp : ((h * h * u - 10 * (h * u) : ℕ) : ℝ) = h * a - 10 * a := by
    rw [Nat.cast_sub h10, ha]; push_cast; ring
  have hlogZ : Real.log ((2 ^ (h * h * u - 10 * (h * u)) : ℕ) : ℝ) = (h * a - 10 * a) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow, hZexp]; push_cast; ring
  have hden : 0 < h * a - 10 * a := by nlinarith
  have hxpos : (0 : ℝ) < x := by
    have : 0 < 2 ^ (2 * (h * h * u)) := by positivity
    exact_mod_cast (show 0 < x by omega)
  have hlogx1 : (h * a - 10 * a) * Real.log 2 ≤ Real.log x := by
    rw [← hlogZ]
    apply Real.log_le_log (by positivity)
    have : 2 ^ (h * h * u - 10 * (h * u)) ≤ x :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hx1
    exact_mod_cast this
  have hlogx2 : Real.log x ≤ (2 * h * a + 2 * h ^ 2) * Real.log 2 := by
    have : Real.log x ≤ Real.log ((2 : ℝ) ^ (2 * (h * h * u) + 2 * (h * h))) :=
      Real.log_le_log hxpos (by exact_mod_cast hx2.le)
    rw [Real.log_pow] at this
    have e : ((2 * (h * h * u) + 2 * (h * h) : ℕ) : ℝ) = 2 * h * a + 2 * h ^ 2 := by
      rw [ha]; push_cast; ring
    rw [e] at this; exact this
  rw [hlogZ]
  have hZpos : 0 < (h * a - 10 * a) * Real.log 2 := by positivity
  have hxlpos : 0 < Real.log x := lt_of_lt_of_le hZpos hlogx1
  rw [← Real.log_div hxlpos.ne' hZpos.ne']
  set q : ℝ := (h * a + h ^ 2) / (h * a - 10 * a) with hq
  have hq0 : 0 < q := by positivity
  have hratio : Real.log x / ((h * a - 10 * a) * Real.log 2) ≤ 2 * q := by
    rw [div_le_iff₀ hZpos]
    have e : 2 * q * ((h * a - 10 * a) * Real.log 2) = (2 * h * a + 2 * h ^ 2) * Real.log 2 := by
      have hd := hden.ne'
      calc 2 * q * ((h * a - 10 * a) * Real.log 2)
          = 2 * (q * (h * a - 10 * a)) * Real.log 2 := by ring
        _ = 2 * (h * a + h ^ 2) * Real.log 2 := by rw [hq, div_mul_cancel₀ _ hd]
        _ = _ := by ring
    rw [e]; exact hlogx2
  have h1 : Real.log (Real.log x / ((h * a - 10 * a) * Real.log 2)) ≤ Real.log (2 * q) :=
    Real.log_le_log (by positivity) hratio
  rw [Real.log_mul (by norm_num) hq0.ne'] at h1
  have h2 := Real.log_le_sub_one_of_pos hq0
  have h3 : q - 1 ≤ 22 / h := by
    rw [hq, div_sub_one hden.ne', div_le_div_iff₀ hden (by positivity)]
    nlinarith
  linarith

theorem card_words (J b : ℕ) : Fintype.card (Words J b) = 2 ^ (b * J) := by
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, ← pow_mul]

theorem C_nonneg (C : ℝ)
    (hC : ∀ x v : ℕ, 2 ≤ v → ∑ n ∈ Icc 1 x, Real.log (smoothPart v n) ≤ C * x * Real.log v) :
    0 ≤ C := by
  have h1 := hC 1 2 le_rfl
  have h0 : 0 ≤ ∑ n ∈ Icc 1 1, Real.log (smoothPart 2 n) :=
    sum_nonneg fun n _ => log_smoothPart_nonneg 2 n
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  by_contra hneg
  push Not at hneg
  have : C * ((1 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) < 0 := by
    push_cast; nlinarith
  linarith

/-- The real-analysis step from `G M ≥ c' x` to `log F ≥ (c' - 4/h) x log x`. -/
theorem logF_bound (x G M Fx h : ℕ) (ar c' : ℝ) (hh : 100 ≤ h) (hx1 : 1 ≤ x) (hMpos : 0 < M)
    (hF : M.factorial ^ G ≤ Fx) (hGM : (x : ℝ) * c' ≤ G * M) (hc'1 : c' ≤ 1)
    (harh : (h : ℝ) ^ 3 ≤ ar)
    (hlogM : Real.log (M : ℝ) = (2 * h * ar - 4 * ar) * Real.log 2)
    (hlogx2 : Real.log x ≤ (2 * h * ar + 2 * h ^ 2) * Real.log 2) :
    (x : ℝ) * (c' - 4 / h) * Real.log x ≤ Real.log Fx := by
  have hxr : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hxlog : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx1)
  have hF1 : 1 ≤ Fx := (Nat.one_le_pow _ _ (Nat.factorial_pos M)).trans hF
  have hlogF0 : 0 ≤ Real.log Fx := Real.log_nonneg (by exact_mod_cast hF1)
  by_cases hc : c' - 4 / h ≤ 0
  · have : (x : ℝ) * (c' - 4 / h) * Real.log x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hxr hc) hxlog
    exact this.trans hlogF0
  push Not at hc
  have hhr : (100 : ℝ) ≤ h := by exact_mod_cast hh
  have hhpos : (0 : ℝ) < h := by linarith
  have hc'pos : 0 < c' := by
    have : 0 < 4 / (h : ℝ) := by positivity
    linarith
  have hlogfac : (M : ℝ) * Real.log M - M ≤ Real.log (M.factorial) := by
    have h1 := Real.pow_div_factorial_le_exp (M : ℝ) (Nat.cast_nonneg M) M
    have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
    have hfr : (0 : ℝ) < M.factorial := by exact_mod_cast Nat.factorial_pos M
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_exp, Real.log_div (by positivity) hfr.ne', Real.log_pow] at h2
    linarith
  have hlogF : (G : ℝ) * ((M : ℝ) * Real.log M - M) ≤ Real.log Fx := by
    have h1 : Real.log (((M.factorial ^ G : ℕ)) : ℝ) ≤ Real.log Fx :=
      Real.log_le_log (by exact_mod_cast pow_pos (Nat.factorial_pos M) G)
        (by exact_mod_cast hF)
    rw [Nat.cast_pow, Real.log_pow] at h1
    have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
    nlinarith
  have hL := log_two_ge_half
  have hfac4 : 0 ≤ 1 - 4 / (h : ℝ) := by
    rw [sub_nonneg, div_le_one hhpos]; linarith
  have hMx : (1 - 4 / (h : ℝ)) * Real.log x ≤ Real.log M - 1 := by
    rw [hlogM]
    have k1 : (1 - 4 / (h : ℝ)) * Real.log x ≤ (1 - 4 / h) * ((2 * h * ar + 2 * h ^ 2) * Real.log 2) :=
      mul_le_mul_of_nonneg_left hlogx2 hfac4
    have k2 : (1 - 4 / (h : ℝ)) * ((2 * h * ar + 2 * h ^ 2) * Real.log 2) ≤
        (2 * h * ar - 4 * ar) * Real.log 2 - 1 := by
      have e : (1 - 4 / (h : ℝ)) * ((2 * h * ar + 2 * h ^ 2) * Real.log 2) =
          ((h - 4) * (2 * h * ar + 2 * h ^ 2) * Real.log 2) / h := by field_simp
      rw [e, div_le_iff₀ hhpos]
      have h3 : (h : ℝ) ^ 4 ≤ h * ar := by nlinarith
      have h4 : (h : ℝ) ≤ (4 * h * ar - 2 * h ^ 3) * Real.log 2 := by
        have a1 : (h : ℝ) ^ 3 ≤ h ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have a2 : (h : ℝ) ^ 1 ≤ h ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have : (h : ℝ) ≤ 2 * h ^ 4 - h ^ 3 := by rw [pow_one] at a2; linarith
        have a3 : 0 ≤ 4 * h * ar - 2 * h ^ 3 - 2 * h := by linarith
        nlinarith [mul_nonneg a3 (sub_nonneg.2 hL)]
      have hL0 : 0 ≤ Real.log 2 := by linarith
      nlinarith [mul_nonneg (sq_nonneg (h : ℝ)) hL0]
    linarith
  calc (x : ℝ) * (c' - 4 / h) * Real.log x ≤ (x : ℝ) * c' * ((1 - 4 / h) * Real.log x) := by
        have : c' - 4 / (h : ℝ) ≤ c' * (1 - 4 / h) := by
          have : c' * (4 / (h : ℝ)) ≤ 4 / h := by
            calc c' * (4 / (h : ℝ)) ≤ 1 * (4 / h) := by gcongr
              _ = 4 / h := one_mul _
          nlinarith
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hxr) hxlog
        nlinarith
    _ ≤ (G : ℝ) * M * (Real.log M - 1) := by
        apply mul_le_mul hGM hMx (mul_nonneg hfac4 hxlog)
        positivity
    _ = (G : ℝ) * ((M : ℝ) * Real.log M - M) := by ring
    _ ≤ Real.log Fx := hlogF

/-- **The lower bound at a single `x`.** For `h ≥ 100`, `u = ⌊log₂ x⌋/(2h²) ≥ 8h⁴`,
with `t = ∑_{Z<p≤x} 1/p` (`Z = 2^{h²u-10hu}`):
`k(x) ≥ (1 - t - 10C/h - 6/2^u) x` and
`log F(x) ≥ (1 - t - 10C/h - 6/2^u - 4/h) x log x`. -/
theorem main_bound (h u x : ℕ) (hh : 100 ≤ h) (hu : 8 * h ^ 4 ≤ u) (hx1 : 1 ≤ x)
    (hux : u = Nat.log 2 x / (2 * (h * h))) (C : ℝ)
    (hC : ∀ x v : ℕ, 2 ≤ v → ∑ n ∈ Icc 1 x, Real.log (smoothPart v n) ≤ C * x * Real.log v) :
    (x : ℝ) * (1 - ∑ p ∈ (Ioc (2 ^ (h * h * u - 10 * (h * u))) x).filter Nat.Prime, (1 : ℝ) / p
        - 10 * C / h - 6 / 2 ^ u) ≤ k x ∧
      (x : ℝ) * (1 - ∑ p ∈ (Ioc (2 ^ (h * h * u - 10 * (h * u))) x).filter Nat.Prime, (1 : ℝ) / p
        - 10 * C / h - 6 / 2 ^ u - 4 / h) * Real.log x ≤ Real.log (F x) := by
  set t := ∑ p ∈ (Ioc (2 ^ (h * h * u - 10 * (h * u))) x).filter Nat.Prime, (1 : ℝ) / p with ht
  have hC0 := C_nonneg C hC
  have hh4 : h * h ≤ h ^ 4 := by
    rw [show h ^ 4 = (h * h) * (h * h) by ring]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hhu : h * h ≤ u := by linarith
  have h2hu : 2 * (h * h) ≤ u := by linarith
  have hle_u : h ≤ u := le_trans (Nat.le_mul_of_pos_left h (by omega)) hhu
  obtain ⟨hxl, hxu⟩ := x_bounds h u x (by omega) hx1 hux
  obtain ⟨D, hJ, hb, Bad, hBad, hE⟩ := build h u x hh hhu hx1 hux (hdiv_of_le h u hh hu)
  obtain ⟨hF, hk⟩ := D.lower_bounds
  rw [card_words, hJ, hb] at hF hk
  have hcount := card_E0_ge h u x hh (by nlinarith) hxl C hC
  rw [← ht] at hcount
  set A := h * u with hA
  set B := h * h * u with hB
  set G := D.G with hG
  set M := 2 ^ (2 * A * (h - 2)) with hM
  have hBA : B = h * A := by rw [hA, hB]; ring
  have hh2 : h - 2 + 2 = h := by omega
  have eM : 2 * A * (h - 2) + 4 * A = 2 * B := by
    calc 2 * A * (h - 2) + 4 * A = 2 * A * (h - 2 + 2) := by ring
      _ = 2 * B := by rw [hh2, hBA]; ring
  have hAu : h * h * h ≤ A := by
    rw [hA]; calc h * h * h = h * (h * h) := by ring
      _ ≤ h * u := Nat.mul_le_mul_left _ hhu
  have huA : u ≤ A := by rw [hA]; exact Nat.le_mul_of_pos_left u (by omega)
  have h2hA : 2 * (h * h) * h ≤ A := by
    rw [hA]; calc 2 * (h * h) * h = h * (2 * (h * h)) := by ring
      _ ≤ h * u := Nat.mul_le_mul_left _ h2hu
  -- the four error terms, in ℕ
  have hGM : G * M ≤ x := hk.trans (k_le x)
  have ea : M * 2 ^ u ≤ x := by
    rw [hM, ← pow_add]
    exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hxl
  have eb : G * (x / 2 ^ (8 * A)) * 2 ^ u ≤ x := by
    have h1 : G * x * 2 ^ u ≤ x * 2 ^ (8 * A) := by
      have h2 : x * 2 ^ u ≤ M * 2 ^ (8 * A) := by
        calc x * 2 ^ u ≤ 2 ^ (2 * B + 2 * (h * h)) * 2 ^ u := Nat.mul_le_mul_right _ hxu.le
          _ = 2 ^ (2 * B + 2 * (h * h) + u) := by rw [← pow_add]
          _ ≤ 2 ^ (2 * A * (h - 2) + 8 * A) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
          _ = M * 2 ^ (8 * A) := by rw [hM, ← pow_add]
      calc G * x * 2 ^ u = G * (x * 2 ^ u) := by ring
        _ ≤ G * (M * 2 ^ (8 * A)) := Nat.mul_le_mul_left _ h2
        _ = G * M * 2 ^ (8 * A) := by ring
        _ ≤ x * 2 ^ (8 * A) := Nat.mul_le_mul_right _ hGM
    have h3 : G * (x / 2 ^ (8 * A)) * 2 ^ u * 2 ^ (8 * A) ≤ x * 2 ^ (8 * A) := by
      calc G * (x / 2 ^ (8 * A)) * 2 ^ u * 2 ^ (8 * A)
          = G * (x / 2 ^ (8 * A) * 2 ^ (8 * A)) * 2 ^ u := by ring
        _ ≤ G * x * 2 ^ u := by gcongr; exact Nat.div_mul_le_self x _
        _ ≤ x * 2 ^ (8 * A) := h1
    exact Nat.le_of_mul_le_mul_right h3 (by positivity)
  have ec : Bad * 2 ^ u ≤ x := by
    have hσ : u ≤ (2 * A - 2 * (h * h * h)) / (h - 2) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have : u * (h - 2) ≤ u * h := Nat.mul_le_mul_left _ (by omega)
      have : 2 * (h * h * h) + u * h ≤ 2 * A := by
        rw [hA]; nlinarith
      omega
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hσ)).trans hBad
  have ed : (h - 1) * (x / 2 ^ (2 * A)) * 2 ^ u ≤ x := by
    have hh2u : h ≤ 2 ^ u := (Nat.lt_two_pow_self (n := h)).le.trans
      (Nat.pow_le_pow_right (by norm_num) hle_u)
    calc (h - 1) * (x / 2 ^ (2 * A)) * 2 ^ u ≤ 2 ^ u * (x / 2 ^ (2 * A)) * 2 ^ u := by
          gcongr; omega
      _ = (x / 2 ^ (2 * A)) * 2 ^ (2 * u) := by rw [two_mul u, pow_add]; ring
      _ ≤ (x / 2 ^ (2 * A)) * 2 ^ (2 * A) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ ≤ x := Nat.div_mul_le_self x _
  have hEnat : (E0 h u x).card * 2 ^ u ≤ G * M * 2 ^ u + 4 * x := by
    have := Nat.mul_le_mul_right (2 ^ u) hE
    calc (E0 h u x).card * 2 ^ u ≤ _ := this
      _ = G * M * 2 ^ u + G * (x / 2 ^ (8 * A)) * 2 ^ u + M * 2 ^ u + Bad * 2 ^ u
          + (h - 1) * (x / 2 ^ (2 * A)) * 2 ^ u := by ring
      _ ≤ G * M * 2 ^ u + 4 * x := by omega
  -- pass to ℝ
  have hxr : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have h2u : (0 : ℝ) < 2 ^ u := by positivity
  have hEr : ((E0 h u x).card : ℝ) ≤ (G * M : ℕ) + 4 * x / 2 ^ u := by
    have : ((E0 h u x).card : ℝ) * 2 ^ u ≤ ((G * M : ℕ) : ℝ) * 2 ^ u + 4 * x := by
      exact_mod_cast hEnat
    rw [add_div' _ _ _ h2u.ne', le_div_iff₀ h2u]
    linarith
  have hA' : (x : ℝ) / 2 ^ A ≤ x / 2 ^ u :=
    div_le_div_of_nonneg_left hxr h2u (pow_le_pow_right₀ (by norm_num) huA)
  have h2u' : (x : ℝ) / 2 ^ (2 * u) ≤ x / 2 ^ u :=
    div_le_div_of_nonneg_left hxr h2u (pow_le_pow_right₀ (by norm_num) (by omega))
  have hGMr : (x : ℝ) * (1 - t - 10 * C / h - 6 / 2 ^ u) ≤ ((G * M : ℕ) : ℝ) := by
    have e1 : (x : ℝ) * (1 - t - 10 * C / h - 6 / 2 ^ u) =
        x - x * t - 2 * C * x / h - 8 * C * x / h - 6 * (x / 2 ^ u) := by ring
    have e2 : (4 : ℝ) * x / 2 ^ u = 4 * (x / 2 ^ u) := by ring
    rw [e1]; rw [e2] at hEr
    linarith
  refine ⟨hGMr.trans (by exact_mod_cast hk), ?_⟩
  -- the bound for log F
  have ht0 : 0 ≤ t := sum_nonneg fun p _ => by positivity
  have hc'1 : 1 - t - 10 * C / h - 6 / 2 ^ u ≤ 1 := by
    have : 0 ≤ 10 * C / (h : ℝ) := by positivity
    have : 0 ≤ 6 / (2 : ℝ) ^ u := by positivity
    linarith only [ht0, this, ‹0 ≤ 10 * C / (h : ℝ)›]
  have hGMr' : (x : ℝ) * (1 - t - 10 * C / h - 6 / 2 ^ u) ≤ (G : ℝ) * M := by
    have := hGMr; push_cast at this; exact this
  have harh : (h : ℝ) ^ 3 ≤ (A : ℝ) := by
    have : ((h * h * h : ℕ) : ℝ) ≤ (A : ℝ) := by exact_mod_cast hAu
    push_cast at this; nlinarith only [this]
  have hlogM : Real.log (M : ℝ) = (2 * h * (A : ℝ) - 4 * A) * Real.log 2 := by
    have e : ((2 * A * (h - 2) : ℕ) : ℝ) = 2 * h * (A : ℝ) - 4 * A := by
      have e0 : 2 * A * (h - 2) + 4 * A = 2 * (h * A) := by rw [eM, hBA]
      have := congrArg (fun n : ℕ => (n : ℝ)) e0
      push_cast at this ⊢
      linarith only [this]
    rw [hM, Nat.cast_pow, Real.log_pow, e]; push_cast; ring
  have hlogx2 : Real.log x ≤ (2 * h * (A : ℝ) + 2 * h ^ 2) * Real.log 2 := by
    have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have : Real.log x ≤ Real.log ((2 : ℝ) ^ (2 * B + 2 * (h * h))) :=
      Real.log_le_log hxpos (by exact_mod_cast hxu.le)
    rw [Real.log_pow, hBA] at this
    push_cast at this; linarith only [this]
  exact logF_bound x G M (F x) h A _ hh hx1 (by positivity) hF hGMr' hc'1 harh hlogM hlogx2

/-- **Lower bounds (unconditional).** For every `ε > 0`, eventually
`k(x) ≥ (1 - log 2 - ε) x` and `log F(x) ≥ (1 - log 2 - ε) x log x`. -/
theorem lower_bound :
    ∀ ε > 0, ∀ᶠ x : ℕ in atTop,
      (1 - Real.log 2 - ε) * x ≤ k x ∧
        (1 - Real.log 2 - ε) * (x * Real.log x) ≤ Real.log (F x) := by
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := smoothPartBound
  obtain ⟨T, hT⟩ := mertens_tail_proved (ε / 4) (by positivity)
  obtain ⟨h0, hh0⟩ := exists_nat_gt (4 * (10 * C + 26) / ε)
  obtain ⟨h, hh, hherr⟩ : ∃ h : ℕ, 100 ≤ h ∧ (10 * C + 26) / (h : ℝ) ≤ ε / 4 := by
    refine ⟨h0 + 100, by omega, ?_⟩
    have hhr : (0 : ℝ) < ((h0 + 100 : ℕ) : ℝ) := by positivity
    have h1 : (h0 : ℝ) ≤ ((h0 + 100 : ℕ) : ℝ) := by push_cast; linarith
    rw [div_lt_iff₀ hε] at hh0
    rw [div_le_iff₀ hhr]
    nlinarith
  have hhr : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  obtain ⟨U1, hU1⟩ := exists_nat_gt (24 / ε)
  obtain ⟨U, hU8, hUT, hUU1⟩ : ∃ U : ℕ, 8 * h ^ 4 ≤ U ∧ T ≤ U ∧ U1 ≤ U :=
    ⟨8 * h ^ 4 + T + U1, by omega, by omega, by omega⟩
  rw [eventually_atTop]
  refine ⟨2 ^ (2 * (h * h) * U), fun x hx => ?_⟩
  obtain ⟨u, hux⟩ : ∃ u : ℕ, u = Nat.log 2 x / (2 * (h * h)) := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := le_trans Nat.one_le_two_pow hx
  have huU : U ≤ u := by
    rw [hux, Nat.le_div_iff_mul_le (by positivity)]
    have := Nat.le_log_of_pow_le (by norm_num) hx
    calc U * (2 * (h * h)) = 2 * (h * h) * U := by ring
      _ ≤ _ := this
  have hu8 : 8 * h ^ 4 ≤ u := by omega
  have hh4 : h * h ≤ h ^ 4 := by
    rw [show h ^ 4 = (h * h) * (h * h) by ring]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hhu : h * h ≤ u := by omega
  obtain ⟨hk, hF⟩ := main_bound h u x hh hu8 hx1 hux C hC
  obtain ⟨hxl, hxu⟩ := x_bounds h u x (by omega) hx1 hux
  have hexp : u ≤ h * h * u - 10 * (h * u) := by
    have : 10 * (h * u) + u ≤ h * h * u := by
      calc 10 * (h * u) + u ≤ 11 * (h * u) := by nlinarith
        _ ≤ h * (h * u) := Nat.mul_le_mul_right _ (by omega)
        _ = h * h * u := by ring
    omega
  have hZ : T ≤ 2 ^ (h * h * u - 10 * (h * u)) :=
    (show T ≤ u by omega).trans ((Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_right (by norm_num) hexp))
  have hZx : 2 ^ (h * h * u - 10 * (h * u)) ≤ x :=
    (Nat.pow_le_pow_right (by norm_num)
      ((Nat.sub_le _ _).trans (Nat.le_mul_of_pos_left _ two_pos))).trans hxl
  have htail := hT _ x hZ hZx
  have hll := loglog_le h u x hh hhu hxl hxu
  have h4h : 0 ≤ 4 / (h : ℝ) := by positivity
  have h2u : 6 / (2 : ℝ) ^ u ≤ ε / 4 := by
    have h1 : (U1 : ℝ) ≤ (2 : ℝ) ^ u := by
      have : U1 ≤ 2 ^ u := (show U1 ≤ u by omega).trans (Nat.lt_two_pow_self).le
      exact_mod_cast this
    rw [div_lt_iff₀ hε] at hU1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  set t := ∑ p ∈ (Ioc (2 ^ (h * h * u - 10 * (h * u))) x).filter Nat.Prime, (1 : ℝ) / p
  have hsplit : 10 * C / (h : ℝ) + 22 / h + 4 / h = (10 * C + 26) / h := by ring
  have hc1 : 1 - Real.log 2 - ε ≤ 1 - t - 10 * C / h - 6 / 2 ^ u := by linarith
  have hc2 : 1 - Real.log 2 - ε ≤ 1 - t - 10 * C / h - 6 / 2 ^ u - 4 / h := by linarith
  have hxr : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hxlog : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx1)
  constructor
  · calc (1 - Real.log 2 - ε) * x ≤ (1 - t - 10 * C / h - 6 / 2 ^ u) * x :=
          mul_le_mul_of_nonneg_right hc1 hxr
      _ = x * (1 - t - 10 * C / h - 6 / 2 ^ u) := by ring
      _ ≤ k x := hk
  · calc (1 - Real.log 2 - ε) * (x * Real.log x)
          ≤ (1 - t - 10 * C / h - 6 / 2 ^ u - 4 / h) * (x * Real.log x) :=
          mul_le_mul_of_nonneg_right hc2 (mul_nonneg hxr hxlog)
      _ = x * (1 - t - 10 * C / h - 6 / 2 ^ u - 4 / h) * Real.log x := by ring
      _ ≤ Real.log (F x) := hF

/-- **Main theorem (Erdős 1188 / Martins's Question 6.7).**
`log F(x) ~ (1 - log 2) x log x` and `k(x) ~ (1 - log 2) x`.

The lower bounds are proved unconditionally (`lower_bound`); Martins's upper
bounds `MartinsUpper` are the only hypothesis. -/
theorem main_theorem (hU : MartinsUpper) :
    Tendsto (fun x : ℕ => Real.log (F x) / (x * Real.log x)) atTop (𝓝 (1 - Real.log 2)) ∧
      Tendsto (fun x : ℕ => (k x : ℝ) / x) atTop (𝓝 (1 - Real.log 2)) := by
  have hL := lower_bound
  have hpos : ∀ᶠ x : ℕ in atTop, (0 : ℝ) < x ∧ 0 < (x : ℝ) * Real.log x := by
    filter_upwards [eventually_ge_atTop 2] with x hx
    have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
    have : 0 < Real.log x := Real.log_pos (by linarith)
    exact ⟨by linarith, by positivity⟩
  constructor
  · rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [hL ((1 - Real.log 2 - a) / 2) (by linarith), hpos] with x hx hp
      rw [lt_div_iff₀ hp.2]
      have : a * (x * Real.log x) < (1 - Real.log 2 - (1 - Real.log 2 - a) / 2) * (x * Real.log x) :=
        mul_lt_mul_of_pos_right (by linarith) hp.2
      linarith [hx.2]
    · intro b hb
      filter_upwards [hU ((b - (1 - Real.log 2)) / 2) (by linarith), hpos] with x hx hp
      rw [div_lt_iff₀ hp.2]
      have : (1 - Real.log 2 + (b - (1 - Real.log 2)) / 2) * (x * Real.log x) < b * (x * Real.log x) :=
        mul_lt_mul_of_pos_right (by linarith) hp.2
      linarith [hx.2]
  · rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [hL ((1 - Real.log 2 - a) / 2) (by linarith), hpos] with x hx hp
      rw [lt_div_iff₀ hp.1]
      have : a * x < (1 - Real.log 2 - (1 - Real.log 2 - a) / 2) * x :=
        mul_lt_mul_of_pos_right (by linarith) hp.1
      linarith [hx.1]
    · intro b hb
      filter_upwards [hU ((b - (1 - Real.log 2)) / 2) (by linarith), hpos] with x hx hp
      rw [div_lt_iff₀ hp.1]
      have : (1 - Real.log 2 + (b - (1 - Real.log 2)) / 2) * x < b * x :=
        mul_lt_mul_of_pos_right (by linarith) hp.1
      linarith [hx.1]

end Erdos1188CoveringSystems
