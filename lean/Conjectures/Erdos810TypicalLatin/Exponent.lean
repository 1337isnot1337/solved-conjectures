import Conjectures.Erdos810TypicalLatin.Block
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The exponent lower bound and the finite optimization

* `rpow_sigma_le_h`, `sigma_le_of_forall`: `σ` is the least exponent with `h(F) ≥ q(F)^σ` for all
  templates (`LATIN-EXPONENT.md`, definition of `σ`).
* `beta_eq_iff`: the exponent `β` equals `7/4` if and only if `h(F) ≥ q(F)^5` for every template,
  and `le_beta_of_template`: one template gives the lower bound `2 - 1/(s-1) ≤ β` with its own ratio.
* `exponent_lower_bound`: for `D ≥ 0` and `η > 0`, every sufficiently large Latin square with at
  most `D n^2` intercalates has `R(L) ≥ n^{β-η}` (`LATIN-EXPONENT.md`, Section 2, first assertion).
* `profile_lower_bound`: every Latin square with at most `n^2` intercalates has
  `R(L) ≥ n^2 P_n / 8` (`LATIN-PROFILE.md`, Theorem 1, lower bound).
-/

namespace Erdos810TypicalLatin

open Finset LatinSquareSymbolCoverage Real Filter

/-! ## `σ` as the least exponent -/

lemma ratio_le_sigma {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (F : Set (X × Y × Z))
    (hq : 0 < q F) (hq1 : q F < 1) : Real.log (h F) / Real.log (q F) ≤ sigma :=
  le_csSup ratios_bddAbove ⟨X, Y, Z, _, _, _, F, hq, hq1, rfl⟩

/-- `h(F) ≥ q(F)^σ` for every template with `0 < q(F) < 1`. -/
theorem rpow_sigma_le_h {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (F : Set (X × Y × Z))
    (hq : 0 < q F) (hq1 : q F < 1) : q F ^ sigma ≤ h F := by
  have hl : Real.log (q F) < 0 := Real.log_neg hq hq1
  have hr := ratio_le_sigma F hq hq1
  rw [div_le_iff_of_neg hl] at hr
  rw [Real.rpow_def_of_pos hq, ← Real.exp_log (h_pos F hq)]
  exact Real.exp_le_exp.2 (by linarith)

/-- `σ` is the least such exponent. -/
theorem sigma_le_of_forall {s : ℝ}
    (hs : ∀ (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z] (F : Set (X × Y × Z)),
      0 < q F → q F < 1 → q F ^ s ≤ h F) : sigma ≤ s := by
  refine csSup_le ratios_nonempty ?_
  rintro r ⟨X, Y, Z, _, _, _, F, hq, hq1, rfl⟩
  have hl : Real.log (q F) < 0 := Real.log_neg hq hq1
  rw [div_le_iff_of_neg hl]
  have := Real.log_le_log (Real.rpow_pos_of_pos hq s) (hs X Y Z F hq hq1)
  rw [Real.log_rpow hq] at this
  linarith

/-- **The exponent is `7/4` exactly when `h(F) ≥ q(F)^5` for every finite template.** -/
theorem beta_eq_iff : beta = 7 / 4 ↔
    ∀ (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z] (F : Set (X × Y × Z)),
      0 < q F → q F < 1 → q F ^ 5 ≤ h F := by
  have h5 := five_le_sigma
  have hb : beta = 7 / 4 ↔ sigma = 5 := by
    unfold beta
    have h4 : 0 < sigma - 1 := by linarith
    constructor
    · intro he
      have : 1 / (sigma - 1) = 1 / 4 := by linarith
      rw [div_eq_div_iff h4.ne' (by norm_num)] at this
      linarith
    · intro he; rw [he]; norm_num
  rw [hb]
  constructor
  · intro he X Y Z _ _ _ F hq hq1
    have := rpow_sigma_le_h F hq hq1
    rwa [he, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  · intro hall
    refine le_antisymm (sigma_le_of_forall fun X Y Z _ _ _ F hq hq1 => ?_) h5
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hall X Y Z F hq hq1

/-- A single template with ratio `s = log h / log q > 1` gives `β ≥ 2 - 1/(s-1)`. -/
theorem le_beta_of_template {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (F : Set (X × Y × Z)) (hq : 0 < q F) (hq1 : q F < 1)
    (hs : 1 < Real.log (h F) / Real.log (q F)) :
    2 - 1 / (Real.log (h F) / Real.log (q F) - 1) ≤ beta := by
  have := ratio_le_sigma F hq hq1
  unfold beta
  have h1 : 0 < Real.log (h F) / Real.log (q F) - 1 := by linarith
  have : 1 / (sigma - 1) ≤ 1 / (Real.log (h F) / Real.log (q F) - 1) :=
    one_div_le_one_div_of_le h1 (by linarith)
  linarith

/-! ## Selections from powers of a template -/

/-- From a template with `0 < q < 1` and `h = q^s`, `s > 1`: every Latin square of order `n ≥ 2`
with at most `D n^2` intercalates has `R(L) ≥ c q n^{2 - 1/(s-1)}` with `c = 3/(4M)`,
`M = ⌈4D⌉ + 2`. -/
theorem template_lower {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] (F : Set (X × Y × Z))
    (hq : 0 < q F) (hq1 : q F < 1) {s : ℝ} (hs : 1 < s) (hh : h F = q F ^ s) {D : ℝ}
    (hD : 0 ≤ D) {n : ℕ} (hn : 2 ≤ n) {L : Square n} (hL : IsLatin L)
    (hIL : (I L : ℝ) ≤ D * n ^ 2) :
    3 / (4 * ((⌈4 * D⌉₊ : ℝ) + 2)) * q F * (n : ℝ) ^ (2 - 1 / (s - 1)) ≤ R L := by
  set q0 := q F with hq0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : 0 < s - 1 := by linarith
  set ρ := q0 ^ (s - 1) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hq _
  have hρ1 : ρ < 1 := Real.rpow_lt_one hq.le hq1 hs1
  have hex : ∃ k : ℕ, ρ ^ k ≤ 1 / n := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / n by positivity) hρ1
    exact ⟨k, hk.le⟩
  classical
  set k := Nat.find hex with hk
  have hkspec : ρ ^ k ≤ 1 / n := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero, le_div_iff₀ hn0] at hkspec
    linarith
  have hkmin : 1 / n < ρ ^ (k - 1) := by
    have := Nat.find_min hex (show k - 1 < k by omega)
    push Not at this; exact this
  have hρk : ρ / n < ρ ^ k := by
    have : ρ ^ k = ρ * ρ ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this, div_eq_mul_one_div]
    exact mul_lt_mul_of_pos_left hkmin hρ0
  -- the power template
  set a := q0 ^ k with ha
  have ha0 : 0 < a := by positivity
  have has1 : a ^ (s - 1) = ρ ^ k := by
    have e1 : a ^ (s - 1) = q0 ^ ((k : ℝ) * (s - 1)) := by
      rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    have e2 : ρ ^ k = q0 ^ ((s - 1) * (k : ℝ)) := by
      rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    rw [e1, e2, mul_comm]
  have has : a ^ s = a * a ^ (s - 1) := by
    conv_lhs => rw [show s = 1 + (s - 1) by ring]
    rw [Real.rpow_add ha0, Real.rpow_one]
  have hqk : q (tpow F k) = a := q_tpow F k
  have hhk : h (tpow F k) = a ^ s := by
    have e3 : (q0 ^ s) ^ k = q0 ^ (s * (k : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    have e4 : a ^ s = q0 ^ ((k : ℝ) * s) := by
      rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    rw [h_tpow, hh, e3, e4, mul_comm]
  have hIk : hI (tpow F k) ≤ a := hqk ▸ hI_le_q _
  set m := ⌈4 * D⌉₊ + 1 with hm
  have hlab := labels_lower_bound hL (tpow F k) m
  rw [hqk, hhk] at hlab
  set M : ℝ := (m : ℝ) + 1 with hM
  have hMe : M = (⌈4 * D⌉₊ : ℝ) + 2 := by rw [hM, hm]; push_cast; ring
  have hM4 : 4 * D + 2 ≤ M := by rw [hMe]; linarith [Nat.le_ceil (4 * D)]
  have hM2 : 2 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  -- bounds on the error terms
  have e1 : ((n * n.choose 2 : ℕ) : ℝ) * a ^ s ≤ n ^ 2 * a / 2 := by
    have h1 := mul_choose_two_le n
    have h2 : a ^ (s - 1) ≤ 1 / n := has1 ▸ hkspec
    rw [has]
    calc ((n * n.choose 2 : ℕ) : ℝ) * (a * a ^ (s - 1)) ≤ ((n : ℝ) ^ 3 / 2) * (a * (1 / n)) := by
          gcongr
      _ = n ^ 2 * a / 2 := by field_simp
  have e2 : 2 * (I L : ℝ) * hI (tpow F k) ≤ 2 * (D * n ^ 2) * a := by
    have := hI_nonneg (tpow F k)
    gcongr
  have key : (n : ℝ) ^ 2 * a * (3 / (4 * M)) ≤ R L := by
    have hsum : (n : ℝ) ^ 2 * a / M - ((n * n.choose 2 : ℕ) : ℝ) * a ^ s / M ^ 4 -
        2 * (I L : ℝ) * hI (tpow F k) / M ^ 4 ≤ R L := hlab
    have hM4' : 0 < M ^ 4 := by positivity
    have t1 : ((n * n.choose 2 : ℕ) : ℝ) * a ^ s / M ^ 4 ≤ n ^ 2 * a / 2 / M ^ 4 := by gcongr
    have t2 : 2 * (I L : ℝ) * hI (tpow F k) / M ^ 4 ≤ 2 * (D * n ^ 2) * a / M ^ 4 := by gcongr
    have hcube : 2 + 8 * D ≤ M ^ 3 := by
      have hM2sq : 4 ≤ M ^ 2 := by nlinarith
      have : M ^ 3 = M * M ^ 2 := by ring
      nlinarith
    have t3 : n ^ 2 * a / 2 / M ^ 4 + 2 * (D * n ^ 2) * a / M ^ 4 ≤
        (n : ℝ) ^ 2 * a * (1 / (4 * M)) := by
      have hna : 0 ≤ (n : ℝ) ^ 2 * a := by positivity
      have e : (n : ℝ) ^ 2 * a / 2 / M ^ 4 + 2 * (D * n ^ 2) * a / M ^ 4 =
          (n : ℝ) ^ 2 * a * ((1 / 2 + 2 * D) / M ^ 4) := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ hna
      rw [div_le_div_iff₀ hM4' (by positivity)]
      calc (1 / 2 + 2 * D) * (4 * M) = (2 + 8 * D) * M := by ring
        _ ≤ M ^ 3 * M := mul_le_mul_of_nonneg_right hcube hM0.le
        _ = 1 * M ^ 4 := by ring
    have e5 : (n : ℝ) ^ 2 * a / M - n ^ 2 * a * (1 / (4 * M)) =
        (n : ℝ) ^ 2 * a * (3 / (4 * M)) := by
      field_simp; ring
    linarith only [hsum, t1, t2, t3, e5]
  -- `a ≥ q n^{-1/(s-1)}`
  have hlow : q0 / (n : ℝ) ^ (1 / (s - 1)) ≤ a := by
    have h1 : q0 ^ (s - 1) / n ≤ a ^ (s - 1) := by rw [has1]; exact hρk.le
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show 0 ≤ 1 / (s - 1) by positivity)
    rwa [Real.div_rpow (by positivity) hn0.le, ← Real.rpow_mul hq.le, ← Real.rpow_mul ha0.le,
      mul_one_div_cancel hs1.ne', Real.rpow_one, Real.rpow_one] at h2
  have hpow : (n : ℝ) ^ (2 - 1 / (s - 1)) = n ^ 2 / n ^ (1 / (s - 1)) := by
    rw [Real.rpow_sub hn0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow, ← hMe]
  calc 3 / (4 * M) * q0 * ((n : ℝ) ^ 2 / n ^ (1 / (s - 1)))
      = (n : ℝ) ^ 2 * (q0 / n ^ (1 / (s - 1))) * (3 / (4 * M)) := by ring
    _ ≤ (n : ℝ) ^ 2 * a * (3 / (4 * M)) := by gcongr
    _ ≤ R L := key

/-- **Exponent lower bound** (`LATIN-EXPONENT.md`, Section 2): for every `D ≥ 0` and `η > 0`, every
sufficiently large Latin square with at most `D n^2` intercalates has `R(L) ≥ n^{β - η}`. -/
theorem exponent_lower_bound (D η : ℝ) (hD : 0 ≤ D) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ L : Square n, IsLatin L → (I L : ℝ) ≤ D * n ^ 2 →
      (n : ℝ) ^ (beta - η) ≤ R L := by
  have h5 := five_le_sigma
  have hσ1 : 0 < sigma - 1 := by linarith
  set s0 := 1 + 1 / (1 / (sigma - 1) + η) with hs0
  have hs0σ : s0 < sigma := by
    have : 1 / (1 / (sigma - 1) + η) < sigma - 1 := by
      rw [div_lt_iff₀ (by positivity)]
      have : (sigma - 1) * (1 / (sigma - 1)) = 1 := by field_simp
      nlinarith
    linarith
  obtain ⟨r, ⟨X, Y, Z, _, _, _, F, hq, hq1, rfl⟩, hr⟩ :=
    exists_lt_of_lt_csSup ratios_nonempty hs0σ
  set s := Real.log (h F) / Real.log (q F) with hs
  have hs1 : 1 < s := by
    have : 0 < 1 / (1 / (sigma - 1) + η) := by positivity
    linarith
  have hgap : beta - η < 2 - 1 / (s - 1) := by
    have h1 : 1 / (1 / (sigma - 1) + η) < s - 1 := by linarith
    have h2 : 1 / (s - 1) < 1 / (sigma - 1) + η := by
      rw [div_lt_iff₀ (by linarith)]
      rw [div_lt_iff₀ (by positivity)] at h1
      linarith
    unfold beta; linarith
  have hl : Real.log (q F) < 0 := Real.log_neg hq hq1
  have hh : h F = q F ^ s := by
    have hl0 : Real.log (q F) ≠ 0 := hl.ne
    have e : Real.log (q F) * s = Real.log (h F) := by rw [hs]; field_simp
    rw [Real.rpow_def_of_pos hq, e, Real.exp_log (h_pos F hq)]
  set c := 3 / (4 * ((⌈4 * D⌉₊ : ℝ) + 2)) * q F with hc
  have hc0 : 0 < c := by positivity
  set g := 2 - 1 / (s - 1) - (beta - η) with hg
  have hg0 : 0 < g := by linarith
  -- `n^{-g} ≤ c` eventually
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-g)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hg0).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (gt_mem_nhds hc0), eventually_ge_atTop 2] with n hnc hn L hL hIL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have := template_lower F hq hq1 hs1 hh hD hn hL hIL
  have hsplit : (n : ℝ) ^ (2 - 1 / (s - 1)) = n ^ (beta - η) * n ^ g := by
    rw [← Real.rpow_add hn0]; congr 1; rw [hg]; ring
  have hng : 1 ≤ c * (n : ℝ) ^ g := by
    have : (n : ℝ) ^ (-g) = 1 / n ^ g := by rw [Real.rpow_neg hn0.le, one_div]
    rw [this, div_lt_iff₀ (by positivity)] at hnc
    linarith
  calc (n : ℝ) ^ (beta - η) ≤ (n : ℝ) ^ (beta - η) * (c * n ^ g) := by
        have := Real.rpow_nonneg hn0.le (beta - η)
        nlinarith
    _ = c * n ^ (2 - 1 / (s - 1)) := by rw [hsplit]; ring
    _ ≤ R L := this

/-! ## The finite optimization -/

/-- **Theorem 1 of `LATIN-PROFILE.md`, lower bound**: every Latin square of order `n` with at most
`n^2` intercalates has `R(L) ≥ n^2 P_n / 8`. -/
theorem profile_lower_bound {n : ℕ} {L : Square n} (hL : IsLatin L) (hIL : (I L : ℝ) ≤ n ^ 2) :
    (n : ℝ) ^ 2 * Pn n / 8 ≤ R L := by
  obtain ⟨F, hF, he⟩ := Pn_mem n
  rw [he]
  have hlab := labels_lower_bound hL F 3
  have hq := q_nonneg F
  have hh := h_nonneg F
  have hi := hI_nonneg F
  have hiq := hI_le_q F
  have h1 := mul_choose_two_le n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e1 : ((n * n.choose 2 : ℕ) : ℝ) * h F ≤ 12 * n ^ 2 * q F := by
    calc ((n * n.choose 2 : ℕ) : ℝ) * h F ≤ (n : ℝ) ^ 3 / 2 * h F := by gcongr
      _ = (n : ℝ) ^ 2 / 2 * (n * h F) := by ring
      _ ≤ (n : ℝ) ^ 2 / 2 * (24 * q F) := by gcongr
      _ = 12 * n ^ 2 * q F := by ring
  have e2 : 2 * (I L : ℝ) * hI F ≤ 2 * n ^ 2 * q F := by
    have := Nat.cast_nonneg (α := ℝ) (I L)
    calc 2 * (I L : ℝ) * hI F ≤ 2 * (n ^ 2) * q F := by gcongr
      _ = _ := by ring
  norm_num at hlab
  push_cast at e1
  linarith

end Erdos810TypicalLatin
