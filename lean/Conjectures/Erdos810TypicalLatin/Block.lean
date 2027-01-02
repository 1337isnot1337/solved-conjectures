import Conjectures.Erdos810TypicalLatin.Labels
import Conjectures.Erdos810TypicalLatin.Cyclic

/-!
# The block construction: `R(L) ≥ n^{7/4} exp(-C √log n)` when `I(L) ≤ n^{11/4}`

Section 1 of `LATIN-DEVIATIONS.md`.  Label rows, columns and symbols independently and uniformly
in `ℤ/tℤ` and keep the cell `(i, j)` with symbol `s` when `v_j - u_i = w_s ∈ D` for a
progression-free `D`.  This is the template `cyc D`, so by `q_cyc`, `h_cyc`, `hI_cyc` and the
selection bound `labels_lower_bound` (without thinning)

`R(L) ≥ n^2 d/t^2 - n C(n,2) d/t^6 - 2 I(L) d/t^5`     (`block_bound`).

With `t = 3 ⌈n^{1/4}⌉` and Behrend's sets this gives `block_lower_bound`.
-/

namespace Erdos810TypicalLatin

open Finset LatinSquareSymbolCoverage Real

variable {n : ℕ}

/-- **Block construction, exact form.** For every Latin square `L`, every `t ≥ 1` and every
progression-free `D ⊆ ℤ/tℤ` of size `d`,
`n^2 d/t^2 - n C(n,2) d/t^6 - 2 I(L) d/t^5 ≤ R(L)`. -/
theorem block_bound {L : Square n} (hL : IsLatin L) (t : ℕ) [NeZero t] (D : Finset (ZMod t))
    (hD : ThreeAPFree (D : Set (ZMod t))) :
    (n : ℝ) ^ 2 * D.card / (t : ℝ) ^ 2 - (n * n.choose 2 : ℕ) * D.card / (t : ℝ) ^ 6 -
      2 * (I L : ℝ) * D.card / (t : ℝ) ^ 5 ≤ R L := by
  have := labels_lower_bound hL (cyc D) 0
  rw [q_cyc, h_cyc D hD, hI_cyc D hD, ZMod.card] at this
  simpa [mul_div_assoc] using this

/-- `n C(n,2) ≤ n^3/2`. -/
lemma mul_choose_two_le (n : ℕ) : ((n * n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 / 2 := by
  rw [Nat.choose_two_right]
  have h2 : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le _ _
  have h3 : ((n * (n - 1) / 2 : ℕ) : ℝ) * 2 ≤ (n : ℝ) * n := by
    have : (n * (n - 1) : ℕ) ≤ n * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h4 : ((2 * (n * (n - 1) / 2) : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by
      exact_mod_cast h2.trans this
    push_cast at h4; linarith
  push_cast
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- **Block construction** (`LATIN-DEVIATIONS.md`, Theorem, lower bound): for all large `n`, every
Latin square of order `n` with at most `n^{11/4}` intercalates has
`R(L) ≥ n^{7/4} exp(-10 √log n)`. -/
theorem block_lower_bound : ∀ᶠ n : ℕ in Filter.atTop, ∀ L : Square n, IsLatin L →
    (I L : ℝ) ≤ (n : ℝ) ^ ((11 : ℝ) / 4) →
    (n : ℝ) ^ ((7 : ℝ) / 4) * exp (-10 * √(log n)) ≤ R L := by
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn L hL hI
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set r : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4) with hr
  have hr0 : 0 < r := by positivity
  have hr4 : r ^ 4 = n := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hr1 : 1 ≤ r := Real.one_le_rpow (by linarith) (by norm_num)
  set N : ℕ := ⌈r⌉₊ with hN
  have hNr : r ≤ N := Nat.le_ceil r
  have hNr' : (N : ℝ) < r + 1 := Nat.ceil_lt_add_one hr0.le
  have hN1 : 1 ≤ N := by exact_mod_cast hr1.trans hNr
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have : NeZero (3 * N) := ⟨by omega⟩
  obtain ⟨D, hD, hDc⟩ := exists_apFree_zmod (3 * N) N (le_refl _)
  have hb := block_bound hL (3 * N) D hD
  set d : ℝ := (D.card : ℝ) with hd
  have hroth : (N : ℝ) * exp (-4 * √(log N)) ≤ d := by
    rw [hd, hDc]; exact Behrend.roth_lower_bound
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hroth
  set t : ℝ := ((3 * N : ℕ) : ℝ) with ht
  have ht3 : t = 3 * N := by rw [ht]; push_cast; ring
  have htr : 3 * r ≤ t := by rw [ht3]; linarith
  have ht0 : 0 < t := by linarith
  -- the two error terms
  have hI' : (I L : ℝ) ≤ n ^ 2 * r ^ 3 := by
    have : (n : ℝ) ^ ((11 : ℝ) / 4) = n ^ 2 * r ^ 3 := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le,
        ← Real.rpow_add hn0]
      norm_num
    rw [← this]; exact hI
  have e1 : ((n * n.choose 2 : ℕ) : ℝ) * d / t ^ 6 ≤ (n ^ 2 * d / t ^ 2) / 162 := by
    have h1 := mul_choose_two_le n
    have ht4 : 81 * (n : ℝ) ≤ t ^ 4 := by
      have : (3 * r) ^ 4 ≤ t ^ 4 := by gcongr
      nlinarith
    calc ((n * n.choose 2 : ℕ) : ℝ) * d / t ^ 6 ≤ ((n : ℝ) ^ 3 / 2) * d / t ^ 6 := by gcongr
      _ = n ^ 2 * d / t ^ 2 * (n / (2 * t ^ 4)) := by field_simp
      _ ≤ n ^ 2 * d / t ^ 2 * (1 / 162) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      _ = _ := by ring
  have e2 : 2 * (I L : ℝ) * d / t ^ 5 ≤ (n ^ 2 * d / t ^ 2) * (2 / 27) := by
    have ht3' : 27 * r ^ 3 ≤ t ^ 3 := by
      have : (3 * r) ^ 3 ≤ t ^ 3 := by gcongr
      nlinarith
    calc 2 * (I L : ℝ) * d / t ^ 5 ≤ 2 * (n ^ 2 * r ^ 3) * d / t ^ 5 := by gcongr
      _ = n ^ 2 * d / t ^ 2 * (2 / 27) * (27 * r ^ 3 / t ^ 3) := by field_simp
      _ ≤ n ^ 2 * d / t ^ 2 * (2 / 27) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by positivity)]; exact ht3'
      _ = _ := by ring
  have hmain : n ^ 2 * d / t ^ 2 / 2 ≤ (R L : ℝ) := by
    have : (n : ℝ) ^ 2 * d / t ^ 2 - ((n * n.choose 2 : ℕ) : ℝ) * d / t ^ 6 -
        2 * (I L : ℝ) * d / t ^ 5 ≤ R L := hb
    have hpos : 0 ≤ n ^ 2 * d / t ^ 2 := by positivity
    linarith
  -- comparison with `n^{7/4} exp(-10 √log n)`
  have hN2 : (N : ℝ) ≤ 2 * r := by linarith
  have hlogN : log N ≤ log n := by
    apply Real.log_le_log hNpos
    have : 2 * r ≤ r ^ 4 := by
      have h8 : (2 : ℝ) ≤ r ^ 3 := by
        by_contra hc
        push Not at hc
        have h1 : r ^ 4 < 2 * r := by nlinarith
        have h2 : 3 / 2 < r := by nlinarith
        have h3 : (3 / 2 : ℝ) ^ 3 < r ^ 3 := pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
        linarith
      nlinarith
    linarith [hr4]
  have hsq : √(log N) ≤ √(log n) := Real.sqrt_le_sqrt hlogN
  have hlog1 : 1 ≤ log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have := Real.exp_one_lt_d9
    linarith
  have hs1 : 1 ≤ √(log n) := by rw [Real.one_le_sqrt]; exact hlog1
  have h74 : (n : ℝ) ^ ((7 : ℝ) / 4) = n ^ 2 / r := by
    rw [hr, eq_div_iff hr0.ne', ← Real.rpow_natCast, ← Real.rpow_add hn0]
    norm_num
  have hexp : exp (-10 * √(log n)) * 36 ≤ exp (-4 * √(log N)) := by
    have h6 : (36 : ℝ) ≤ exp (6 * √(log n)) := by
      have he : (2 : ℝ) ≤ exp 1 := by have := Real.add_one_le_exp 1; linarith
      have : exp 6 ≤ exp (6 * √(log n)) := Real.exp_le_exp.2 (by linarith)
      have h64 : (64 : ℝ) ≤ exp 6 := by
        have : exp 6 = exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        calc (64 : ℝ) = 2 ^ 6 := by norm_num
          _ ≤ exp 1 ^ 6 := by gcongr
      linarith
    calc exp (-10 * √(log n)) * 36 ≤ exp (-10 * √(log n)) * exp (6 * √(log n)) := by gcongr
      _ = exp (-4 * √(log n)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ exp (-4 * √(log N)) := Real.exp_le_exp.2 (by linarith)
  rw [h74]
  calc (n : ℝ) ^ 2 / r * exp (-10 * √(log n))
      = n ^ 2 * (exp (-10 * √(log n)) * 36) / (36 * r) := by field_simp
    _ ≤ n ^ 2 * exp (-4 * √(log N)) / (36 * r) := by gcongr
    _ = n ^ 2 * (N * exp (-4 * √(log N))) / (N * (36 * r)) := by field_simp
    _ ≤ n ^ 2 * d / (N * (36 * r)) := by gcongr
    _ ≤ n ^ 2 * d / t ^ 2 / 2 := by
        rw [div_div, div_le_div_iff_of_pos_left (by positivity) (by positivity) (by positivity)]
        rw [ht3]
        nlinarith
    _ ≤ R L := hmain

end Erdos810TypicalLatin
