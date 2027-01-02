import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Field

/-! # The crossing kernels `P` and `Q`

PROOF §1, equations (3) and (5), define the kernels

* `P(i, j) = C(i+j, i) 2^{-i-j-1}` (the middle chain, one extra parent joins),
* `Q(i, j) = C(i+j-1, i-1) 2^{-i-j}` for `i ≥ 1`, `Q(0, 0) = 1` (critical geometric branching).

This file proves the exact identities of PROOF §§2–3 and §§9–10 and BOUNDARY §II that are purely
algebraic or series identities:

* both kernels are stochastic;
* equation (9): `∑_{i<r} P(i, r-1-i) = 1/2` and `∑_{i=1}^r Q(i, r-i) = 1/2`;
* the iterated generating functions (BOUNDARY §II, and equation (6) with `ρ = 1`), including the
  product formula `∏_{b=1}^t g_b(s) = 1/(1+t(1-s))`;
* equation (7): `P^t(j, 0) = (t+1)^{-1} (t/(t+1))^j`, hence `P^t(0,0) = 1/(t+1)` and the divergence
  of `∑_t P^t(0,0)` (divergence of the return series);
* the monotonicity of `Q(i, ·)` below `i` and the properties of the trial interval `I_r` (§§9–10);
* the two atoms of four-step bridges used in §7. -/

open Finset

namespace ErdosRevesOccupationCounts

/-- The kernel `P(i,j) = C(i+j, i) 2^{-i-j-1}` of the middle chain, equation (3). -/
noncomputable def P (i j : ℕ) : ℝ := ((i + j).choose i : ℝ) / 2 ^ (i + j + 1)

/-- The kernel `Q` of the outer chains, equation (5). -/
noncomputable def Q (i j : ℕ) : ℝ :=
  if i = 0 then (if j = 0 then 1 else 0) else ((i + j - 1).choose (i - 1) : ℝ) / 2 ^ (i + j)

lemma P_nonneg (i j : ℕ) : 0 ≤ P i j := by unfold P; positivity

lemma Q_nonneg (i j : ℕ) : 0 ≤ Q i j := by unfold Q; split_ifs <;> positivity

lemma Q_succ (m j : ℕ) : Q (m + 1) j = ((j + m).choose m : ℝ) / 2 ^ (m + 1 + j) := by
  simp only [Q, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rw [show m + 1 + j - 1 = j + m by omega]

lemma half_norm : ‖(1 / 2 : ℝ)‖ < 1 := by rw [Real.norm_eq_abs]; norm_num [abs_of_pos]

/-- `P` is stochastic. -/
theorem hasSum_P (i : ℕ) : HasSum (fun j => P i j) 1 := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one i half_norm).mul_left ((1 / 2 : ℝ) ^ (i + 1))
  convert h using 1
  · ext j; simp only [P, one_div_pow]; rw [add_comm i j]; field_simp; ring
  · rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; field_simp

/-- `Q` is stochastic. -/
theorem hasSum_Q (i : ℕ) : HasSum (fun j => Q i j) 1 := by
  rcases i with _ | m
  · simpa [Q] using hasSum_ite_eq 0 (1 : ℝ)
  · have h := (hasSum_choose_mul_geometric_of_norm_lt_one m half_norm).mul_left ((1 / 2 : ℝ) ^ (m + 1))
    convert h using 1
    · ext j; rw [Q_succ]; simp only [one_div_pow]; field_simp; ring
    · rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; field_simp

/-- **Equation (9), first half**: `∑_{i=0}^{r-1} P(i, r-1-i) = 1/2` for `r ≥ 1`. -/
theorem sum_P_diag (r : ℕ) (hr : 1 ≤ r) : ∑ i ∈ range r, P i (r - 1 - i) = 1 / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have : ∀ i ∈ range (k + 1), P i (k + 1 - 1 - i) = (k.choose i : ℝ) / 2 ^ (k + 1) := by
    intro i hi
    simp only [mem_range] at hi
    simp only [P]
    congr 2 <;> [congr 1; congr 1] <;> omega
  rw [sum_congr rfl this, ← sum_div, ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast; field_simp; ring

/-- **Equation (9), second half**: `∑_{i=1}^{r} Q(i, r-i) = 1/2` for `r ≥ 1`. -/
theorem sum_Q_diag (r : ℕ) (hr : 1 ≤ r) : ∑ i ∈ Icc 1 r, Q i (r - i) = 1 / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have e : Icc 1 (k + 1) = (range (k + 1)).map (addRightEmbedding 1) := by
    ext i; simp only [mem_Icc, mem_map, mem_range, addRightEmbedding_apply]
    constructor
    · intro h; exact ⟨i - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega
  rw [e, sum_map]
  have : ∀ i ∈ range (k + 1), Q ((addRightEmbedding 1) i) (k + 1 - (addRightEmbedding 1) i) =
      (k.choose i : ℝ) / 2 ^ (k + 1) := by
    intro i hi
    simp only [mem_range] at hi
    simp only [addRightEmbedding_apply, Q_succ]
    rw [show k + 1 - (i + 1) + i = k by omega, show i + 1 + (k + 1 - (i + 1)) = k + 1 by omega]
  rw [sum_congr rfl this, ← sum_div, ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast; field_simp; ring

/-! ## Iterated generating functions -/

/-- The offspring generating function with mean `ρ`, `F(z) = 1/(1 + ρ(1 - z))` (BOUNDARY §II);
`ρ = 1` gives `g(s) = 1/(2 - s)` of PROOF §2. -/
noncomputable def F (ρ z : ℝ) : ℝ := 1 / (1 + ρ * (1 - z))

/-- **BOUNDARY §II.** For `ρ ≥ 0` and `z ≤ 1`,
`1 - F^{∘s}(z) = ρ^s(1-z)/(1 + (ρ + ⋯ + ρ^s)(1-z))`. -/
theorem one_sub_F_iterate {ρ z : ℝ} (hρ : 0 ≤ ρ) (hz : z ≤ 1) (s : ℕ) :
    1 - (F ρ)^[s] z = ρ ^ s * (1 - z) / (1 + (∑ k ∈ Icc 1 s, ρ ^ k) * (1 - z)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', sum_Icc_succ_top (by omega)]
    have hw : 0 ≤ 1 - z := by linarith
    have hσ : 0 ≤ ∑ k ∈ Icc 1 s, ρ ^ k := sum_nonneg fun k _ => pow_nonneg hρ k
    have hD : 0 < 1 + (∑ k ∈ Icc 1 s, ρ ^ k) * (1 - z) := by positivity
    have hv : (F ρ)^[s] z = 1 - ρ ^ s * (1 - z) / (1 + (∑ k ∈ Icc 1 s, ρ ^ k) * (1 - z)) := by
      linarith
    have hD' : 0 < 1 + (∑ k ∈ Icc 1 s, ρ ^ k + ρ ^ (s + 1)) * (1 - z) := by positivity
    obtain ⟨v, hv'⟩ : ∃ v, v = ρ ^ s * (1 - z) / (1 + (∑ k ∈ Icc 1 s, ρ ^ k) * (1 - z)) := ⟨_, rfl⟩
    have hvD : v * (1 + (∑ k ∈ Icc 1 s, ρ ^ k) * (1 - z)) = ρ ^ s * (1 - z) := by
      rw [hv']; exact div_mul_cancel₀ _ hD.ne'
    have hv0 : 0 ≤ v := by rw [hv']; positivity
    rw [hv, F, ← hv', sub_sub_cancel]
    have h1 : 0 < 1 + ρ * v := by positivity
    have e : 1 - 1 / (1 + ρ * v) = ρ * v / (1 + ρ * v) := by field_simp; ring
    rw [e, div_eq_div_iff h1.ne' hD'.ne']
    linear_combination ρ * hvD

/-- `g(s) = 1/(2 - s)`, the critical geometric offspring generating function (PROOF §2). -/
noncomputable def g (s : ℝ) : ℝ := 1 / (2 - s)

lemma g_eq_F (s : ℝ) : g s = F 1 s := by simp only [g, F]; ring_nf

/-- **Equation (6), first part**: `g_t(s) = 1 - (1-s)/(1 + t(1-s))` for `s ≤ 1`. -/
theorem g_iterate {s : ℝ} (hs : s ≤ 1) (t : ℕ) :
    g^[t] s = 1 - (1 - s) / (1 + t * (1 - s)) := by
  have hg : g = F 1 := funext g_eq_F
  have h := one_sub_F_iterate (ρ := 1) (z := s) zero_le_one hs t
  simp only [one_pow, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one, one_mul]
    at h
  rw [hg]; linarith

/-- **Equation (6), product formula**: `∏_{b=1}^t g_b(s) = 1/(1 + t(1-s))` for `s ≤ 1`. -/
theorem prod_g_iterate {s : ℝ} (hs : s ≤ 1) (t : ℕ) :
    ∏ b ∈ Icc 1 t, g^[b] s = 1 / (1 + t * (1 - s)) := by
  have hw : 0 ≤ 1 - s := by linarith
  induction t with
  | zero => simp
  | succ t ih =>
    rw [prod_Icc_succ_top (by omega), ih, g_iterate hs]
    have h1 : 0 < 1 + (t : ℝ) * (1 - s) := by positivity
    have h2 : 0 < 1 + ((t + 1 : ℕ) : ℝ) * (1 - s) := by positivity
    field_simp
    push_cast
    ring

/-! ## Powers of `P` and equation (7) -/

/-- The `t`-step transition probabilities `P^t(i, j)`. -/
noncomputable def Ppow : ℕ → ℕ → ℕ → ℝ
  | 0, i, j => if i = j then 1 else 0
  | t + 1, i, j => ∑' k, P i k * Ppow t k j

/-- **Equation (7)**: `P^t(j, 0) = (t+1)^{-1} (t/(t+1))^j`. -/
theorem Ppow_zero_right (t j : ℕ) :
    Ppow t j 0 = 1 / (t + 1) * ((t : ℝ) / (t + 1)) ^ j := by
  induction t generalizing j with
  | zero => rcases j with _ | j <;> simp [Ppow]
  | succ t ih =>
    simp only [Ppow, ih]
    set q : ℝ := (t : ℝ) / (2 * (t + 1))
    have hq : ‖q‖ < 1 := by
      rw [Real.norm_eq_abs, abs_lt]; constructor
      · have : 0 ≤ q := by positivity
        linarith
      · rw [div_lt_one (by positivity)]; linarith
    have hs := tsum_choose_mul_geometric_of_norm_lt_one j hq
    have key : ∀ k, P j k * (1 / (t + 1) * ((t : ℝ) / (t + 1)) ^ k) =
        (1 / 2) ^ (j + 1) / (t + 1) * (((k + j).choose j : ℕ) * q ^ k) := by
      intro k
      simp only [P, q]
      rw [add_comm j k]
      simp only [div_pow, mul_pow, one_pow, pow_succ, pow_add]
      field_simp
    rw [tsum_congr key, tsum_mul_left, hs]
    have h1 : (1 : ℝ) - q = (t + 2) / (2 * (t + 1)) := by simp only [q]; field_simp; ring
    rw [h1]
    push_cast
    simp only [div_pow, mul_pow, one_pow, pow_succ]
    field_simp
    ring

/-- `P^t(0, 0) = 1/(t+1)`, including `t = 0`. -/
theorem Ppow_zero_zero (t : ℕ) : Ppow t 0 0 = 1 / (t + 1) := by
  simp [Ppow_zero_right]

/-- The return probabilities of `P` are not summable, the input to the recurrence argument of PROOF §2
(that step is not formalized). -/
theorem not_summable_Ppow_zero_zero : ¬ Summable fun t => Ppow t 0 0 := by
  simp only [Ppow_zero_zero]
  have := Real.not_summable_one_div_natCast
  intro h
  apply this
  exact (summable_nat_add_iff 1).1 (by simpa [Nat.cast_add, Nat.cast_one] using h)

/-! ## The trial interval of §§9–10 -/

/-- **§10, ratio argument.** For `j + 2 ≤ i`, `Q(i, j) ≤ Q(i, j + 1)`: from any `i > h` the
probabilities `Q(i, j)` are nondecreasing for `0 ≤ j ≤ h`. -/
theorem Q_mono {i j : ℕ} (h : j + 2 ≤ i) : Q i j ≤ Q i (j + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  rw [Q_succ, Q_succ]
  have hc := Nat.choose_mul_succ_eq (j + m) m
  have e1 : j + m + 1 - m = j + 1 := by omega
  rw [e1] at hc
  have hc' : ((j + m).choose m : ℝ) * (j + m + 1) = ((j + m + 1).choose m : ℝ) * (j + 1) := by
    exact_mod_cast hc
  rw [show j + 1 + m = j + m + 1 by ring, div_le_div_iff₀ (by positivity) (by positivity),
    show m + 1 + (j + 1) = m + 1 + j + 1 by ring, pow_succ]
  have hm : (2 : ℝ) * (j + 1) ≤ j + m + 1 := by
    have : (j : ℝ) + 2 ≤ m + 1 := by exact_mod_cast h
    linarith
  have hpos : (0 : ℝ) ≤ ((j + m).choose m : ℝ) := by positivity
  have hpow : (0 : ℝ) < 2 ^ (m + 1 + j) := by positivity
  have : ((j + m).choose m : ℝ) * 2 ≤ ((j + m + 1).choose m : ℝ) := by
    have hj : (0 : ℝ) < j + 1 := by positivity
    nlinarith
  nlinarith

/-- The trial interval `I_r = [⌈r/4⌉, ⌊3r/4⌋]` (§9), written with natural division. -/
def trialInterval (r : ℕ) : Finset ℕ := Icc ((r + 3) / 4) (3 * r / 4)

/-- `I_r` is nonempty for `r ≥ 2`. -/
theorem trialInterval_nonempty {r : ℕ} (hr : 2 ≤ r) : (trialInterval r).Nonempty :=
  ⟨(r + 3) / 4, by simp only [trialInterval, mem_Icc]; omega⟩

/-- `I_r` is closed under `i ↦ r - i`. -/
theorem trialInterval_symm {r i : ℕ} (hi : i ∈ trialInterval r) : r - i ∈ trialInterval r := by
  simp only [trialInterval, mem_Icc] at hi ⊢; omega

/-- With `h = ⌊3r/4⌋`, `|I_r|/(h + 1) ≥ 1/3` for `r ≥ 2` (§10). -/
theorem trialInterval_card {r : ℕ} (hr : 2 ≤ r) : 3 * (trialInterval r).card ≥ 3 * r / 4 + 1 := by
  simp only [trialInterval, Nat.card_Icc]; omega

/-! ## Four-step bridges (§7) -/

/-- Position after `t ≤ 4` steps of a four-step word, relative to the start. -/
def wordPos (w : Fin 4 → Bool) (t : ℕ) : ℤ :=
  ∑ i : Fin 4, if (i : ℕ) < t then (if w i then 1 else -1) else 0

/-- The four-step words returning to their start. -/
def bridges : Finset (Fin 4 → Bool) := Finset.univ.filter fun w => wordPos w 4 = 0

/-- The number of interior visits (times `1, 2, 3`) to the site at offset `d` from the start. -/
def interiorVisits (w : Fin 4 → Bool) (d : ℤ) : ℕ := ((Icc 1 3).filter fun t => wordPos w t = d).card

/-- **§7.** There are six returning four-step words. From `a` (offset `0`), `++--` has no interior
visit to `a` and `+-+-` has one; from `a + 1` (offset `-1` for the site `a`), `++--` has none and
`-++-` has one. Hence each of the atoms `0` and `1` has mass at least `1/6` in both cases. -/
theorem bridge_atoms :
    bridges.card = 6 ∧
    (![true, true, false, false] ∈ bridges ∧ interiorVisits ![true, true, false, false] 0 = 0) ∧
    (![true, false, true, false] ∈ bridges ∧ interiorVisits ![true, false, true, false] 0 = 1) ∧
    (interiorVisits ![true, true, false, false] (-1) = 0) ∧
    (![false, true, true, false] ∈ bridges ∧ interiorVisits ![false, true, true, false] (-1) = 1) := by
  decide

end ErdosRevesOccupationCounts
