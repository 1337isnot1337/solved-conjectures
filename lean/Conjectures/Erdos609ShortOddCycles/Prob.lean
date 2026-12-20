import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Erdős 609: choosing the random weights

Sections 2 and 3 of `results/erdos-609-short-odd-cycles/PROOF.md` use independent weights
with tail `t^{-1/2}`.  Here the weights take the values `4^j`, `0 ≤ j ≤ J`, with
`P(level ≥ j) = 2^{-j}`, and the probabilistic method is carried out with finite weighted
sums.  The main result is `exists_levels`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Erdos609ShortOddCycles

open Finset Real

/-- Probability of level `j` among `0, …, J`. -/
noncomputable def wt (J j : ℕ) : ℝ := if j < J then (1 / 2) ^ (j + 1) else (1 / 2) ^ J

theorem wt_nonneg (J j : ℕ) : 0 ≤ wt J j := by unfold wt; split_ifs <;> positivity

theorem wt_le (J j : ℕ) (hj : j ≤ J) : wt J j ≤ (1 / 2) ^ j := by
  unfold wt
  split_ifs with h
  · rw [pow_succ]; have : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
    linarith
  · have : j = J := le_antisymm hj (not_lt.mp h)
    subst this; rfl

theorem tail_aux (j0 : ℕ) : ∀ J, j0 ≤ J →
    ∑ j ∈ range J, (if j0 ≤ j then ((1 : ℝ) / 2) ^ (j + 1) else 0) = (1 / 2) ^ j0 - (1 / 2) ^ J := by
  intro J hJ
  induction J, hJ using Nat.le_induction with
  | base =>
    rw [sub_self]
    exact Finset.sum_eq_zero fun j hj => by
      simp [Finset.mem_range.mp hj, not_le.mpr (Finset.mem_range.mp hj)]
  | succ J hJ ih =>
    rw [Finset.sum_range_succ, ih, ite_eq_left hJ, pow_succ]
    ring

/-- `P(level ≥ j0) = 2^{-j0}`. -/
theorem tail_sum (J j0 : ℕ) (h : j0 ≤ J) :
    ∑ j ∈ range (J + 1), (if j0 ≤ j then wt J j else 0) = (1 / 2) ^ j0 := by
  rw [Finset.sum_range_succ, ite_eq_left h]
  have : ∀ j ∈ range J, (if j0 ≤ j then wt J j else 0) =
      (if j0 ≤ j then ((1 : ℝ) / 2) ^ (j + 1) else 0) := by
    intro j hj
    simp [wt, Finset.mem_range.mp hj]
  rw [Finset.sum_congr rfl this, tail_aux j0 J h]
  simp [wt]

theorem wt_sum (J : ℕ) : ∑ j ∈ range (J + 1), wt J j = 1 := by
  have := tail_sum J 0 (Nat.zero_le J)
  simpa using this

/-- Lower bound for the probability that `2^j ρ > 1`. -/
theorem tail_lb (J : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ρ / 2 - (1 / 2) ^ J ≤ ∑ j ∈ range (J + 1), (if 1 < 2 ^ j * ρ then wt J j else 0) := by
  have hS0 : 0 ≤ ∑ j ∈ range (J + 1), (if 1 < 2 ^ j * ρ then wt J j else 0) :=
    Finset.sum_nonneg fun j _ => by split_ifs; exacts [wt_nonneg J j, le_refl 0]
  rcases hρ0.eq_or_lt with h | hρ
  · subst h; have : (0 : ℝ) ≤ (1 / 2) ^ J := by positivity
    linarith
  have hex : ∃ n : ℕ, 1 < 2 ^ n * ρ := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ρ) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, by rwa [div_lt_iff₀ hρ] at hn⟩
  classical
  set j0 := Nat.find hex with hj0
  have hspec : 1 < 2 ^ j0 * ρ := Nat.find_spec hex
  have hj0pos : 0 < j0 := by
    rcases Nat.eq_zero_or_pos j0 with h | h
    · rw [h] at hspec; simp at hspec; linarith
    · exact h
  have hmin : 2 ^ (j0 - 1) * ρ ≤ 1 := by
    have := Nat.find_min hex (show j0 - 1 < j0 by omega)
    exact not_lt.mp this
  have hρle : ρ / 2 ≤ (1 / 2) ^ j0 := by
    have h2 : (2 : ℝ) ^ j0 = 2 * 2 ^ (j0 - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [one_div_pow, le_div_iff₀ (by positivity), h2]
    nlinarith
  by_cases hJ : j0 ≤ J
  · have hmono : ∀ j ∈ range (J + 1), (if j0 ≤ j then wt J j else 0) ≤
        (if 1 < 2 ^ j * ρ then wt J j else 0) := by
      intro j _
      by_cases hj : j0 ≤ j
      · have : 1 < 2 ^ j * ρ := by
          have : (2 : ℝ) ^ j0 ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
          nlinarith
        simp [hj, this]
      · simp only [hj, ite_false]; split_ifs; exacts [wt_nonneg J j, le_refl 0]
    have := Finset.sum_le_sum hmono
    rw [tail_sum J j0 hJ] at this
    have : (0 : ℝ) ≤ (1 / 2) ^ J := by positivity
    linarith
  · have : ((1 : ℝ) / 2) ^ j0 ≤ (1 / 2) ^ J :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith

/-- `∑_{2^j ρ ≤ 1} 2^j ρ ≤ 2`. -/
theorem geom_small (ρ : ℝ) (hρ : 0 ≤ ρ) : ∀ n : ℕ,
    ∑ j ∈ range n, (if 2 ^ j * ρ ≤ 1 then (2 : ℝ) ^ j * ρ else 0) ≤ 2 ∧
    ∑ j ∈ range n, (if 2 ^ j * ρ ≤ 1 then (2 : ℝ) ^ j * ρ else 0) ≤ 2 ^ n * ρ := by
  intro n
  induction n with
  | zero => simp; positivity
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    by_cases h : 2 ^ n * ρ ≤ 1
    · rw [ite_eq_left h]; constructor <;> nlinarith [ih.1, ih.2]
    · rw [ite_eq_right h]; constructor
      · linarith [ih.1]
      · have : 0 ≤ 2 ^ n * ρ := by positivity
        nlinarith [ih.2]

theorem exp_small (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : exp (t / 10) ≤ 1 + t / 8 := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 / 10 : ℝ))
    (by linarith : 0 ≤ 1 - t) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at hconv
  have he : exp (1 / 10) ≤ 10 / 9 := by
    have := exp_bound_div_one_sub_of_interval' (by norm_num : (0 : ℝ) < 1 / 10)
      (by norm_num)
    norm_num at this ⊢; linarith
  have : t * (1 / 10) = t / 10 := by ring
  rw [this] at hconv
  nlinarith

/-- The factor of a centre other than the maximizing one. -/
theorem factor_bound (J : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∑ j ∈ range (J + 1), wt J j * (if 2 ^ j * ρ ≤ 1 then exp ((2 ^ j * ρ) ^ 2 / 10) else 0) ≤
      exp (-(ρ / 4) + (1 / 2) ^ J) := by
  by_cases hρ1 : 1 < ρ
  · have : ∀ j ∈ range (J + 1),
        wt J j * (if 2 ^ j * ρ ≤ 1 then exp ((2 ^ j * ρ) ^ 2 / 10) else 0) = 0 := by
      intro j _
      have : ¬ (2 ^ j * ρ ≤ 1) := by
        have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      simp [this]
    rw [Finset.sum_congr rfl this, Finset.sum_const_zero]
    exact (exp_pos _).le
  push Not at hρ1
  have h1 : ∀ j ∈ range (J + 1),
      wt J j * (if 2 ^ j * ρ ≤ 1 then exp ((2 ^ j * ρ) ^ 2 / 10) else 0) ≤
      (wt J j - (if 1 < 2 ^ j * ρ then wt J j else 0)) +
        (1 / 8) * (ρ * (if 2 ^ j * ρ ≤ 1 then (2 : ℝ) ^ j * ρ else 0)) := by
    intro j hj
    have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases h : 2 ^ j * ρ ≤ 1
    · have hnot : ¬ (1 < 2 ^ j * ρ) := not_lt.mpr h
      simp only [h, hnot, ite_true, ite_false, sub_zero]
      have h0 : 0 ≤ 2 ^ j * ρ := by positivity
      have hsq : (2 ^ j * ρ) ^ 2 ≤ 1 := by nlinarith
      have := exp_small ((2 ^ j * ρ) ^ 2) (by positivity) hsq
      have hw := wt_le J j hjJ
      have hw0 := wt_nonneg J j
      have key : wt J j * (2 ^ j * ρ) ^ 2 ≤ ρ * (2 ^ j * ρ) := by
        have hw2 : wt J j * 2 ^ j ≤ 1 := by
          calc wt J j * 2 ^ j ≤ (1 / 2) ^ j * 2 ^ j :=
                mul_le_mul_of_nonneg_right hw (by positivity)
            _ = 1 := by rw [← mul_pow]; norm_num
        have e : wt J j * (2 ^ j * ρ) ^ 2 = (wt J j * 2 ^ j) * (ρ * (2 ^ j * ρ)) := by ring
        rw [e]
        exact mul_le_of_le_one_left (by positivity) hw2
      nlinarith
    · have hlt : 1 < 2 ^ j * ρ := lt_of_not_ge h
      simp [h, hlt]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, wt_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 := (geom_small ρ hρ (J + 1)).1
  have h3 := tail_lb J hρ hρ1
  have h4 : 1 - ρ / 4 + (1 / 2) ^ J ≤ exp (-(ρ / 4) + (1 / 2) ^ J) := by
    have := add_one_le_exp (-(ρ / 4) + (1 / 2) ^ J); linarith
  nlinarith

/-- `e^{-y} ≤ 2/(1+y)²` for `y ≥ 0`. -/
theorem exp_neg_le (y : ℝ) (hy : 0 ≤ y) : exp (-y) ≤ 2 / (1 + y) ^ 2 := by
  have h := quadratic_le_exp_of_nonneg hy
  rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos y) (by positivity)]
  nlinarith

/-- Summation over the level of the maximizing centre. -/
theorem level_sum (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    ∑ s ∈ range n, ((1 : ℝ) / 2) ^ s * exp (-(R * (1 / 2) ^ s)) ≤ 4 / (1 + R) := by
  have hterm : ∀ s : ℕ, ((1 : ℝ) / 2) ^ s * exp (-(R * (1 / 2) ^ s)) ≤
      4 * (1 / ((2 : ℝ) ^ s + R) - 1 / (2 ^ (s + 1) + R)) := by
    intro s
    have ht : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
    have h1 := exp_neg_le (R * (1 / 2) ^ s) (by positivity)
    have h2 : ((1 : ℝ) / 2) ^ s * (2 / (1 + R * (1 / 2) ^ s) ^ 2) =
        2 * 2 ^ s / (2 ^ s + R) ^ 2 := by
      rw [one_div_pow]
      field_simp
    have h3 : 2 * (2 : ℝ) ^ s / (2 ^ s + R) ^ 2 ≤
        4 * (1 / ((2 : ℝ) ^ s + R) - 1 / (2 ^ (s + 1) + R)) := by
      rw [pow_succ (2 : ℝ) s]
      rw [div_le_iff₀ (by positivity)]
      have hpos1 : 0 < (2 : ℝ) ^ s + R := by positivity
      have hpos2 : 0 < (2 : ℝ) ^ s * 2 + R := by positivity
      have : 4 * (1 / ((2 : ℝ) ^ s + R) - 1 / (2 ^ s * 2 + R)) =
          4 * 2 ^ s / ((2 ^ s + R) * (2 ^ s * 2 + R)) := by
        field_simp; ring
      rw [this, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have hx := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ s) hpos1.le) hR
      nlinarith [hx]
    calc ((1 : ℝ) / 2) ^ s * exp (-(R * (1 / 2) ^ s)) ≤
          ((1 : ℝ) / 2) ^ s * (2 / (1 + R * (1 / 2) ^ s) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ _ := by rw [h2]; exact h3
  refine (Finset.sum_le_sum fun s _ => hterm s).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun s => 1 / ((2 : ℝ) ^ s + R)) n]
  simp only [pow_zero]
  have : 0 ≤ 1 / ((2 : ℝ) ^ n + R) := by positivity
  have : 4 * (1 / (1 + R) - 1 / (2 ^ n + R)) ≤ 4 * (1 / (1 + R)) := by linarith
  calc _ ≤ 4 * (1 / (1 + R)) := this
    _ = 4 / (1 + R) := by ring

section Row

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Y = ∑_z w_z / max_z w_z` with `w_z = (2^{ξ z} μ z)²`; the weights are `X_z = 4^{ξ z}`. -/
noncomputable def Yf [Nonempty V] (J : ℕ) (μ : V → ℝ) (ξ : V → Fin (J + 1)) : ℝ :=
  (∑ z, (2 ^ (ξ z : ℕ) * μ z) ^ 2) /
    univ.sup' univ_nonempty (fun z => (2 ^ (ξ z : ℕ) * μ z) ^ 2)

/-- Probability weight of a configuration of levels. -/
noncomputable def W (J : ℕ) (ξ : V → Fin (J + 1)) : ℝ := ∏ z, wt J (ξ z)

theorem W_nonneg (J : ℕ) (ξ : V → Fin (J + 1)) : 0 ≤ W J ξ :=
  Finset.prod_nonneg fun _ _ => wt_nonneg _ _

/-- Independence of the levels at different centres. -/
theorem sum_W_prod (J : ℕ) (g : V → Fin (J + 1) → ℝ) :
    ∑ ξ : V → Fin (J + 1), W J ξ * ∏ z, g z (ξ z) = ∏ z, ∑ j : Fin (J + 1), wt J j * g z j := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [W, ← Finset.prod_mul_distrib]

theorem sum_fin_wt (J : ℕ) : ∑ j : Fin (J + 1), wt J j = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => wt J j) (J + 1)]
  exact wt_sum J

theorem sum_W (J : ℕ) : ∑ ξ : V → Fin (J + 1), W J ξ = 1 := by
  have := sum_W_prod (V := V) J (fun _ _ => 1)
  simp only [Finset.prod_const_one, mul_one, sum_fin_wt] at this
  simpa using this

/-- The integrand used for a fixed maximizing centre `z0` at level `s`. -/
noncomputable def H (J : ℕ) (μ : V → ℝ) (z0 : V) (s : Fin (J + 1)) (z : V)
    (j : Fin (J + 1)) : ℝ :=
  (if z = z0 then (if j = s then 1 else 0) else 1) *
    (if 2 ^ (j : ℕ) * μ z ≤ 2 ^ (s : ℕ) * μ z0 then
      exp ((2 ^ (j : ℕ) * μ z) ^ 2 / (10 * (2 ^ (s : ℕ) * μ z0) ^ 2)) else 0)

theorem H_nonneg (J : ℕ) (μ : V → ℝ) (z0 : V) (s : Fin (J + 1)) (z : V) (j : Fin (J + 1)) :
    0 ≤ H J μ z0 s z j := by
  unfold H
  apply mul_nonneg
  · split_ifs <;> norm_num
  · split_ifs
    · exact (exp_pos _).le
    · exact le_refl 0

theorem pointwise [Nonempty V] (J : ℕ) (μ : V → ℝ) (hμ0 : ∀ z, 0 ≤ μ z) (x0 : V)
    (hx0 : 0 < μ x0) (ξ : V → Fin (J + 1)) :
    exp (Yf J μ ξ / 10) ≤
      ∑ z0 ∈ univ.filter (fun z => 0 < μ z), ∑ s : Fin (J + 1), ∏ z, H J μ z0 s z (ξ z) := by
  set a : V → ℝ := fun z => 2 ^ (ξ z : ℕ) * μ z with ha
  have ha0 : ∀ z, 0 ≤ a z := fun z => mul_nonneg (by positivity) (hμ0 z)
  obtain ⟨z1, -, hz1⟩ := Finset.exists_mem_eq_sup' univ_nonempty (fun z => a z ^ 2)
  have hle : ∀ z, a z ≤ a z1 := by
    intro z
    have h : a z ^ 2 ≤ a z1 ^ 2 := by
      rw [← hz1]; exact Finset.le_sup' (fun z => a z ^ 2) (Finset.mem_univ z)
    exact (pow_le_pow_iff_left₀ (ha0 z) (ha0 z1) two_ne_zero).mp h
  have hax0 : 0 < a x0 := mul_pos (by positivity) hx0
  have ha1 : 0 < a z1 := lt_of_lt_of_le hax0 (hle x0)
  have hμ1 : 0 < μ z1 := by
    have : 0 < 2 ^ (ξ z1 : ℕ) * μ z1 := ha1
    exact pos_of_mul_pos_right this (by positivity)
  have hterm : ∏ z, H J μ z1 (ξ z1) z (ξ z) = exp (Yf J μ ξ / 10) := by
    have hH : ∀ z, H J μ z1 (ξ z1) z (ξ z) = exp (a z ^ 2 / (10 * a z1 ^ 2)) := by
      intro z
      unfold H
      have h1 : (if z = z1 then (if ξ z = ξ z1 then (1 : ℝ) else 0) else 1) = 1 := by
        by_cases hz : z = z1
        · subst hz; simp
        · simp [hz]
      rw [h1, one_mul, ite_eq_left (hle z)]
    simp only [hH]
    rw [← Real.exp_sum]
    congr 1
    unfold Yf
    rw [show univ.sup' univ_nonempty (fun z => (2 ^ (ξ z : ℕ) * μ z) ^ 2) = a z1 ^ 2 from hz1,
      ← Finset.sum_div]
    field_simp
    simp [ha, mul_pow]
  rw [← hterm]
  have hmem : z1 ∈ univ.filter (fun z => 0 < μ z) := by simp [hμ1]
  refine le_trans ?_ (Finset.single_le_sum (f := fun z0 => ∑ s : Fin (J + 1),
    ∏ z, H J μ z0 s z (ξ z)) (fun z0 _ => Finset.sum_nonneg fun s _ =>
      Finset.prod_nonneg fun z _ => H_nonneg _ _ _ _ _ _) hmem)
  exact Finset.single_le_sum (f := fun s => ∏ z, H J μ z1 s z (ξ z))
    (fun s _ => Finset.prod_nonneg fun z _ => H_nonneg _ _ _ _ _ _) (Finset.mem_univ _)

theorem factor_self (J : ℕ) (μ : V → ℝ) (z0 : V) (hμ : 0 < μ z0) (s : Fin (J + 1)) :
    ∑ j : Fin (J + 1), wt J j * H J μ z0 s z0 j = wt J s * exp (1 / 10) := by
  rw [Finset.sum_eq_single s (fun j _ hj => by simp [H, hj]) (by simp)]
  have hc : 0 < 2 ^ (s : ℕ) * μ z0 := mul_pos (by positivity) hμ
  simp only [H, ite_true, one_mul, le_refl, ite_true]
  congr 2
  field_simp

theorem factor_other (J : ℕ) (μ : V → ℝ) (hμ0 : ∀ z, 0 ≤ μ z) (z0 : V) (hμ : 0 < μ z0)
    (s : Fin (J + 1)) (z : V) (hz : z ≠ z0) :
    ∑ j : Fin (J + 1), wt J j * H J μ z0 s z j ≤
      exp (-(μ z / (2 ^ (s : ℕ) * μ z0) / 4) + (1 / 2) ^ J) := by
  have hc : 0 < 2 ^ (s : ℕ) * μ z0 := mul_pos (by positivity) hμ
  set ρ := μ z / (2 ^ (s : ℕ) * μ z0) with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (hμ0 z) hc.le
  have heq : ∀ j : Fin (J + 1), wt J j * H J μ z0 s z j =
      wt J j * (if 2 ^ (j : ℕ) * ρ ≤ 1 then exp ((2 ^ (j : ℕ) * ρ) ^ 2 / 10) else 0) := by
    intro j
    simp only [H, hz, ite_false, one_mul]
    have h1 : (2 ^ (j : ℕ) * μ z ≤ 2 ^ (s : ℕ) * μ z0) ↔ (2 ^ (j : ℕ) * ρ ≤ 1) := by
      rw [hρ, ← mul_div_assoc, div_le_one hc]
    have h2 : (2 ^ (j : ℕ) * μ z) ^ 2 / (10 * (2 ^ (s : ℕ) * μ z0) ^ 2) =
        (2 ^ (j : ℕ) * ρ) ^ 2 / 10 := by
      rw [hρ]; field_simp
    by_cases hj : 2 ^ (j : ℕ) * ρ ≤ 1
    · rw [ite_eq_left (h1.mpr hj), ite_eq_left hj, h2]
    · rw [ite_eq_right (fun h => hj (h1.mp h)), ite_eq_right hj]
  rw [Finset.sum_congr rfl fun j _ => heq j]
  rw [Fin.sum_univ_eq_sum_range (fun j => wt J j *
    (if 2 ^ j * ρ ≤ 1 then exp ((2 ^ j * ρ) ^ 2 / 10) else 0)) (J + 1)]
  exact factor_bound J hρ0

theorem row_exp [Nonempty V] (J : ℕ) (hN : (Fintype.card V : ℝ) * (1 / 2) ^ J ≤ 1)
    (μ : V → ℝ) (hμ0 : ∀ z, 0 ≤ μ z) (x0 : V) (hx0 : μ x0 = 1) :
    ∑ ξ : V → Fin (J + 1), W J ξ * exp (Yf J μ ξ / 10) ≤ 54 := by
  set F := univ.filter (fun z : V => 0 < μ z) with hF
  set B := ∑ z, μ z with hB
  have hB1 : 1 ≤ B := by
    rw [hB, ← hx0]
    exact Finset.single_le_sum (fun z _ => hμ0 z) (Finset.mem_univ x0)
  have step1 : ∑ ξ : V → Fin (J + 1), W J ξ * exp (Yf J μ ξ / 10) ≤
      ∑ z0 ∈ F, ∑ s : Fin (J + 1), ∏ z, ∑ j : Fin (J + 1), wt J j * H J μ z0 s z j := by
    calc ∑ ξ : V → Fin (J + 1), W J ξ * exp (Yf J μ ξ / 10) ≤
          ∑ ξ : V → Fin (J + 1), W J ξ * ∑ z0 ∈ F, ∑ s : Fin (J + 1),
            ∏ z, H J μ z0 s z (ξ z) :=
          Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left
            (pointwise J μ hμ0 x0 (by rw [hx0]; norm_num) ξ) (W_nonneg J ξ)
      _ = ∑ z0 ∈ F, ∑ s : Fin (J + 1), ∑ ξ : V → Fin (J + 1),
            W J ξ * ∏ z, H J μ z0 s z (ξ z) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z0 _ => ?_
          rw [Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl fun z0 _ => Finset.sum_congr rfl fun s _ => ?_
          exact sum_W_prod J (H J μ z0 s)
  -- bound for each maximizing centre and level
  have step2 : ∀ z0 ∈ F, ∀ s : Fin (J + 1),
      ∏ z, ∑ j : Fin (J + 1), wt J j * H J μ z0 s z j ≤
        exp (1 / 10) * exp 1 * (((1 : ℝ) / 2) ^ (s : ℕ) *
          exp (-((B - μ z0) / (4 * μ z0) * (1 / 2) ^ (s : ℕ)))) := by
    intro z0 hz0 s
    have hμ : 0 < μ z0 := (Finset.mem_filter.mp hz0).2
    have hc : 0 < 2 ^ (s : ℕ) * μ z0 := mul_pos (by positivity) hμ
    rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ z0), factor_self J μ z0 hμ s]
    have hG0 : ∀ z ∈ univ.erase z0, 0 ≤ ∑ j : Fin (J + 1), wt J j * H J μ z0 s z j :=
      fun z _ => Finset.sum_nonneg fun j _ => mul_nonneg (wt_nonneg _ _) (H_nonneg _ _ _ _ _ _)
    have hprod := Finset.prod_le_prod₀ hG0 fun z hz =>
      factor_other J μ hμ0 z0 hμ s z (Finset.ne_of_mem_erase hz)
    rw [← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hprod
    have hsum : ∑ z ∈ univ.erase z0, -(μ z / (2 ^ (s : ℕ) * μ z0) / 4) =
        -((B - μ z0) / (4 * μ z0) * (1 / 2) ^ (s : ℕ)) := by
      rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_div,
        Finset.sum_erase_eq_sub (Finset.mem_univ z0), ← hB]
      rw [one_div_pow]
      field_simp
    rw [hsum] at hprod
    have hcard : ((univ.erase z0).card : ℝ) * (1 / 2) ^ J ≤ 1 := by
      have : ((univ.erase z0).card : ℝ) ≤ Fintype.card V := by
        exact_mod_cast (Finset.card_le_univ _)
      have : (0 : ℝ) ≤ (1 / 2) ^ J := by positivity
      nlinarith
    have hexp : exp (-((B - μ z0) / (4 * μ z0) * (1 / 2) ^ (s : ℕ)) +
        ((univ.erase z0).card : ℝ) * (1 / 2) ^ J) ≤
        exp (-((B - μ z0) / (4 * μ z0) * (1 / 2) ^ (s : ℕ))) * exp 1 := by
      rw [← Real.exp_add]; exact exp_le_exp.mpr (by linarith)
    have hw := wt_le J s (Nat.lt_succ_iff.mp s.2)
    calc wt J s * exp (1 / 10) * ∏ z ∈ univ.erase z0, ∑ j : Fin (J + 1), wt J j * H J μ z0 s z j
        ≤ wt J s * exp (1 / 10) * (exp (-((B - μ z0) / (4 * μ z0) * (1 / 2) ^ (s : ℕ))) *
            exp 1) :=
          mul_le_mul_of_nonneg_left (hprod.trans hexp)
            (mul_nonneg (wt_nonneg _ _) (exp_pos _).le)
      _ ≤ ((1 : ℝ) / 2) ^ (s : ℕ) * exp (1 / 10) *
            (exp (-((B - μ z0) / (4 * μ z0) * (1 / 2) ^ (s : ℕ))) * exp 1) := by
          gcongr
      _ = _ := by ring
  have step3 : ∀ z0 ∈ F, ∑ s : Fin (J + 1),
      ∏ z, ∑ j : Fin (J + 1), wt J j * H J μ z0 s z j ≤
        exp (1 / 10) * exp 1 * (16 * μ z0 / B) := by
    intro z0 hz0
    have hμ : 0 < μ z0 := (Finset.mem_filter.mp hz0).2
    have hR : 0 ≤ (B - μ z0) / (4 * μ z0) := by
      apply div_nonneg _ (by positivity)
      have : μ z0 ≤ B := Finset.single_le_sum (fun z _ => hμ0 z) (Finset.mem_univ z0)
      linarith
    refine (Finset.sum_le_sum fun s _ => step2 z0 hz0 s).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Fin.sum_univ_eq_sum_range (fun s => ((1 : ℝ) / 2) ^ s *
      exp (-((B - μ z0) / (4 * μ z0) * (1 / 2) ^ s))) (J + 1)]
    refine (level_sum _ hR (J + 1)).trans ?_
    have hBpos : 0 < B := by linarith
    have : 1 + (B - μ z0) / (4 * μ z0) = (3 * μ z0 + B) / (4 * μ z0) := by
      field_simp; ring
    rw [this, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) hBpos]
    nlinarith
  have hBpos : 0 < B := by linarith
  have step4 : ∑ z0 ∈ F, exp (1 / 10) * exp 1 * (16 * μ z0 / B) ≤ exp (1 / 10) * exp 1 * 16 := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_div, ← Finset.mul_sum, div_le_iff₀ hBpos]
    have : ∑ z0 ∈ F, μ z0 ≤ B :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun z _ _ => hμ0 z
    linarith
  have he1 : exp (1 / 10) ≤ 10 / 9 := by
    have := exp_bound_div_one_sub_of_interval' (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)
    norm_num at this ⊢; linarith
  have he2 : exp 1 ≤ 3 := by have := exp_one_lt_d9; norm_num at this; linarith
  calc _ ≤ _ := step1
    _ ≤ ∑ z0 ∈ F, exp (1 / 10) * exp 1 * (16 * μ z0 / B) := Finset.sum_le_sum step3
    _ ≤ exp (1 / 10) * exp 1 * 16 := step4
    _ ≤ 10 / 9 * 3 * 16 := by gcongr
    _ ≤ 54 := by norm_num

end Row

/-- **Choice of the weights.** For each colour `i` and row `x` let `μ i x : V → [0,∞)` with
`μ i x x = 1`.  There are levels `lv i z ≤ k + 1` (weights `4^{lv i z}`, the same for all rows
of a colour) with `∑ᵢ Y_{ix} ≤ 60 k` for every row `x`. -/
theorem exists_levels {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (k : ℕ) (hk : 1 ≤ k)
    (hN : (Fintype.card V : ℝ) ≤ 2 ^ (k + 1)) (μ : Fin k → V → V → ℝ)
    (hμ0 : ∀ i x z, 0 ≤ μ i x z) (hμx : ∀ i x, μ i x x = 1) :
    ∃ lv : Fin k → V → Fin (k + 2), ∀ x, ∑ i, Yf (k + 1) (μ i x) (lv i) ≤ 60 * k := by
  by_contra hcon
  push Not at hcon
  have hN' : (Fintype.card V : ℝ) * (1 / 2) ^ (k + 1) ≤ 1 := by
    rw [one_div_pow, mul_one_div, div_le_one (by positivity)]; exact hN
  set WW : (Fin k → V → Fin (k + 2)) → ℝ := fun Λ => ∏ i, W (k + 1) (Λ i) with hWW
  have hWW1 : ∑ Λ, WW Λ = 1 := by
    rw [hWW, ← Fintype.prod_sum]
    simp [sum_W]
  have hWW0 : ∀ Λ, 0 ≤ WW Λ := fun Λ => Finset.prod_nonneg fun i _ => W_nonneg _ _
  have hpt : ∀ Λ : Fin k → V → Fin (k + 2),
      1 ≤ ∑ x, exp ((∑ i, Yf (k + 1) (μ i x) (Λ i) - 60 * k) / 10) := by
    intro Λ
    obtain ⟨x, hx⟩ := hcon Λ
    have h1 : 1 ≤ exp ((∑ i, Yf (k + 1) (μ i x) (Λ i) - 60 * k) / 10) := by
      rw [← exp_zero]; exact exp_le_exp.mpr (by linarith)
    exact h1.trans (Finset.single_le_sum (f := fun x =>
      exp ((∑ i, Yf (k + 1) (μ i x) (Λ i) - 60 * k) / 10)) (fun _ _ => (exp_pos _).le)
      (Finset.mem_univ x))
  have hrow : ∀ x, ∑ Λ : Fin k → V → Fin (k + 2), WW Λ *
      exp ((∑ i, Yf (k + 1) (μ i x) (Λ i) - 60 * k) / 10) ≤ exp (-(6 * k)) * 54 ^ k := by
    intro x
    have hsplit : ∀ Λ : Fin k → V → Fin (k + 2), WW Λ *
        exp ((∑ i, Yf (k + 1) (μ i x) (Λ i) - 60 * k) / 10) =
        exp (-(6 * k)) * ∏ i, (W (k + 1) (Λ i) * exp (Yf (k + 1) (μ i x) (Λ i) / 10)) := by
      intro Λ
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, hWW]
      rw [show (∑ i, Yf (k + 1) (μ i x) (Λ i) - 60 * k) / 10 =
        -(6 * k) + ∑ i, Yf (k + 1) (μ i x) (Λ i) / 10 by rw [← Finset.sum_div]; ring,
        Real.exp_add]
      ring
    rw [Finset.sum_congr rfl fun Λ _ => hsplit Λ, ← Finset.mul_sum,
      ← Fintype.prod_sum (fun i (ξ : V → Fin (k + 2)) =>
        W (k + 1) ξ * exp (Yf (k + 1) (μ i x) ξ / 10))]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    calc ∏ i, ∑ ξ : V → Fin (k + 2), W (k + 1) ξ * exp (Yf (k + 1) (μ i x) ξ / 10)
        ≤ ∏ _i : Fin k, (54 : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun ξ _ =>
            mul_nonneg (W_nonneg _ _) (exp_pos _).le)
            (fun i _ => row_exp (k + 1) hN' (μ i x) (hμ0 i x) x (hμx i x))
      _ = 54 ^ k := by simp
  have htot : (1 : ℝ) ≤ Fintype.card V * (exp (-(6 * k)) * 54 ^ k) := by
    calc (1 : ℝ) = ∑ Λ, WW Λ * 1 := by simp [hWW1]
      _ ≤ ∑ Λ, WW Λ * ∑ x, exp ((∑ i, Yf (k + 1) (μ i x) (Λ i) - 60 * k) / 10) :=
          Finset.sum_le_sum fun Λ _ => mul_le_mul_of_nonneg_left (hpt Λ) (hWW0 Λ)
      _ = ∑ x, ∑ Λ, WW Λ * exp ((∑ i, Yf (k + 1) (μ i x) (Λ i) - 60 * k) / 10) := by
          simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ ∑ _x : V, exp (-(6 * k)) * 54 ^ k := Finset.sum_le_sum fun x _ => hrow x
      _ = _ := by simp
  -- numerical contradiction
  have he : (216 : ℝ) < exp 6 := by
    have h := exp_one_gt_d9
    have : exp 6 = exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have h27 : (2.7 : ℝ) ≤ exp 1 := by linarith
    calc (216 : ℝ) < 2.7 ^ 6 := by norm_num
      _ ≤ exp 1 ^ 6 := by gcongr
  have hk0 : k ≠ 0 := by omega
  have h1 : exp (6 * k) = exp 6 ^ k := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : (Fintype.card V : ℝ) * 54 ^ k ≤ 216 ^ k := by
    have e1 : (2 : ℝ) ^ (k + 1) * 54 ^ k = 2 * 108 ^ k := by
      rw [pow_succ, show (108 : ℝ) = 2 * 54 by norm_num, mul_pow]; ring
    have e2 : (216 : ℝ) ^ k = 2 ^ k * 108 ^ k := by rw [← mul_pow]; norm_num
    have h2k : (2 : ℝ) ≤ 2 ^ k := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    have h108 : (0 : ℝ) < 108 ^ k := by positivity
    have h54 : (0 : ℝ) < 54 ^ k := by positivity
    calc (Fintype.card V : ℝ) * 54 ^ k ≤ 2 ^ (k + 1) * 54 ^ k :=
          mul_le_mul_of_nonneg_right hN h54.le
      _ = 2 * 108 ^ k := e1
      _ ≤ 2 ^ k * 108 ^ k := mul_le_mul_of_nonneg_right h2k h108.le
      _ = 216 ^ k := e2.symm
  have h3 : (216 : ℝ) ^ k < exp 6 ^ k := pow_lt_pow_left₀ he (by norm_num) hk0
  have hpos : 0 < exp 6 ^ k := by positivity
  have e3 : (Fintype.card V : ℝ) * (exp (-(6 * k)) * 54 ^ k) =
      (Fintype.card V * 54 ^ k) / exp 6 ^ k := by
    rw [Real.exp_neg, h1]; field_simp
  rw [e3, le_div_iff₀ hpos] at htot
  linarith

end Erdos609ShortOddCycles
