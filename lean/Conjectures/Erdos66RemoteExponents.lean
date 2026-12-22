module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteExponents.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.GCongr

/-! Uniform exponents of §7. We write L = h^100 so that all comparisons
of powers use natural exponents. The two thresholds are of orders
L^(1/5) and L^(2/5), respectively. -/

@[expose] public section

open Finset Real Filter
open scoped Classical Topology

noncomputable section

namespace Erdos66.Remote

variable {h : ℝ}

theorem gain (hh : 10 ≤ h) {a b : ℕ} (hab : a < b) : 10*h^a ≤ h^b := by
  have h1 : 1 ≤ h := by linarith
  calc
    _ ≤ h*h^a := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = h^(a+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ h1 hab

theorem inverse_losses (hh : 10 ≤ h) {U T : ℝ}
    (hu : exp (h^78) ≤ U) (ht : exp (h^96) ≤ T) :
    1/√U + 1/T ≤ exp (-(h^76)) := by
  have h1 : 1 ≤ h := by linarith
  have hn : 0 ≤ h := by linarith
  have h₁ : 1/√U ≤ exp (-(h^77)) := by
    refine (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (exp_pos _)) (Real.sqrt_le_sqrt hu)).trans ?_
    rw [← exp_half, one_div, ← exp_neg, exp_le_exp]
    linarith only [gain hh (show 77 < 78 by decide), pow_nonneg hn 77]
  have h₂ : 1/T ≤ exp (-(h^77)) := by
    refine (one_div_le_one_div_of_le (exp_pos _) ht).trans ?_
    rw [one_div, ← exp_neg, exp_le_exp]
    exact neg_le_neg (pow_le_pow_right₀ h1 (by decide))
  have h₃ : 2 ≤ exp (h^76) := by
    linarith only [one_le_pow₀ h1 (n := 76), add_one_le_exp (h^76)]
  calc
    _ ≤ 2 * exp (-(h^77)) := by linarith only [h₁, h₂]
    _ ≤ exp (h^76) * exp (-(h^77)) := mul_le_mul_of_nonneg_right h₃ (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, exp_le_exp]
      linarith only [gain hh (show 76 < 77 by decide), pow_nonneg hn 76]

theorem scalar_gaps (hh : 10 ≤ h) {N B P s : ℝ}
    (hN : N ∈ Set.Icc 0 (exp (h^10))) (hB : B ∈ Set.Icc 0 (exp (h^10)))
    (hP : P ∈ Set.Icc 0 (h^5)) (hs : s ∈ Set.Icc 0 (exp (h^10))) :
    N * (N * (B*s^2*exp (-(h^90)))) ≤ exp (-(h^75)) ∧
    N * (B*s*exp (-(h^90))) ≤ exp (-(h^75)) ∧
    N * (P*s*exp (-(h^76))) ≤ exp (-(h^75)) := by
  have h1 : 1 ≤ h := by linarith
  have h0 : 0 ≤ h := by linarith
  have hp : P ≤ exp (h^10) := by
    refine hP.2.trans ?_
    exact (pow_le_pow_right₀ h1 (show 5 ≤ 10 by decide)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  obtain ⟨hn, hnu⟩ := hN
  obtain ⟨hb, hbu⟩ := hB
  obtain ⟨hs0, hsu⟩ := hs
  have h10 : h^10 ≤ h^75 := pow_le_pow_right₀ h1 (by decide)
  have h90 := gain hh (show 75 < 90 by decide)
  have h76 := gain hh (show 75 < 76 by decide)
  have h75 := pow_nonneg h0 75
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ exp (h^10) * (exp (h^10) * (exp (h^10)*exp (h^10)^2*exp (-(h^90)))) := by
        gcongr
      _ ≤ _ := by
        rw [sq, ← exp_add, ← exp_add, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
        linarith only [h10, h90, h75]
  · calc
      _ ≤ exp (h^10) * (exp (h^10)*exp (h^10)*exp (-(h^90))) := by gcongr
      _ ≤ _ := by
        rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
        linarith only [h10, h90, h75]
  · have hp0 := hP.1
    calc
      _ ≤ exp (h^10) * (exp (h^10)*exp (h^10)*exp (-(h^76))) := by gcongr
      _ ≤ _ := by
        rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
        linarith only [h10, h76, h75]

theorem small_exponent (hh : 10 ≤ h) {z q : ℝ} (hz : z ≤ exp (h^80))
    (hq : q ∈ Set.Icc 0 (exp (-(h^90)))) : z*q ≤ exp (-(h^85)) := by
  have h1 : 1 ≤ h := by linarith
  refine (mul_le_mul hz hq.2 hq.1 (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith only [gain hh (show 85 < 90 by decide),
    pow_le_pow_right₀ h1 (show 80 ≤ 85 by decide), one_le_pow₀ h1 (n := 85)]

/-- A positive integer threshold, even at a perfect power. -/
def threshold (h : ℝ) (a : ℕ) := ⌊h^a⌋₊ + 1

theorem threshold_lo (h : ℝ) (a : ℕ) : h^a ≤ (threshold h a : ℝ) := by
  rw [threshold, Nat.cast_add, Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le

theorem threshold_hi (hh : 10 ≤ h) (a : ℕ) : (threshold h a : ℝ) ≤ 2*h^a := by
  have h1 : 1 ≤ h := by linarith
  rw [threshold, Nat.cast_add, Nat.cast_one]
  linarith only [Nat.floor_le (by positivity : 0 ≤ h^a), one_le_pow₀ h1 (n := a)]

theorem cost_le (hh : 10 ≤ h) {P₀ P : ℝ} (hp₀ : P₀ ≤ h^5) (hp : P ≤ h^5) :
    (threshold h 20 : ℝ)*P₀ + (↑(2 * (threshold h 40)^2 : ℕ) : ℝ)*P ≤ 10*h^85 := by
  have h1 : 1 ≤ h := by linarith
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  have hm {a b c d : ℝ} (hac : a ≤ c) (hbd : b ≤ d) (ha : 0 ≤ a) (hd : 0 ≤ d) : a*b ≤ c*d :=
    (mul_le_mul_of_nonneg_left hbd ha).trans (mul_le_mul_of_nonneg_right hac hd)
  calc
    _ ≤ (2*h^20)*h^5 + (2*(2*h^40)^2)*h^5 :=
      add_le_add
        (hm (threshold_hi hh 20) hp₀ (Nat.cast_nonneg _) (by positivity))
        (hm (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (threshold_hi hh 40) 2) (by norm_num))
          hp (by positivity) (by positivity))
    _ = 2*h^25 + 8*h^85 := by ring
    _ ≤ _ := by linarith only [pow_le_pow_right₀ h1 (show 25 ≤ 85 by decide)]

theorem probability_le (hh : 10 ≤ h) {v : ℝ} (hv : v ≤ exp (2*h^100)) :
    v * (exp (-(threshold h 20 : ℝ)*h^85) + 3*exp (-(threshold h 40 : ℝ)*h^75)) ≤
      exp (-(2*h^100)) := by
  have h1 : 1 ≤ h := by linarith
  have h0 : 0 ≤ h := by linarith
  have ha : exp (-(threshold h 20 : ℝ)*h^85) ≤ exp (-(h^105)) := by
    rw [exp_le_exp, neg_mul, neg_le_neg_iff]
    exact le_trans (pow_add h 20 85).le (mul_le_mul_of_nonneg_right
      (threshold_lo h 20) (pow_nonneg h0 _))
  have hb : exp (-(threshold h 40 : ℝ)*h^75) ≤ exp (-(h^105)) := by
    rw [exp_le_exp, neg_mul, neg_le_neg_iff]
    exact le_trans (pow_le_pow_right₀ h1 (show 105 ≤ 40+75 by decide))
      ((pow_add h 40 75).le.trans (mul_le_mul_of_nonneg_right
        (threshold_lo h 40) (pow_nonneg h0 _)))
  have h4 : 4 ≤ exp (h^100) := by
    linarith only [hh, pow_le_pow_right₀ h1 (show 1 ≤ 100 by decide), add_one_le_exp (h^100)]
  calc
    _ ≤ exp (2*h^100) * (4 * exp (-(h^105))) :=
      mul_le_mul hv (by linarith only [ha, hb]) (by positivity) (exp_pos _).le
    _ ≤ exp (2*h^100) * (exp (h^100) * exp (-(h^105))) := by gcongr
    _ ≤ _ := by
      rw [← exp_add, ← exp_add, exp_le_exp]
      linarith only [gain hh (show 100 < 105 by decide), pow_nonneg h0 100]

end Erdos66.Remote
