import Conjectures.TripleDenseCenters
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset

namespace PackingBoundedCodegree
open scoped Classical
noncomputable section



theorem DenseRoom.numeric {n D d t : ℕ} {X : ℝ} (large : 100 ≤ X)
    (nt : X^200 = n) (upper : D ≤ n) (tp : (t:ℝ) ≤ X) (hd : (1:ℝ) ≤ d)
    (strength : X^136*(d:ℝ) ≤ (n:ℝ)-D) :
    DenseRoom n D d t ⌊X^65⌋₊ := by
  have hx : 1 < X := by linarith
  have xp : 0 < X := by linarith
  have dp : (0:ℝ) < d := by linarith
  have dcap : (d:ℝ) ≤ X^64 := by
    apply le_of_mul_le_mul_left _ (show 0 < X^136 by positivity)
    rw [← pow_add,show 136+64=200 by decide,nt]
    exact strength.trans (sub_le_self _ (Nat.cast_nonneg _))
  let r := ⌊X^65⌋₊
  have rl : 100 ≤ X^65 := large.trans (le_self_pow₀ hx.le (by decide))
  have rb : (r:ℝ) ≤ X^65 := Nat.floor_le (by positivity)
  have small : X^65 ≤ 2*(r:ℝ) := by
    have z : X^65 < (r:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have pos : 0 < (r:ℝ) := by linarith
  refine ⟨by exact_mod_cast pos,?_,?_,?_,?_⟩
  · have bound : (t:ℝ)*(r:ℝ)^3 ≤ (n:ℝ) := by
      calc
        _ ≤ X*(X^65)^3 := by gcongr
        _ = X^196 := by ring
        _ ≤ X^200 := pow_le_pow_right₀ hx.le (by decide)
        _ = _ := nt
    exact_mod_cast bound
  · have bound : 12*(d:ℝ)*n ≤ r*((n:ℝ)-D) := by
      have u : 24*X^64 ≤ X^65 := by
        rw [show X^65 = X*X^64 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
      calc
        _ = 24*X^64*(X^136*d) := by rw [← nt]; ring
        _ ≤ 2*(r:ℝ)*((n:ℝ)-D) := mul_le_mul (u.trans small) strength (by positivity)
          (by positivity)
        _ = _ := by ring
    rw [← Nat.cast_sub upper] at bound
    exact_mod_cast bound
  · have bound : (r:ℝ)*(1+d+(d:ℝ)*d) < (n:ℝ) := by
      have c : 1+(d:ℝ)+(d:ℝ)*d ≤ 3*(d:ℝ)^2 := by nlinarith
      calc
        _ ≤ X^65*(3*(X^64)^2) := by
          apply mul_le_mul rb _ (by positivity) (by positivity)
          exact c.trans (by gcongr)
        _ = 3*X^193 := by ring
        _ < X*X^193 := by gcongr; linarith
        _ = X^194 := by ring
        _ ≤ X^200 := pow_le_pow_right₀ hx.le (by decide)
        _ = _ := nt
    exact_mod_cast bound
  have bound : 2*((r:ℝ)+2) < (n:ℝ)-D := by
    calc
      _ ≤ 6*X^65 := by linarith
      _ < X*X^65 := by gcongr; linarith
      _ = X^66 := by ring
      _ ≤ X^136 := pow_le_pow_right₀ hx.le (by decide)
      _ ≤ X^136*(d:ℝ) := le_mul_of_one_le_right (by positivity) hd
      _ ≤ _ := strength
  rw [← Nat.cast_sub upper] at bound
  exact_mod_cast bound
end
end PackingBoundedCodegree
