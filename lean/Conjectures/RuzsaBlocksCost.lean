import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Integer budgets for the coloring and interpolation to every sufficiently large N. -/

namespace RuzsaUniform.Blocks
open Real

def cost (D V C : ℕ) := D + 2 + V + (2+2*V) + V*C*(V^2+1)

theorem levels_le {k V q : ℕ} (hk : 1 ≤ k) (hq : q ≤ V*k) :
    k*q^2 + 1 ≤ (V^2+1)*k^3 := by
  calc
    _ ≤ k*(V*k)^2 + k^3 := Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _)) (Nat.one_le_pow _ _ hk)
    _ = _ := by ring

theorem bits {k V q C D : ℕ} (hk : 1 ≤ k) (hq₀ : 1 ≤ q) (hq : q ≤ V*k) :
    D^(k^30*k) * ((2^(k^30)*(q^k)^(k^29)+1) *
      ((k*q^2+1)^(k^30) * ((q^k)^(C*k^26))^(k*q^2+1))) ≤
      2^(cost D V C * k^31) := by
  have hq' : q ≤ 2^(V*k) := hq.trans Nat.lt_two_pow_self.le
  have hlev : k*q^2+1 ≤ 2^((2+2*V)*k) := by
    calc
      _ ≤ 2*(k*q^2) := by have := Nat.one_le_pow 2 q hq₀; nlinarith
      _ ≤ 2*(2^k*(2^(V*k))^2) := by gcongr; exact Nat.lt_two_pow_self.le
      _ = 2^(1+(k+(V*k)*2)) := by rw [pow_add, pow_one, pow_add, ← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have haux : 2^(k^30)*(q^k)^(k^29)+1 ≤ 2^(k^30)*2^(k^30)*((2^(V*k))^k)^(k^29) := by
    have h : 0 < 2^(k^30)*(q^k)^(k^29) := by positivity
    calc
      _ ≤ 2*(2^(k^30)*(q^k)^(k^29)) := by omega
      _ = 2*2^(k^30)*(q^k)^(k^29) := (mul_assoc _ _ _).symm
      _ ≤ _ := by
        have he : 2 ≤ 2^(k^30) := Nat.le_self_pow (by positivity) _
        gcongr
  calc
    _ ≤ (2^D)^(k^30*k) *
        ((2^(k^30)*2^(k^30)*((2^(V*k))^k)^(k^29)) *
        ((2^((2+2*V)*k))^(k^30) * (((2^(V*k))^k)^(C*k^26))^((V^2+1)*k^3))) := by
      have hl := levels_le hk hq
      have hD := (Nat.lt_two_pow_self : D < 2^D).le
      apply Nat.mul_le_mul (Nat.pow_le_pow_left hD _)
      apply Nat.mul_le_mul haux
      apply Nat.mul_le_mul (Nat.pow_le_pow_left hlev _)
      exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left hq' _) _) _).trans
        (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by decide)))) hl)
    _ ≤ _ := by
      simp only [← pow_mul, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold cost
      have hp : k^30 ≤ k^31 := Nat.pow_le_pow_right hk (by decide)
      linarith

def size (F k : ℕ) := (1+F*k)^(k^30*k)

theorem between (F k₀ N : ℕ) (hF : 1 ≤ F) (hN : size F k₀ < N) :
    ∃ k, k₀ ≤ k ∧ size F k < N ∧ N ≤ size F (k+1) := by
  have hex : ∃ j : ℕ, k₀ ≤ j ∧ N ≤ size F j := by
    refine ⟨k₀+N, by omega, ?_⟩
    have hn : 0 < N := Nat.zero_lt_of_lt hN
    have hj : 0 < k₀+N := by omega
    exact le_trans (show N ≤ 1+F*(k₀+N) by nlinarith) (Nat.le_self_pow (by positivity) _)
  let j := Nat.find hex
  have hj : k₀ ≤ j ∧ N ≤ size F j := Nat.find_spec hex
  have hlt : k₀ < j := lt_of_le_of_ne hj.1 (by rintro he; rw [← he] at hj; omega)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  change j = k + 1 at hk
  refine ⟨k,by omega,?_,by rw [← hk]; exact hj.2⟩
  by_contra! h
  have : j ≤ k := Nat.find_min' hex ⟨by omega,h⟩
  omega

set_option maxHeartbeats 1200000 in
/-- A uniform constant absorbs rounding to the next block size. -/
theorem cost_interpolate {F k D N : ℕ} (hF : 1 ≤ F) (hk : 3 ≤ k) (hf : F+1 ≤ k)
    (h₁ : size F k < N) (h₂ : N ≤ size F (k+1)) :
    (2 : ℝ)^(D*(k+1)^31) ≤
      exp (((D : ℝ)*2^31*65) * log N / log (log N)) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 1 < (k : ℝ) := by linarith
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt h₁)
  have hl : (k : ℝ)^31 * log k ≤ log N := by
    have hc : ((k : ℝ)^31) = ↑(k^30*k : ℕ) := by push_cast; ring
    have hb : (k : ℝ) ≤ (1+F*k : ℕ) := by exact_mod_cast (show k ≤ 1+F*k by nlinarith only [hF, Nat.zero_le k])
    rw [hc]
    refine (mul_le_mul_of_nonneg_left (log_le_log (by positivity) hb)
      (Nat.cast_nonneg _)).trans ?_
    rw [← log_pow, ← Nat.cast_pow]
    exact log_le_log (by positivity) (by exact_mod_cast h₁.le)
  have hu : log (log N) ≤ 65 * log k := by
    have hq : (1+F*(k+1) : ℕ) ≤ k^3 := by nlinarith only [hk, Nat.mul_le_mul_right (k+1) hf, Nat.mul_le_mul_right (k^2) hk]
    have h2 : (k+1 : ℕ) ≤ k^2 := by nlinarith only [hk]
    have h : log N ≤ (k : ℝ)^65 := by
      have he := log_le_log hn (Nat.cast_le.mpr h₂)
      unfold size at he
      rw [Nat.cast_pow, log_pow] at he
      apply he.trans
      have hp := (log_le_sub_one_of_pos (show 0 < ((1+F*(k+1) : ℕ) : ℝ) by positivity)).trans
        (sub_le_self _ zero_le_one)
      apply le_trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))
      rw [← Nat.cast_mul, ← Nat.cast_pow, Nat.cast_le]
      calc
        _ ≤ ((k^2)^30*k^2)*k^3 := Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.pow_le_pow_left h2 _) h2) hq
        _ = _ := by ring
    have hp := log_le_log (lt_of_lt_of_le (mul_pos (by positivity) (log_pos hk0)) hl) h
    simpa [log_pow] using hp
  have hbig : 1 < log N := by
    have hlog := log_inv (k : ℝ)
    have low := log_le_sub_one_of_pos (by positivity : 0 < (k : ℝ)⁻¹)
    have hv : (k : ℝ)⁻¹ ≤ 1/3 := by rw [inv_eq_one_div]; gcongr
    have hp : 3 ≤ (k : ℝ)^31 := hk'.trans (le_self_pow₀ hk0.le (by decide))
    exact lt_of_lt_of_le (by linarith only [hlog, low, hv, mul_le_mul_of_nonneg_right hp (log_pos hk0).le]) hl
  have hD : ((D*(k+1)^31 : ℕ) : ℝ) ≤ (D : ℝ)*2^31*k^31 := by
    rw [mul_assoc, ← mul_pow]
    push_cast
    gcongr
    linarith
  apply le_trans (b := exp ((D*(k+1)^31 : ℕ) : ℝ))
  · rw [← mul_one ((D*(k+1)^31 : ℕ) : ℝ), exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1:ℝ)]) _
  rw [exp_le_exp, le_div_iff₀ (log_pos hbig)]
  calc
    _ ≤ ((D : ℝ)*2^31*k^31) * (65 * log k) := mul_le_mul hD hu (log_pos hbig).le (by positivity)
    _ = ((D : ℝ)*2^31*65) * (k^31 * log k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

end RuzsaUniform.Blocks
