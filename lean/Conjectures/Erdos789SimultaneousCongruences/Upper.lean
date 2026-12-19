import Conjectures.Erdos789SimultaneousCongruences.Korsky
import Conjectures.Erdos789SimultaneousCongruences.PrimeSums

/-!
# Erdős 789: the upper bound `N ≪ k² log k / log log k`

Section 3 of `results/erdos-789-simultaneous-congruences/PROOF.md`, with the Mertens
estimate replaced by the Chebyshev-based lower bound `logSum_ge`.
-/

namespace Erdos789SimultaneousCongruences

open Finset Real

theorem log_le_half (x : ℝ) (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have hs : 0 < √x := Real.sqrt_pos.2 hx
  have h1 : Real.log x = 2 * Real.log (√x) := by
    rw [← Real.log_rpow hs, Real.rpow_two, Real.sq_sqrt hx.le]
  have h2 := Real.log_le_sub_one_of_pos hs
  have h3 : (√x) ^ 2 = x := Real.sq_sqrt hx.le
  nlinarith [sq_nonneg (√x - 2)]

/-- The final real-variable step: `R log (R/36) ≤ 64 L` with `L > 1` forces
`R ≤ 1296 L / log L`. -/
theorem real_final (L R : ℝ) (hL : 1 < L) (hR : 0 ≤ R)
    (h : R * Real.log (R / 36) ≤ 64 * L) : R ≤ 1296 * L / Real.log L := by
  have hLL : 0 < Real.log L := Real.log_pos hL
  have hLLle : Real.log L ≤ L / 2 := log_le_half L (by linarith)
  have hratio : 1 ≤ L / Real.log L := by rw [le_div_iff₀ hLL]; linarith
  by_contra hc
  push Not at hc
  have hR1296 : 1296 < R := by
    have : 1296 * L / Real.log L = 1296 * (L / Real.log L) := by ring
    rw [this] at hc; nlinarith
  have hRpos : 0 < R := by linarith
  have hlog36 : Real.log (R / 36) ≥ Real.log R / 2 := by
    rw [Real.log_div hRpos.ne' (by norm_num)]
    have : Real.log 1296 ≤ Real.log R := Real.log_le_log (by norm_num) hR1296.le
    have e : Real.log 1296 = 2 * Real.log 36 := by
      rw [show (1296 : ℝ) = 36 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hlogR : Real.log L / 2 ≤ Real.log R := by
    have h1 : Real.log (1296 * L / Real.log L) ≤ Real.log R :=
      Real.log_le_log (by positivity) hc.le
    rw [Real.log_div (by positivity) hLL.ne', Real.log_mul (by norm_num) (by linarith)] at h1
    have h2 : 0 ≤ Real.log 1296 := Real.log_nonneg (by norm_num)
    have h3 := log_le_half (Real.log L) hLL
    linarith
  have hkey : R * (Real.log L / 4) ≤ R * Real.log (R / 36) :=
    mul_le_mul_of_nonneg_left (by linarith) hR
  have h5 : 1296 * L / Real.log L * (Real.log L / 4) = 324 * L := by
    field_simp; ring
  have h6 : 1296 * L / Real.log L * (Real.log L / 4) < R * (Real.log L / 4) :=
    mul_lt_mul_of_pos_right hc (by positivity)
  linarith

theorem natCast_div_ge (N m : ℕ) (hm : 0 < m) (h2 : 2 * m ≤ N) :
    (N : ℝ) / (2 * m) ≤ ((N / m : ℕ) : ℝ) := by
  have hz2 : 2 ≤ N / m := (Nat.le_div_iff_mul_le hm).2 (by linarith)
  have hlt : N < N / m * m + m := Nat.lt_div_mul_add hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hltR : (N : ℝ) < ((N / m : ℕ) : ℝ) * m + m := by exact_mod_cast hlt
  have hz2R : (2 : ℝ) ≤ ((N / m : ℕ) : ℝ) := by exact_mod_cast hz2
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **Upper bound (Section 3).** There are absolute constants `C` and `k₀` such that for every
`k ≥ k₀`, every list of `N` nonzero integers of absolute value at most `k^(2k)` with `ρ < k`
has `N ≤ C k² log k / log log k`. (Here `C = 1296`.) -/
theorem upper_bound : ∃ C : ℝ, 0 < C ∧ ∃ k0 : ℕ, ∀ k ≥ k0, ∀ (N : ℕ) (b : Fin N → ℤ),
    (∀ i, b i ≠ 0) → (∀ i, |b i| ≤ (k : ℤ) ^ (2 * k)) → rho b < k →
    (N : ℝ) ≤ C * (k : ℝ) ^ 2 * Real.log k / Real.log (Real.log k) := by
  obtain ⟨K0, hK0, hK⟩ := logSum_ge
  refine ⟨1296, by norm_num, max K0 16, fun k hk N b hb0 hbX hrho => ?_⟩
  have hk16 : 16 ≤ k := le_of_max_le_right hk
  have hkK : K0 ≤ k := le_of_max_le_left hk
  have hfail := (rho_lt_iff b k).1 hrho
  have hkR : (16 : ℝ) ≤ k := by exact_mod_cast hk16
  have hkpos : (0 : ℝ) < k := by linarith
  have hL1 : 1 < Real.log (k : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hkpos]
    have := Real.exp_one_lt_d9; linarith
  have hLpos : 0 < Real.log (k : ℝ) := by linarith
  have hLLpos : 0 < Real.log (Real.log k) := Real.log_pos hL1
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp only [Nat.cast_zero]; positivity
  -- Apply the finite bound
  set X : ℕ := k ^ (2 * k) with hX
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hbX' : ∀ i, (b i).natAbs ≤ X := by
    intro i
    have h := hbX i
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  set y : ℕ := N / (4 * k) with hy
  set P := (Ioc k y).filter Nat.Prime with hP
  have hPp : ∀ p ∈ P, p.Prime ∧ k < p := by
    intro p hp; rw [hP, Finset.mem_filter, Finset.mem_Ioc] at hp; exact ⟨hp.2, hp.1.1⟩
  have hkor := korsky_finite b hb0 X hX1 hbX' hfail P hPp
  -- take logarithms
  have hlog : ∑ p ∈ P, ((N / (2 * k * p) : ℕ) : ℝ) * Real.log p ≤ 4 * k * Real.log k := by
    have h1 : ((∏ p ∈ P, p ^ (N / (2 * k * p)) : ℕ) : ℝ) ≤ ((X ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hkor
    have hpos : (0 : ℝ) < ((∏ p ∈ P, p ^ (N / (2 * k * p)) : ℕ) : ℝ) := by
      have : 0 < ∏ p ∈ P, p ^ (N / (2 * k * p)) :=
        Finset.prod_pos fun p hp => pow_pos (hPp p hp).1.pos _
      exact_mod_cast this
    have h2 := Real.log_le_log hpos h1
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by
      have := (hPp p hp).1.pos; positivity)] at h2
    simp only [Nat.cast_pow, Real.log_pow] at h2
    have hlX : Real.log (X : ℝ) = 2 * k * Real.log k := by
      rw [hX, Nat.cast_pow, Real.log_pow]; push_cast; ring
    rw [hlX] at h2
    linarith
  have hterm : ∀ p ∈ P, (N : ℝ) / (4 * k) * (Real.log p / p) ≤
      ((N / (2 * k * p) : ℕ) : ℝ) * Real.log p := by
    intro p hp
    obtain ⟨hpp, hkp⟩ := hPp p hp
    have hpy : p ≤ y := by rw [hP, Finset.mem_filter, Finset.mem_Ioc] at hp; exact hp.1.2
    have hp4 : p * (4 * k) ≤ N := (Nat.le_div_iff_mul_le (by omega)).1 hpy
    have hm : 0 < 2 * k * p := by have := hpp.pos; positivity
    have h2m : 2 * (2 * k * p) ≤ N := by nlinarith
    have hfl := natCast_div_ge N (2 * k * p) hm h2m
    have hpR : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    push_cast at hfl
    have e : (N : ℝ) / (4 * k) * (Real.log p / p) = (N : ℝ) / (2 * (2 * k * p)) * Real.log p := by
      field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hfl hlp
  have hsum : (N : ℝ) / (4 * k) * logSum k y ≤ 4 * k * Real.log k := by
    unfold logSum
    rw [Finset.mul_sum, ← hP]
    exact (Finset.sum_le_sum hterm).trans hlog
  -- lower bound for the prime sum
  have hlow := hK k hkK y
  have hy1 : (N : ℝ) / (4 * k) ≤ (y : ℝ) + 1 := by
    have hlt : N < N / (4 * k) * (4 * k) + 4 * k := Nat.lt_div_mul_add (by omega)
    have hltR : (N : ℝ) < (y : ℝ) * (4 * k) + 4 * k := by rw [hy]; exact_mod_cast hlt
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog1 : Real.log ((N : ℝ) / (4 * k)) ≤ Real.log ((y : ℝ) + 1) :=
    Real.log_le_log (by positivity) hy1
  have hlog2 : Real.log (8 * (k : ℝ) + 1) ≤ Real.log (9 * k) :=
    Real.log_le_log (by positivity) (by linarith)
  have hsplit : Real.log ((N : ℝ) / (4 * k)) - Real.log (9 * k) =
      Real.log ((N : ℝ) / k ^ 2 / 36) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp; ring
  have hlow2 : Real.log ((N : ℝ) / k ^ 2 / 36) / 4 ≤ logSum k y := by
    rw [← hsplit]; linarith
  have hmain : (N : ℝ) / k ^ 2 * Real.log ((N : ℝ) / k ^ 2 / 36) ≤ 64 * Real.log k := by
    have h1 : (N : ℝ) / (4 * k) * (Real.log ((N : ℝ) / k ^ 2 / 36) / 4) ≤
        (N : ℝ) / (4 * k) * logSum k y :=
      mul_le_mul_of_nonneg_left hlow2 (by positivity)
    have h2 := h1.trans hsum
    have e : (N : ℝ) / (4 * k) * (Real.log ((N : ℝ) / k ^ 2 / 36) / 4) =
        ((N : ℝ) / k ^ 2 * Real.log ((N : ℝ) / k ^ 2 / 36)) * (k / 16) := by
      field_simp; ring
    rw [e] at h2
    have : (N : ℝ) / k ^ 2 * Real.log ((N : ℝ) / k ^ 2 / 36) * k ≤ 64 * Real.log k * k := by
      nlinarith
    exact le_of_mul_le_mul_right this hkpos
  have hfin := real_final (Real.log k) ((N : ℝ) / k ^ 2) hL1 (by positivity) hmain
  rw [div_le_iff₀ (by positivity)] at hfin
  have e : 1296 * Real.log k / Real.log (Real.log k) * (k : ℝ) ^ 2 =
      1296 * (k : ℝ) ^ 2 * Real.log k / Real.log (Real.log k) := by ring
  linarith

end Erdos789SimultaneousCongruences
