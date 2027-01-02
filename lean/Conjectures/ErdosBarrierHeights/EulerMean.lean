module

public import Conjectures.ErdosBarrierHeights.MeanBound
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# The Euler product bound for mean values, inequality (5)
-/

@[expose] public section

namespace ErdosBarrierHeights

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

variable {F : ArithmeticFunction ℝ}

/-- The Möbius transform of a multiplicative function at a prime power. -/
theorem moebius_transform_prime_pow (F : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (F * (μ : ArithmeticFunction ℝ)) (p ^ (j + 1)) = F (p ^ (j + 1)) - F (p ^ j) := by
  have h : ∀ k : ℕ, F (p ^ k) = ∑ i ∈ range (k + 1), (F * (μ : ArithmeticFunction ℝ)) (p ^ i) := by
    intro k
    have h1 : F = F * (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) := by
      rw [mul_assoc, coe_moebius_mul_coe_zeta, mul_one]
    conv_lhs => rw [h1]
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  rw [h (j + 1), h j, sum_range_succ _ (j + 1)]
  ring

/-- **Inequality (5) of the prime-factor proof.** Let `F` be nonnegative and multiplicative, with
values weakly increasing along the powers of each prime. Its mean up to `X` is at most the Euler
product `∏_{p ≤ X} (1 + ∑_{j ≥ 1} (F(p^j) - F(p^(j-1))) / p^j)`. The local series are assumed to
converge; otherwise the right side is infinite. -/
theorem mean_le_euler_product (hF : F.IsMultiplicative)
    (hmono : ∀ p : ℕ, p.Prime → ∀ j : ℕ, F (p ^ j) ≤ F (p ^ (j + 1)))
    (hsum : ∀ p : ℕ, p.Prime →
      Summable fun j : ℕ => (F (p ^ (j + 1)) - F (p ^ j)) / (p : ℝ) ^ (j + 1)) {X : ℕ} (hX : 1 ≤ X) :
    1 / (X : ℝ) * ∑ m ∈ Icc 1 X, F m ≤
      ∏ p ∈ Nat.primesLE X, (1 + ∑' j : ℕ, (F (p ^ (j + 1)) - F (p ^ j)) / (p : ℝ) ^ (j + 1)) := by
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  set G : ArithmeticFunction ℝ := F * (μ : ArithmeticFunction ℝ) with hG
  have hGm : G.IsMultiplicative := hF.mul isMultiplicative_moebius.intCast
  have hGp : ∀ p : ℕ, p.Prime → ∀ j : ℕ, G (p ^ (j + 1)) = F (p ^ (j + 1)) - F (p ^ j) :=
    fun p hp j => moebius_transform_prime_pow F hp j
  have hG0 : ∀ n, 0 ≤ G n := by
    intro n
    induction n using Nat.recOnPosPrimePosCoprime with
    | prime_pow p n hp hn =>
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [hGp p hp, sub_nonneg]; exact hmono p hp k
    | zero => simp
    | one => rw [hGm.map_one]; exact zero_le_one
    | coprime a b _ _ hab iha ihb => rw [hGm.map_mul_of_coprime hab]; exact mul_nonneg iha ihb
  set g : ℕ → ℝ := fun n => G n / n with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => div_nonneg (hG0 n) (Nat.cast_nonneg n)
  have hg1 : g 1 = 1 := by simp only [hg]; rw [hGm.map_one]; simp
  have hgm : ∀ {m n : ℕ}, m.Coprime n → g (m * n) = g m * g n := by
    intro m n h
    simp only [hg]; rw [hGm.map_mul_of_coprime h]; push_cast; rw [mul_div_mul_comm]
  have hgp : ∀ p : ℕ, p.Prime → ∀ j : ℕ,
      g (p ^ (j + 1)) = (F (p ^ (j + 1)) - F (p ^ j)) / (p : ℝ) ^ (j + 1) := by
    intro p hp j; simp only [hg]; rw [hGp p hp]; push_cast; rfl
  have hgs : ∀ p : ℕ, p.Prime → Summable fun j : ℕ => g (p ^ j) := fun p hp =>
    (summable_nat_add_iff 1).1 ((hsum p hp).congr fun j => (hgp p hp j).symm)
  have h1 : ∑ m ∈ Icc 1 X, F m ≤ X * ∑ d ∈ Icc 1 X, g d := by
    have e : ∀ m ∈ Icc 1 X, F m = ∑ d ∈ Icc 1 X, if d ∣ m then G d else 0 := by
      intro m hm
      rw [mem_Icc] at hm
      have h2 : F = G * (ζ : ArithmeticFunction ℝ) := by
        rw [hG, mul_assoc, coe_moebius_mul_coe_zeta, mul_one]
      conv_lhs => rw [h2]
      rw [coe_mul_zeta_apply, ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext d
      rw [Nat.mem_divisors, mem_filter, mem_Icc]
      constructor
      · rintro ⟨h3, h4⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h3 (by omega), (Nat.le_of_dvd (by omega) h3).trans hm.2⟩, h3⟩
      · rintro ⟨-, h3⟩; exact ⟨h3, by omega⟩
    rw [sum_congr rfl e, sum_comm, mul_sum]
    refine sum_le_sum fun d hd => ?_
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.1 hd).1
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h3 : ((Icc 1 X).filter fun m => d ∣ m).card = X / d := by
      rw [← Nat.card_multiples' X d]
      congr 1
      ext m
      simp only [mem_filter, mem_Icc, mem_range]
      constructor
      · rintro ⟨h4, h5⟩; exact ⟨by omega, by omega, h5⟩
      · rintro ⟨h4, h5, h6⟩; exact ⟨⟨by omega, by omega⟩, h6⟩
    rw [h3]
    calc ((X / d : ℕ) : ℝ) * G d ≤ X / d * G d := by
          gcongr
          · exact hG0 d
          · exact Nat.cast_div_le
      _ = X * g d := by simp only [hg]; ring
  obtain ⟨-, hs⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hg1 hgm
    (fun {p} hp => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hg0 _)] using hgs p hp) (X + 1)
  have hmem : ∀ m ∈ Icc 1 X, m ∈ (X + 1).smoothNumbers := by
    intro m hm
    rw [mem_Icc] at hm
    exact Nat.mem_smoothNumbers_of_lt hm.1 (by omega)
  have h2 : ∑ m ∈ Icc 1 X, g m ≤ ∏ p ∈ (X + 1).primesBelow, ∑' j : ℕ, g (p ^ j) := by
    have h3 := sum_le_hasSum ((Icc 1 X).attach.map
      ⟨fun m => (⟨m.1, hmem m.1 m.2⟩ : (X + 1).smoothNumbers), fun a b h =>
        Subtype.ext (congrArg (fun z : (X + 1).smoothNumbers => (z : ℕ)) h)⟩)
      (fun m _ => hg0 m) hs
    rw [sum_map] at h3
    refine le_trans (le_of_eq ?_) h3
    exact (sum_attach (Icc 1 X) g).symm
  calc _ ≤ 1 / (X : ℝ) * (X * ∏ p ∈ (X + 1).primesBelow, ∑' j : ℕ, g (p ^ j)) := by
        gcongr; exact h1.trans (by gcongr)
    _ = ∏ p ∈ (X + 1).primesBelow, ∑' j : ℕ, g (p ^ j) := by field_simp
    _ = _ := by
        refine prod_congr rfl fun p hp => ?_
        have hpp := Nat.prime_of_mem_primesBelow hp
        rw [(hgs p hpp).tsum_eq_zero_add, pow_zero, hg1]
        congr 1
        exact tsum_congr fun j => hgp p hpp j

end ErdosBarrierHeights
