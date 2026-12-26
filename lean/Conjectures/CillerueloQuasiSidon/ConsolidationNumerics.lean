import Conjectures.CillerueloQuasiSidon.ConsolidationLists
import Conjectures.CillerueloQuasiSidon.ManyPrimes
import Conjectures.CillerueloQuasiSidon.StageExists
import Conjectures.CillerueloQuasiSidon.PackedTriples
import Conjectures.CillerueloQuasiSidon.PlaneLineSet
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-!
# The numbers of the consolidation of the three lowest positions

The last stage of a generation has, in its three lowest positions, a line over `𝔽_p` (`p` choices),
a line of a plane over `𝔽_Q` (`Q` choices) and an option (`R` choices), of radices `4 p²`, `4 Q²`
and `Rd`, with `256 R² ≤ Rd ≤ 512 R²`. The digits of one label in these three positions, packed in
any order with any radices, form a set with at most `64 R p Q` differences
(`card_triple_diff_opt`). `exists_consolidation_opt` chooses for them the data of the next
generation: a prime `q'` with `1024 (pQR)² < q' ≤ 2048 (pQR)²`, `R' = 4 p Q R` choices, prime steps
in `(32 pQR, 128 pQR]` and a multiplier, such that every old digit and every new option are decoded
from their sum. The radix `B = 16 p² Q² Rd` of the consolidated position satisfies
`2 q' ≤ B ≤ 512 R'²` and `256 R'² ≤ B ≤ 512 R'²`, so the invariant `256 R² ≤ Rd ≤ 512 R²` of the
generation (see `opt_pq_le`) is kept for the next generation.
-/

open Finset

namespace CillerueloQuasiSidon

/-- The differences of a packed triple of an option, a line of a plane over `𝔽_Q` and a line over
`𝔽_p`, in any order. -/
theorem card_triple_diff_opt (q p Q : ℕ) [NeZero q] [Fact Q.Prime] [NeZero p] (lam : ZMod q)
    (a R : ℕ) (v : ZMod Q × ZMod Q) (s : ZMod p) (m₁ m₂ : ℤ) :
    (diffSet (packTriple m₁ m₂ ((range R).image fun x => (optDigit q lam a x : ℤ))
      (planeSet Q v) (lineSet p s))).card ≤ 64 * (R * p * Q) := by
  refine (card_diff_packTriple _ _ _ _ _).trans ?_
  have h1 := card_option_diff q lam a R
  have h2 := card_planeSet_diff Q v
  have h3 := card_line_diff p s
  calc _ ≤ (4 * R) * (4 * Q) * (4 * p) := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ = 64 * (R * p * Q) := by ring

/-- The line digits first, then the plane line, then the option (the order of the unexchanged
layout of the last stage). -/
theorem card_triple_diff_opt' (q p Q : ℕ) [NeZero q] [Fact Q.Prime] [NeZero p] (lam : ZMod q)
    (a R : ℕ) (v : ZMod Q × ZMod Q) (s : ZMod p) (m₁ m₂ : ℤ) :
    (diffSet (packTriple m₁ m₂ (lineSet p s) (planeSet Q v)
      ((range R).image fun x => (optDigit q lam a x : ℤ)))).card ≤ 64 * (R * p * Q) := by
  refine (card_diff_packTriple _ _ _ _ _).trans ?_
  have h1 := card_option_diff q lam a R
  have h2 := card_planeSet_diff Q v
  have h3 := card_line_diff p s
  calc _ ≤ (4 * p) * (4 * Q) * (4 * R) := Nat.mul_le_mul (Nat.mul_le_mul h3 h2) h1
    _ = 64 * (R * p * Q) := by ring

/-- **The parameters of the consolidation.** -/
theorem exists_consolidation_opt (k : ℕ) :
    ∃ N₀ : ℕ, ∀ (R p Q Rd : ℕ), 0 < R → 0 < p → 0 < Q → 256 * R ^ 2 ≤ Rd → Rd ≤ 512 * R ^ 2 →
      N₀ ≤ 32 * (p * Q * R) → ∀ (n : ℕ), 8 * k ≤ n → ∀ B : ℕ → Finset ℤ,
      (∀ i < n, (diffSet (B i)).card ≤ 64 * (R * p * Q)) →
      ∃ q' R' : ℕ, ∃ step : ℕ → ℕ, q'.Prime ∧ 1024 * (p * Q * R) ^ 2 < q' ∧
        q' ≤ 2048 * (p * Q * R) ^ 2 ∧ R' = 4 * (p * Q * R) ∧ 2 * q' ≤ 16 * p ^ 2 * Q ^ 2 * Rd ∧
        256 * R' ^ 2 ≤ 16 * p ^ 2 * Q ^ 2 * Rd ∧ 16 * p ^ 2 * Q ^ 2 * Rd ≤ 512 * R' ^ 2 ∧
        R' ≤ q' ∧
        (∀ j < 3 * k * 8 ^ k, (step j).Prime ∧ 32 * (p * Q * R) < step j ∧
          step j ≤ 4 * (32 * (p * Q * R))) ∧
        (∀ j < 3 * k * 8 ^ k, ∀ j' < 3 * k * 8 ^ k, step j = step j' → j = j') ∧
        ∃ lam : ZMod q', lam ≠ 0 ∧ ∃ f g : ℕ → ℕ, (∀ i < k, f i < n) ∧
          (∀ i < k, ∀ i' < k, f i = f i' → i = i') ∧
          (∀ j < k, g j < 3 * k * 8 ^ k) ∧
          (∀ j < k, ∀ j' < k, g j = g j' → j = j') ∧
          ∀ i < k, ∀ j < k, ∀ x < R', ∀ x' < R', ∀ b ∈ B (f i), ∀ b' ∈ B (f i),
            (optDigit q' lam (step (g j)) x : ℤ) + b = optDigit q' lam (step (g j)) x' + b' →
              x = x' ∧ b = b' := by
  obtain ⟨N₁, hN₁⟩ := many_primes (3 * k * 8 ^ k)
  refine ⟨N₁, fun R p Q Rd hR hp hQ hRd1 hRd2 hN n hn B hB => ?_⟩
  set N := 32 * (p * Q * R) with hNdef
  have hX : 0 < p * Q * R := by positivity
  obtain ⟨step, hstep, hstepinj⟩ := exists_prime_steps (3 * k * 8 ^ k) N (hN₁ N hN)
  obtain ⟨q', hq', hq1, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul (1024 * (p * Q * R) ^ 2)
    (by positivity)
  have : Fact q'.Prime := ⟨hq'⟩
  have hXX : p * Q * R ≤ (p * Q * R) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
  have hstepq : ∀ j < 3 * k * 8 ^ k, step j < q' := fun j hj => by
    have := (hstep j hj).2.2
    omega
  have hunit : ∀ j < 3 * k * 8 ^ k, (step j : ZMod q') ≠ 0 := by
    intro j hj h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (hstep j hj).1.pos h
    have := hstepq j hj
    omega
  have hRD : 4 * (4 * (p * Q * R)) * (64 * (R * p * Q)) ≤ q' - 1 := by
    have e : 4 * (4 * (p * Q * R)) * (64 * (R * p * Q)) = 1024 * (p * Q * R) ^ 2 := by ring
    omega
  obtain ⟨lam, hlam, f, g, hf, hg, hfinj, hginj, hdec⟩ :=
    exists_consolidation_lists q' (4 * (p * Q * R)) (64 * (R * p * Q)) k n (3 * k * 8 ^ k)
      (by omega) B hB step hstepinj hunit hRD hn le_rfl
  have e2 : 16 * p ^ 2 * Q ^ 2 * (256 * R ^ 2) = 4096 * (p * Q * R) ^ 2 := by ring
  have e3 : 16 * p ^ 2 * Q ^ 2 * (512 * R ^ 2) = 8192 * (p * Q * R) ^ 2 := by ring
  have e4 : 512 * (4 * (p * Q * R)) ^ 2 = 8192 * (p * Q * R) ^ 2 := by ring
  have e5 : 256 * (4 * (p * Q * R)) ^ 2 = 4096 * (p * Q * R) ^ 2 := by ring
  have m1 : 16 * p ^ 2 * Q ^ 2 * (256 * R ^ 2) ≤ 16 * p ^ 2 * Q ^ 2 * Rd :=
    Nat.mul_le_mul_left _ hRd1
  have m2 : 16 * p ^ 2 * Q ^ 2 * Rd ≤ 16 * p ^ 2 * Q ^ 2 * (512 * R ^ 2) :=
    Nat.mul_le_mul_left _ hRd2
  refine ⟨q', 4 * (p * Q * R), step, hq', hq1, by omega, rfl, by omega, by omega, by omega, by omega,
    hstep, hstepinj, lam, hlam, f, g, hf, hfinj, hg, hginj, ?_⟩
  exact hdec

end CillerueloQuasiSidon
