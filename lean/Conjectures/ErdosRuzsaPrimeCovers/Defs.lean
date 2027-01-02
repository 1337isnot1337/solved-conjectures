import Conjectures.ErdosRuzsaPrimeCovers.Sums

/-!
# Definitions and the three cited theorems

* `survivors N a P r z` is the number of integers `n` with `a < n ≤ a + N` that avoid the chosen
  class `r p` modulo every selected prime `p ∈ P` with `p ≤ z`.
* `Vsel P y = ∏_{q ≤ y, q ∈ P} (1 - 1/q)` and `Momit P y = ∑_{q ≤ y, q ∉ P} log q / q`
  (over primes `q`).
* `Vb z = ∏_{p < z} (1 - 1/p)` over all primes.
* `roughCount x y z` counts the integers of `(x, x + y]` with no prime factor below `z`.

The cited published theorems are the explicit hypotheses `MertensProductTheorem` and
`IwaniecLinearSieveCubeRoot`.
-/

namespace ErdosRuzsaPrimeCovers

open Finset Real

/-- `n` avoids the chosen classes of all selected primes `p ≤ z`. -/
def Avoids (P : Finset ℕ) (r : ℕ → ℤ) (z : ℝ) (n : ℤ) : Prop :=
  ∀ p ∈ P, p.Prime → (p : ℝ) ≤ z → ¬ n ≡ r p [ZMOD p]

/-- `S(z)`: the number of `n ∈ (a, a + N]` avoiding the selected classes with modulus `≤ z`. -/
noncomputable def survivors (N : ℕ) (a : ℤ) (P : Finset ℕ) (r : ℕ → ℤ) (z : ℝ) : ℕ := by
  classical exact ((Ioc a (a + N)).filter (fun n => Avoids P r z n)).card

/-- The primes `q ≤ y`. -/
noncomputable def primesLe (y : ℝ) : Finset ℕ := Nat.primesBelow (⌊y⌋₊ + 1)

/-- `V = ∏_{q ≤ y, q ∈ P} (1 - 1/q)`. -/
noncomputable def Vsel (P : Finset ℕ) (y : ℝ) : ℝ := by
  classical exact ∏ q ∈ (primesLe y).filter (· ∈ P), (1 - 1 / (q : ℝ))

/-- `M = ∑_{q ≤ y, q ∉ P} log q / q`. -/
noncomputable def Momit (P : Finset ℕ) (y : ℝ) : ℝ := by
  classical exact ∑ q ∈ (primesLe y).filter (· ∉ P), Real.log q / q

/-- `V(z) = ∏_{p < z} (1 - 1/p)` over all primes. -/
noncomputable def Vb (z : ℝ) : ℝ := ∏ p ∈ Nat.primesBelow ⌈z⌉₊, (1 - 1 / (p : ℝ))

/-- **Mertens' product theorem** (Mertens 1874):
`∏_{p ≤ x} (1 - 1/p) = e^{-γ} / log x · (1 + O(1 / log x))`. -/
def MertensProductTheorem : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |(∏ p ∈ primesLe x, (1 - 1 / (p : ℝ))) * Real.exp eulerMascheroniConstant *
        Real.log x - 1| ≤ C / Real.log x

/-- The number of `n ∈ (x, x + y]` with no prime factor `p < z`. -/
noncomputable def roughCount (x y : ℕ) (z : ℝ) : ℕ := by
  classical exact
    ((Ioc x (x + y)).filter (fun n => ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬ p ∣ n)).card

/-- **Iwaniec's linear sieve at the cube root** (Iwaniec, *On the error term in the linear
sieve*, Acta Arith. 19 (1971), Theorem 1, with `k = 1` and `s = 3`): for integers in an
interval of length `y` and `z = y^{1/3}`, the sifted count lies between
`y V(z) (f(3) - O(1/log y))` and `y V(z) (F(3) + O(1/log y))`, where
`f(3) = 2 e^γ log 2 / 3` and `F(3) = 2 e^γ / 3` are the linear sieve functions. In Iwaniec's own
normalization these are `1 - f(3) / 3` and `1 + F(3) / 3`, and his error term is `O(1 / log y)` for
fixed `s = 3` and `k = 1`. -/
def IwaniecLinearSieveCubeRoot : Prop :=
  ∃ C y₀ : ℝ, ∀ x y : ℕ, y₀ ≤ y →
    (y : ℝ) * Vb ((y : ℝ) ^ (1 / 3 : ℝ)) *
        (2 * Real.exp eulerMascheroniConstant * Real.log 2 / 3 - C / Real.log y) ≤
      (roughCount x y ((y : ℝ) ^ (1 / 3 : ℝ)) : ℝ) ∧
    (roughCount x y ((y : ℝ) ^ (1 / 3 : ℝ)) : ℝ) ≤
      (y : ℝ) * Vb ((y : ℝ) ^ (1 / 3 : ℝ)) *
        (2 * Real.exp eulerMascheroniConstant / 3 + C / Real.log y)

/-! ### Elementary facts -/

theorem mem_primesLe {y : ℝ} (hy : 0 ≤ y) {p : ℕ} : p ∈ primesLe y ↔ p.Prime ∧ (p : ℝ) ≤ y := by
  unfold primesLe
  rw [Nat.mem_primesBelow, Nat.lt_succ_iff, Nat.le_floor_iff hy]
  tauto

theorem mem_primesBelow_ceil {z : ℝ} {p : ℕ} :
    p ∈ Nat.primesBelow ⌈z⌉₊ ↔ p.Prime ∧ (p : ℝ) < z := by
  rw [Nat.mem_primesBelow, Nat.lt_ceil]; tauto

theorem one_sub_inv_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ 1 - 1 / (p : ℝ) := by
  have : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  rw [sub_nonneg, div_le_one (by linarith)]; exact this

theorem one_sub_inv_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) := by
  have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [sub_pos, div_lt_one (by linarith)]; exact this

theorem one_sub_inv_le_one (p : ℕ) : 1 - 1 / (p : ℝ) ≤ 1 := by
  have : 0 ≤ 1 / (p : ℝ) := by positivity
  linarith

theorem prod_one_sub_pos (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    0 < ∏ p ∈ s, (1 - 1 / (p : ℝ)) :=
  prod_pos fun p hp => one_sub_inv_pos (hs p hp)

theorem prod_one_sub_le_one (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∏ p ∈ s, (1 - 1 / (p : ℝ)) ≤ 1 :=
  prod_le_one₀ (fun p hp => one_sub_inv_nonneg (hs p hp)) fun p _ => one_sub_inv_le_one p

theorem prod_one_sub_anti {s t : Finset ℕ} (hst : s ⊆ t) (ht : ∀ p ∈ t, p.Prime) :
    ∏ p ∈ t, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ)) := by
  rw [← prod_sdiff hst]
  apply mul_le_of_le_one_left
  · exact prod_nonneg fun p hp => one_sub_inv_nonneg (ht p (hst hp))
  · exact prod_le_one₀ (fun p hp => one_sub_inv_nonneg (ht p (mem_sdiff.1 hp).1))
      fun p _ => one_sub_inv_le_one p

theorem Vb_pos (z : ℝ) : 0 < Vb z :=
  prod_one_sub_pos _ fun _ hp => Nat.prime_of_mem_primesBelow hp

theorem Vb_le_one (z : ℝ) : Vb z ≤ 1 :=
  prod_one_sub_le_one _ fun _ hp => Nat.prime_of_mem_primesBelow hp

theorem Vb_anti {z z' : ℝ} (h : z ≤ z') : Vb z' ≤ Vb z := by
  apply prod_one_sub_anti
  · intro p hp
    rw [mem_primesBelow_ceil] at hp ⊢
    exact ⟨hp.1, lt_of_lt_of_le hp.2 h⟩
  · intro p hp; exact Nat.prime_of_mem_primesBelow hp

theorem Vsel_pos (P : Finset ℕ) (y : ℝ) : 0 < Vsel P y := by
  classical
  unfold Vsel
  exact prod_one_sub_pos _ fun p hp =>
    Nat.prime_of_mem_primesBelow (mem_filter.1 hp).1

theorem Momit_nonneg (P : Finset ℕ) (y : ℝ) : 0 ≤ Momit P y := by
  classical
  unfold Momit
  exact sum_nonneg fun q _ => div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg q)

end ErdosRuzsaPrimeCovers
