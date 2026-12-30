import Conjectures.FredericksonYepremyanOddAffine.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The binary slice in even characteristic

Section 2 of `results/frederickson-yepremyan-odd-affine/PROOF.md`: Theorem 2.1 (`theorem_2_1`).
The proof here squares the relation instead of comparing ranks over the two fields.
-/

namespace FredericksonYepremyanOddAffine

open Finset
open scoped Classical

variable {F : Type*} [Field F]

variable (F) in
/-- The set `{1} × F₂ⁿ⁻¹` of vectors with first coordinate `1` and all coordinates in `{0, 1}`. -/
noncomputable def binarySlice [Fintype F] (n : ℕ) (hn : 1 ≤ n) : Finset (Fin n → F) :=
  univ.filter fun v => v ⟨0, hn⟩ = 1 ∧ ∀ i, v i = 0 ∨ v i = 1

theorem card_binarySlice [Fintype F] (n : ℕ) (hn : 1 ≤ n) :
    (binarySlice F n hn).card = 2 ^ (n - 1) := by
  have h : binarySlice F n hn =
      Fintype.piFinset fun i : Fin n => if i = ⟨0, hn⟩ then ({1} : Finset F) else {0, 1} := by
    ext v
    simp only [binarySlice, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h0, h⟩ i
      split_ifs with hi
      · simp [hi, h0]
      · simpa using h i
    · intro h
      have h0 := h ⟨0, hn⟩
      simp only [ite_true, mem_singleton] at h0
      refine ⟨h0, fun i => ?_⟩
      have hi := h i
      split_ifs at hi with hi'
      · right; simpa using hi
      · simpa using hi
  have hcard : ∀ i : Fin n, (if i = ⟨0, hn⟩ then ({1} : Finset F) else {0, 1}).card =
      if i = ⟨0, hn⟩ then 1 else 2 := by
    intro i
    split_ifs
    · simp
    · exact card_pair zero_ne_one
  rw [h, Fintype.card_piFinset, prod_congr rfl fun i _ => hcard i, prod_ite]
  simp [filter_ne', card_erase_of_mem]

theorem charP_two [Fintype F] {a : ℕ} (hq : Fintype.card F = 2 ^ a) : CharP F 2 := by
  obtain ⟨p, hp⟩ := CharP.exists F
  obtain ⟨n, hpp, hn⟩ := FiniteField.card F p
  have h1 : p ∣ 2 ^ a := by rw [← hq, hn]; exact dvd_pow_self p n.2.ne'
  have h2 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 (hpp.dvd_of_dvd_pow h1)
  rwa [h2] at hp

/-- The binary slice has no generic solution of an equation of odd length with nonzero
coefficients. -/
theorem binarySlice_not_generic [Fintype F] [CharP F 2] {n k : ℕ} (hn : 1 ≤ n)
    (lam : Fin (2 * k + 1) → F) (hlam : ∀ i, lam i ≠ 0) (x : Fin (2 * k + 1) → Fin n → F)
    (hx : ∀ i, x i ∈ binarySlice F n hn) : ¬ IsGenericSolution lam x := by
  rintro ⟨h0, hg⟩
  have hx' : ∀ i, x i ⟨0, hn⟩ = 1 ∧ ∀ j, x i j = 0 ∨ x i j = 1 := fun i =>
    (mem_filter.1 (hx i)).2
  have hsq : ∑ i, (fun i => lam i ^ 2) i • x i = 0 := by
    funext j
    have hj := congrFun h0 j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
    have h2 := congrArg (· ^ 2) hj
    simp only [CharTwo.sum_sq, mul_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h2
    rw [← h2]
    refine sum_congr rfl fun i _ => ?_
    rcases (hx' i).2 j with h | h <;> simp [h]
  have hc : ∃ c : F, (fun i => lam i ^ 2) = c • lam := by
    by_contra hc
    exact hg _ hc hsq
  obtain ⟨c, hc⟩ := hc
  have hlc : ∀ i, lam i = c := by
    intro i
    have := congrFun hc i
    simp only [Pi.smul_apply, smul_eq_mul, sq] at this
    exact mul_right_cancel₀ (hlam i) this
  have h1 := congrFun h0 ⟨0, hn⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, (hx' _).1, mul_one, hlc,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 : ((2 * k + 1 : ℕ) : F) = 1 := by
    push_cast
    rw [CharTwo.two_eq_zero, zero_mul, zero_add]
  rw [h2, one_mul] at h1
  exact hlam 0 (by rw [hlc, h1])

/-- **Theorem 2.1.** If `q = 2 ^ a` with `a ≥ 2` and `n ≥ 1`, then the binary slice has size
`2 ^ (n - 1) = N ^ (1 / a) / 2 = N ^ (1 / log₂ q) / 2` and contains no generic solution of any equation
in `2 k + 1` variables with nonzero coefficients, for every `k ≥ 0`. -/
theorem theorem_2_1 [Fintype F] {a : ℕ} (ha : 2 ≤ a) (hq : Fintype.card F = 2 ^ a)
    {n : ℕ} (hn : 1 ≤ n) :
    (binarySlice F n hn).card = 2 ^ (n - 1) ∧
    ((binarySlice F n hn).card : ℝ) = 1 / 2 * ((Fintype.card F : ℝ) ^ n) ^ (1 / (a : ℝ)) ∧
    ((binarySlice F n hn).card : ℝ) =
      1 / 2 * ((Fintype.card F : ℝ) ^ n) ^ (1 / Real.logb 2 (Fintype.card F)) ∧
    ∀ k : ℕ, ∀ lam : Fin (2 * k + 1) → F, (∀ i, lam i ≠ 0) → ∀ x : Fin (2 * k + 1) → Fin n → F,
      (∀ i, x i ∈ binarySlice F n hn) → ¬ IsGenericSolution lam x := by
  have := charP_two hq
  have hlog : Real.logb 2 (Fintype.card F) = a := by
    rw [hq]; push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hs : ((binarySlice F n hn).card : ℝ) =
      1 / 2 * ((Fintype.card F : ℝ) ^ n) ^ (1 / (a : ℝ)) := by
    rw [card_binarySlice, hq]
    push_cast
    rw [← pow_mul, mul_comm a n, pow_mul, one_div (a : ℝ),
      Real.pow_rpow_inv_natCast (by positivity) (by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    ring
  refine ⟨card_binarySlice n hn, hs, by rw [hlog]; exact hs, fun k lam hlam x hx => ?_⟩
  exact binarySlice_not_generic hn lam hlam x hx

end FredericksonYepremyanOddAffine
