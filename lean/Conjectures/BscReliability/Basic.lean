import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Binary symmetric channel: words, output law and a binomial count

Basic definitions for `Conjectures.BscReliability`.  A word of length `n` is a function
`Fin n → Bool`; Hamming distance is Mathlib's `hammingDist`.  The output law of the binary
symmetric channel with crossover `p` is `W p x y = p ^ d(x,y) * (1 - p) ^ (n - d(x,y))`.
-/

namespace BscReliability

open Finset Polynomial

/-- Binary words of length `n`. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- Output law of the binary symmetric channel with crossover probability `p`: the probability
that input `x` produces output `y`. -/
noncomputable def W {n : ℕ} (p : ℝ) (x y : Word n) : ℝ :=
  p ^ hammingDist x y * (1 - p) ^ (n - hammingDist x y)

lemma W_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : Word n) : 0 ≤ W p x y := by
  unfold W; have : 0 ≤ 1 - p := by linarith
  positivity

/-- Sum over words of a product of coordinate factors. -/
lemma sum_prod_word {R : Type*} [CommSemiring R] {n : ℕ} (f : Fin n → Bool → R) :
    ∑ y : Word n, ∏ i, f i (y i) = ∏ i, ∑ b, f i b := by
  rw [prod_univ_sum (fun _ => univ) f, Fintype.piFinset_univ]

lemma card_agree {n : ℕ} (x y : Word n) :
    #(univ.filter fun i => x i = y i) = n - hammingDist x y := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => x i = y i)
  simp only [card_univ, Fintype.card_fin] at h
  have h2 : #(univ.filter fun i => ¬ x i = y i) = hammingDist x y := rfl
  omega

lemma prod_ite_eq_pow {R : Type*} [CommMonoid R] {n : ℕ} (x y : Word n) (a b : R) :
    ∏ i, (if x i = y i then a else b) = a ^ (n - hammingDist x y) * b ^ hammingDist x y := by
  rw [prod_ite, prod_const, prod_const, card_agree]
  rfl

lemma W_eq_prod {n : ℕ} (p : ℝ) (x y : Word n) :
    W p x y = ∏ i, (if x i = y i then 1 - p else p) := by
  rw [prod_ite_eq_pow, W, mul_comm]

lemma pow_card_eq_prod {R : Type*} [CommMonoid R] {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (a : R) : a ^ #(univ.filter P) = ∏ i, (if P i then a else 1) := by
  rw [prod_ite, prod_const, prod_const_one, mul_one]

/-- Number of coordinates where `x` and `x'` differ and the output `y` disagrees with `x`. -/
def kf {n : ℕ} (x x' y : Word n) : ℕ := #(univ.filter fun i => x i ≠ x' i ∧ y i ≠ x i)

lemma kf_le {n : ℕ} (x x' y : Word n) : kf x x' y ≤ hammingDist x x' := by
  unfold kf hammingDist
  exact card_le_card (fun i => by simp only [mem_filter, mem_univ, true_and]; exact fun h => h.1)

/-- The distance difference is determined by `kf`. -/
lemma dist_sub_dist {n : ℕ} (x x' y : Word n) :
    (hammingDist x y : ℤ) - hammingDist x' y = 2 * kf x x' y - hammingDist x x' := by
  unfold hammingDist kf
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases x i <;> cases x' i <;> cases y i <;> simp

lemma gen_fun {n : ℕ} (p : ℝ) (x x' : Word n) :
    ∑ y : Word n, C (W p x y) * X ^ kf x x' y =
      (C (1 - p) + C p * X) ^ hammingDist x x' := by
  have hy : ∀ y : Word n, C (W p x y) * (X : ℝ[X]) ^ kf x x' y =
      ∏ i, (C (if x i = y i then 1 - p else p) *
        (if x i ≠ x' i ∧ y i ≠ x i then X else 1)) := by
    intro y
    rw [prod_mul_distrib, W_eq_prod, map_prod, kf, pow_card_eq_prod]
  simp_rw [hy]
  rw [sum_prod_word (fun i b => C (if x i = b then 1 - p else p) *
    (if x i ≠ x' i ∧ b ≠ x i then (X : ℝ[X]) else 1))]
  have hfac : ∀ i, ∑ b : Bool, C (if x i = b then 1 - p else p) *
      (if x i ≠ x' i ∧ b ≠ x i then (X : ℝ[X]) else 1) =
      if x i ≠ x' i then C (1 - p) + C p * X else 1 := by
    intro i
    rw [Fintype.sum_bool]
    cases x i <;> cases x' i <;> simp [add_comm, map_sub]
  simp_rw [hfac]
  unfold hammingDist
  rw [pow_card_eq_prod]

/-- Exact distribution of `kf`: a binomial law. -/
lemma sum_W_kf_eq {n : ℕ} {p : ℝ} (hp : p ≠ 0) (x x' : Word n) (j : ℕ) :
    ∑ y ∈ univ.filter (fun y => kf x x' y = j), W p x y =
      (hammingDist x x').choose j * p ^ j * (1 - p) ^ (hammingDist x x' - j) := by
  have h := congrArg (fun P : ℝ[X] => P.coeff j) (gen_fun p x x')
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow] at h
  rw [sum_filter]
  have hl : ∑ y : Word n, (if kf x x' y = j then W p x y else 0) =
      ∑ y : Word n, W p x y * if j = kf x x' y then 1 else 0 := by
    refine sum_congr rfl fun y _ => ?_
    by_cases h : kf x x' y = j
    · simp [h]
    · have h2 : ¬ j = kf x x' y := fun h' => h h'.symm
      simp [h, h2]
  rw [hl, h]
  have hfac : C (1 - p) + C p * (X : ℝ[X]) = C p * (X + C ((1 - p) / p)) := by
    rw [mul_add, ← C_mul, mul_div_cancel₀ _ hp, add_comm]
  rw [hfac, mul_pow, ← C_pow, coeff_C_mul, coeff_X_add_C_pow]
  set l := hammingDist x x'
  rcases le_or_gt j l with hj | hj
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
    rw [hm, Nat.add_sub_cancel_left, div_pow, pow_add]
    field_simp
  · rw [Nat.choose_eq_zero_of_lt hj]; simp

/-- Expectation of any function of `kf` under the channel law. -/
lemma sum_W_mul_kf {n : ℕ} {p : ℝ} (hp : p ≠ 0) (x x' : Word n) (g : ℕ → ℝ) :
    ∑ y : Word n, W p x y * g (kf x x' y) =
      ∑ j ∈ range (hammingDist x x' + 1),
        (hammingDist x x').choose j * p ^ j * (1 - p) ^ (hammingDist x x' - j) * g j := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (hammingDist x x' + 1))
    (g := fun y => kf x x' y) (fun y _ => mem_range.2 (Nat.lt_succ_of_le (kf_le x x' y)))]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_W_kf_eq hp, sum_mul]
  refine sum_congr rfl fun y hy => ?_
  rw [(mem_filter.1 hy).2]

end BscReliability
