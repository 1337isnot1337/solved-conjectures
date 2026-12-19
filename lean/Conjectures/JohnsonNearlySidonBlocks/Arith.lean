import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Arithmetic lemmas for the coarse progressions

* divisible-difference lists (`(a i - a j) ∣ a i` for `i ≠ j`),
* vanishing power sums force zero coefficients,
* Lagrange interpolation at zero with integral coefficients,
* uniqueness of base-`K` expansions with small digits.
-/

namespace JohnsonNearlySidonBlocks

open Finset Polynomial

/-! ## Divisible-difference lists -/

/-- `ddSeq n i` for `i ≤ n`: a list of `n + 1` distinct positive integers with
`(a i - a j) ∣ a i`. Start with `1`; translate by the product and adjoin the product. -/
def ddSeq : ℕ → ℕ → ℤ
  | 0 => fun _ => 1
  | n + 1 => fun i => if i ≤ n then ddSeq n i + ∏ k ∈ range (n + 1), ddSeq n k
      else ∏ k ∈ range (n + 1), ddSeq n k

lemma ddSeq_props (n : ℕ) :
    (∀ i ≤ n, 0 < ddSeq n i) ∧
      ∀ i ≤ n, ∀ j ≤ n, i ≠ j → ddSeq n i ≠ ddSeq n j ∧ (ddSeq n i - ddSeq n j) ∣ ddSeq n i := by
  induction n with
  | zero =>
    refine ⟨fun i _ => by simp [ddSeq], fun i hi j hj hij => ?_⟩
    omega
  | succ n ih =>
    obtain ⟨hpos, hdd⟩ := ih
    set M := ∏ k ∈ range (n + 1), ddSeq n k with hM
    have hMpos : 0 < M := prod_pos fun k hk => hpos k (by simp at hk; omega)
    have hdvdM : ∀ i ≤ n, ddSeq n i ∣ M := fun i hi =>
      dvd_prod_of_mem _ (by simp; omega)
    have hval : ∀ i, ddSeq (n + 1) i = if i ≤ n then ddSeq n i + M else M := fun i => by
      simp [ddSeq, hM]
    refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
    · rw [hval]; split_ifs with h
      · have := hpos i h; omega
      · exact hMpos
    · rw [hval i, hval j]
      by_cases hi' : i ≤ n <;> by_cases hj' : j ≤ n
      · simp only [hi', hj', ite_true]
        obtain ⟨hne, hd⟩ := hdd i hi' j hj' hij
        refine ⟨by omega, ?_⟩
        have : ddSeq n i + M - (ddSeq n j + M) = ddSeq n i - ddSeq n j := by ring
        rw [this]
        exact dvd_add hd (hd.trans (hdvdM i hi'))
      · simp only [hi', hj', ite_true, ite_false]
        have := hpos i hi'
        refine ⟨by omega, ?_⟩
        rw [show ddSeq n i + M - M = ddSeq n i by ring]
        exact dvd_add dvd_rfl (hdvdM i hi')
      · simp only [hi', hj', ite_true, ite_false]
        have := hpos j hj'
        refine ⟨by omega, ?_⟩
        rw [show M - (ddSeq n j + M) = -ddSeq n j by ring, neg_dvd]
        exact hdvdM j hj'
      · omega

/-! ## Vanishing power sums -/

/-- If `∑_{i ∈ I} z_i a_i^j = 0` for all `j < #I` and the nodes are distinct, then `z = 0`
on `I`. -/
lemma eq_zero_of_power_sums {ι : Type*} [DecidableEq ι] (I : Finset ι) (a z : ι → ℤ)
    (hinj : Set.InjOn a I) (hs : ∀ j < I.card, ∑ i ∈ I, z i * a i ^ j = 0) :
    ∀ i ∈ I, z i = 0 := by
  intro i0 hi0
  let p : ℤ[X] := ∏ l ∈ I.erase i0, (X - C (a l))
  have hdeg : p.natDegree < I.card := by
    have h1 : p.natDegree ≤ ∑ l ∈ I.erase i0, (X - C (a l)).natDegree := natDegree_prod_le _ _
    have h2 : ∑ l ∈ I.erase i0, (X - C (a l)).natDegree = (I.erase i0).card := by
      rw [sum_congr rfl (fun l _ => natDegree_X_sub_C (a l))]; simp
    rw [card_erase_of_mem hi0] at h2
    have : 0 < I.card := card_pos.2 ⟨i0, hi0⟩
    omega
  have hsum : ∑ i ∈ I, z i * p.eval (a i) = 0 := by
    simp_rw [eval_eq_sum_range' hdeg, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun j hj => ?_
    have := hs j (by simpa using hj)
    calc ∑ i ∈ I, z i * (p.coeff j * a i ^ j) = p.coeff j * ∑ i ∈ I, z i * a i ^ j := by
          rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [this, mul_zero]
  have hzero : ∀ i ∈ I, i ≠ i0 → p.eval (a i) = 0 := by
    intro i hi hne
    simp only [p, eval_prod, eval_sub, eval_X, eval_C]
    exact prod_eq_zero (mem_erase.2 ⟨hne, hi⟩) (sub_self _)
  have hne0 : p.eval (a i0) ≠ 0 := by
    simp only [p, eval_prod, eval_sub, eval_X, eval_C]
    refine prod_ne_zero_iff.2 fun l hl => sub_ne_zero.2 fun h => ?_
    exact (mem_erase.1 hl).1 (hinj (mem_erase.1 hl).2 hi0 h.symm)
  rw [← add_sum_erase _ _ hi0, sum_eq_zero (fun i hi => by
    rw [hzero i (mem_erase.1 hi).2 (mem_erase.1 hi).1, mul_zero]), add_zero] at hsum
  exact (mul_eq_zero.1 hsum).resolve_right hne0

/-! ## Lagrange interpolation at zero -/

/-- The integral Lagrange weight at zero: `∏_{l ≠ k} a_l / (a_l - a_k)`. -/
def lagW {ι : Type*} [DecidableEq ι] (I : Finset ι) (a : ι → ℤ) (k : ι) : ℤ :=
  ∏ l ∈ I.erase k, a l / (a l - a k)

lemma lagW_sum {ι : Type*} [DecidableEq ι] (I : Finset ι) (a : ι → ℤ)
    (hinj : Set.InjOn a I) (hdvd : ∀ k ∈ I, ∀ l ∈ I, k ≠ l → (a l - a k) ∣ a l) :
    ∀ j < I.card, ∑ k ∈ I, lagW I a k * a k ^ j = if j = 0 then 1 else 0 := by
  intro j hj
  have hinjQ : Set.InjOn (fun i => (a i : ℚ)) I := fun x hx y hy hxy =>
    hinj hx hy (Int.cast_injective hxy)
  have hdeg : ((X : ℚ[X]) ^ j).degree < I.card := by
    rw [degree_X_pow]; exact_mod_cast hj
  have key := congrArg (eval (0 : ℚ)) (Lagrange.eq_interpolate (v := fun i => (a i : ℚ)) hinjQ hdeg)
  simp only [eval_pow, eval_X, Lagrange.interpolate, LinearMap.coe_mk, AddHom.coe_mk,
    eval_finsetSum, eval_mul, eval_C] at key
  have hbasis : ∀ k ∈ I, (Lagrange.basis I (fun i => (a i : ℚ)) k).eval 0 = (lagW I a k : ℚ) := by
    intro k hk
    simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub,
      eval_X, lagW]
    push_cast
    refine prod_congr rfl fun l hl => ?_
    have hne : a l - a k ≠ 0 := sub_ne_zero.2 fun h =>
      (mem_erase.1 hl).1 (hinj (mem_erase.1 hl).2 hk h)
    rw [Int.cast_div (hdvd k hk l (mem_erase.1 hl).2 (Ne.symm (mem_erase.1 hl).1))
      (by exact_mod_cast hne)]
    have hneQ : ((a l : ℚ) - a k) ≠ 0 := by exact_mod_cast hne
    have hneQ' : ((a k : ℚ) - a l) ≠ 0 := by
      intro h; apply hneQ; linarith
    push_cast
    field_simp
    ring
  rw [sum_congr rfl fun k hk => by rw [hbasis k hk]] at key
  have : (((∑ k ∈ I, lagW I a k * a k ^ j : ℤ)) : ℚ) = ((if j = 0 then 1 else 0 : ℤ) : ℚ) := by
    push_cast
    rw [sum_congr rfl (fun k _ => mul_comm _ _), ← key]
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp
    · simp [Nat.pos_iff_ne_zero.1 h]
  exact_mod_cast this

/-! ## Base-`K` expansions with small digits -/

lemma eq_zero_of_base_sum (K : ℤ) (hK : 0 < K) :
    ∀ (n : ℕ) (w : ℕ → ℤ), (∀ j < n, |w j| < K) → ∑ j ∈ range n, K ^ j * w j = 0 →
      ∀ j < n, w j = 0 := by
  intro n
  induction n with
  | zero => intro w _ _ j hj; omega
  | succ n ih =>
    intro w hw hs
    rw [sum_range_succ'] at hs
    simp only [pow_zero, one_mul] at hs
    have hrest : ∑ j ∈ range n, K ^ (j + 1) * w (j + 1) = K * ∑ j ∈ range n, K ^ j * w (j + 1) := by
      rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
    rw [hrest] at hs
    have h0 : w 0 = 0 := by
      have hd : K ∣ w 0 := ⟨-∑ j ∈ range n, K ^ j * w (j + 1), by linarith⟩
      have := hw 0 (by omega)
      obtain ⟨c, hc⟩ := hd
      rw [hc, abs_mul, abs_of_pos hK] at this
      have : |c| < 1 := by
        by_contra hc1; push Not at hc1; nlinarith
      have : c = 0 := by rw [abs_lt] at this; omega
      simp [hc, this]
    rw [h0, add_zero] at hs
    have hs' : ∑ j ∈ range n, K ^ j * w (j + 1) = 0 := by
      rcases mul_eq_zero.1 hs with h | h
      · omega
      · exact h
    have := ih (fun j => w (j + 1)) (fun j hj => hw (j + 1) (by omega)) hs'
    intro j hj
    rcases j with _ | j
    · exact h0
    · exact this j (by omega)

end JohnsonNearlySidonBlocks
