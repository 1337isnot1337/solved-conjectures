import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-!
# Fourier entropy–influence under gated phase extensions

The gated extension lemma of `results/fei-gated-phase-extensions/PROOF.md`, its closure under an
influence budget, and the resulting bound for sequences of monomials.
-/

namespace GatedEntropy

open Finset Real

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ## Walsh coefficients -/

/-- The mean over the uniform cube. -/
noncomputable def mean (F : (ι → Bool) → ℝ) : ℝ := (∑ x, F x) / Fintype.card (ι → Bool)

/-- The character of the frequency `S`. -/
def chi (S : Finset ι) (x : ι → Bool) : ℝ := ∏ i ∈ S, if x i then -1 else 1

/-- The Walsh coefficient. -/
noncomputable def coef (F : (ι → Bool) → ℝ) (S : Finset ι) : ℝ := mean fun x => F x * chi S x

/-- The Fourier entropy in bits. -/
noncomputable def entropy (F : (ι → Bool) → ℝ) : ℝ :=
  (∑ S, negMulLog (coef F S ^ 2)) / log 2

/-- The input with coordinate `i` flipped. -/
def flip (i : ι) (x : ι → Bool) : ι → Bool := Function.update x i (!x i)

/-- The probability that flipping coordinate `i` changes `F`. -/
noncomputable def infl (F : (ι → Bool) → ℝ) (i : ι) : ℝ :=
  mean fun x => if F (flip i x) = F x then 0 else 1

/-- The total influence. -/
noncomputable def influence (F : (ι → Bool) → ℝ) : ℝ := ∑ i, infl F i

lemma card_pos' : (0 : ℝ) < Fintype.card (ι → Bool) := by exact_mod_cast Fintype.card_pos

lemma mean_const (c : ℝ) : mean (fun _ : ι → Bool => c) = c := by
  have := card_pos' (ι := ι)
  simp only [mean, sum_const, card_univ, nsmul_eq_mul]
  field_simp

lemma mean_mono {F G : (ι → Bool) → ℝ} (h : ∀ x, F x ≤ G x) : mean F ≤ mean G :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) card_pos'.le

lemma mean_nonneg {F : (ι → Bool) → ℝ} (h : ∀ x, 0 ≤ F x) : 0 ≤ mean F :=
  div_nonneg (sum_nonneg fun x _ => h x) card_pos'.le

lemma mean_add (F G : (ι → Bool) → ℝ) : mean (fun x => F x + G x) = mean F + mean G := by
  simp only [mean, sum_add_distrib, add_div]

lemma mean_mul_left (c : ℝ) (F : (ι → Bool) → ℝ) : mean (fun x => c * F x) = c * mean F := by
  simp only [mean, ← mul_sum, mul_div_assoc]

lemma sum_chi_mul (x y : ι → Bool) :
    ∑ S : Finset ι, chi S x * chi S y = if x = y then (Fintype.card (ι → Bool) : ℝ) else 0 := by
  have e : ∑ S : Finset ι, chi S x * chi S y =
      ∏ i, (1 + (if x i then (-1 : ℝ) else 1) * if y i then -1 else 1) := by
    rw [prod_one_add, powerset_univ]
    exact sum_congr rfl fun S _ => (prod_mul_distrib).symm
  rw [e]
  split_ifs with h
  · subst h
    have : ∀ i, (1 + (if x i then (-1 : ℝ) else 1) * if x i then -1 else 1) = 2 := by
      intro i
      split_ifs <;> norm_num
    rw [prod_congr rfl fun i _ => this i]
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine prod_eq_zero (mem_univ i) ?_
    cases hx : x i <;> cases hy : y i <;> simp_all

/-- **Parseval.** -/
theorem parseval (F : (ι → Bool) → ℝ) : ∑ S, coef F S ^ 2 = mean fun x => F x ^ 2 := by
  have N := card_pos' (ι := ι)
  set n : ℝ := (Fintype.card (ι → Bool) : ℝ) with hn
  have e : ∀ S : Finset ι, coef F S ^ 2 = (∑ x, ∑ y, F x * F y * (chi S x * chi S y)) / n ^ 2 := by
    intro S
    unfold coef mean
    rw [div_pow, sq (∑ x, _), sum_mul_sum, ← hn]
    exact congrArg (· / n ^ 2) (sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring)
  rw [sum_congr rfl fun S _ => e S, ← sum_div, sum_comm]
  have : ∀ x, ∑ S : Finset ι, ∑ y, F x * F y * (chi S x * chi S y) = n * F x ^ 2 := by
    intro x
    rw [sum_comm]
    simp_rw [← mul_sum, sum_chi_mul, mul_ite, mul_zero]
    rw [sum_ite_eq univ x, ite_eq_left (mem_univ x), ← hn]
    ring
  rw [sum_congr rfl fun x _ => this x, ← mul_sum]
  unfold mean
  rw [← hn]
  field_simp

lemma sum_sq_of_sign {F : (ι → Bool) → ℝ} (h : ∀ x, F x ^ 2 = 1) : ∑ S, coef F S ^ 2 = 1 := by
  rw [parseval]
  simp only [h, mean_const]

/-! ## Two blocks of variables -/

/-- The input with old part `y` and private part `x`. -/
abbrev join (y : ι → Bool) (x : κ → Bool) : ι ⊕ κ → Bool := Sum.elim y x

lemma sum_join {M : Type*} [AddCommMonoid M] (F : (ι ⊕ κ → Bool) → M) :
    ∑ z, F z = ∑ y : ι → Bool, ∑ x : κ → Bool, F (join y x) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι κ Bool).symm _ _ fun p => rfl).symm

lemma mean_join (F : (ι ⊕ κ → Bool) → ℝ) :
    mean F = mean fun y : ι → Bool => mean fun x : κ → Bool => F (join y x) := by
  unfold mean
  rw [sum_join, ← sum_div, div_div]
  congr 1
  have : Fintype.card (ι ⊕ κ → Bool) = Fintype.card (κ → Bool) * Fintype.card (ι → Bool) := by
    rw [Fintype.card_congr (Equiv.sumArrowEquivProdArrow ι κ Bool), Fintype.card_prod, mul_comm]
  exact_mod_cast this

lemma mean_comm (F : (ι → Bool) → (κ → Bool) → ℝ) :
    (mean fun y => mean fun x => F y x) = mean fun x => mean fun y => F y x := by
  unfold mean
  rw [← sum_div, ← sum_div, sum_comm, div_div, div_div, mul_comm]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma chi_join (S : Finset ι) (T : Finset κ) (y : ι → Bool) (x : κ → Bool) :
    chi (S.disjSum T) (join y x) = chi S y * chi T x := by
  unfold chi
  rw [prod_disjSum]
  rfl

lemma coef_join_left (F : (ι ⊕ κ → Bool) → ℝ) (S : Finset ι) (T : Finset κ) :
    coef F (S.disjSum T) = coef (fun x => coef (fun y => F (join y x)) S) T := by
  unfold coef
  rw [mean_join, mean_comm]
  congr 1
  funext x
  rw [mul_comm, ← mean_mul_left]
  congr 1
  funext y
  rw [chi_join]
  ring

lemma coef_join_right (F : (ι ⊕ κ → Bool) → ℝ) (S : Finset ι) (T : Finset κ) :
    coef F (S.disjSum T) = coef (fun y => coef (fun x => F (join y x)) T) S := by
  unfold coef
  rw [mean_join]
  congr 1
  funext y
  rw [mul_comm, ← mean_mul_left]
  congr 1
  funext x
  rw [chi_join]
  ring

lemma sum_mean {α : Type*} (s : Finset α) (F : α → (ι → Bool) → ℝ) :
    ∑ a ∈ s, mean (F a) = mean fun x => ∑ a ∈ s, F a x := by
  unfold mean
  rw [← sum_div, sum_comm]

/-- The law of the old part of the frequency. -/
lemma marginal_left (F : (ι ⊕ κ → Bool) → ℝ) (S : Finset ι) :
    ∑ T : Finset κ, coef F (S.disjSum T) ^ 2
      = mean fun x => coef (fun y => F (join y x)) S ^ 2 := by
  simp_rw [coef_join_left]
  exact parseval _

/-- The law of the private part of the frequency. -/
lemma marginal_right (F : (ι ⊕ κ → Bool) → ℝ) (T : Finset κ) :
    ∑ S : Finset ι, coef F (S.disjSum T) ^ 2
      = mean fun y => coef (fun x => F (join y x)) T ^ 2 := by
  simp_rw [coef_join_right]
  exact parseval _

omit [DecidableEq ι] [DecidableEq κ] in
lemma sum_frequencies (f : Finset (ι ⊕ κ) → ℝ) :
    ∑ U, f U = ∑ S : Finset ι, ∑ T : Finset κ, f (S.disjSum T) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Finset.sumEquiv (α := ι) (β := κ)).toEquiv.symm _ _ fun p => rfl).symm

/-! ## Entropy inequalities -/

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Entropy is subadditive. -/
lemma sum_negMulLog_le_marginals (p : α → β → ℝ) (p0 : ∀ a b, 0 ≤ p a b)
    (one : ∑ a, ∑ b, p a b = 1) :
    ∑ a, ∑ b, negMulLog (p a b) ≤
      ∑ a, negMulLog (∑ b, p a b) + ∑ b, negMulLog (∑ a, p a b) := by
  set P := fun a => ∑ b, p a b with hP
  set Q := fun b => ∑ a, p a b with hQ
  have P0 : ∀ a, 0 ≤ P a := fun a => sum_nonneg fun b _ => p0 a b
  have Q0 : ∀ b, 0 ≤ Q b := fun b => sum_nonneg fun a _ => p0 a b
  have key : ∀ a b, negMulLog (p a b) ≤
      -(p a b * log (P a)) - p a b * log (Q b) + (P a * Q b - p a b) := by
    intro a b
    rcases eq_or_lt_of_le (p0 a b) with h | h
    · rw [← h]
      simp only [negMulLog_zero, zero_mul, neg_zero, sub_zero, zero_add]
      exact mul_nonneg (P0 a) (Q0 b)
    have Pp : 0 < P a := h.trans_le (single_le_sum (fun b _ => p0 a b) (mem_univ b))
    have Qp : 0 < Q b := h.trans_le (single_le_sum (fun a _ => p0 a b) (mem_univ a))
    have := log_le_sub_one_of_pos (div_pos (mul_pos Pp Qp) h)
    rw [log_div (mul_pos Pp Qp).ne' h.ne', log_mul Pp.ne' Qp.ne'] at this
    have := mul_le_mul_of_nonneg_left this h.le
    have e : p a b * (P a * Q b / p a b - 1) = P a * Q b - p a b := by field_simp
    rw [e] at this
    unfold negMulLog
    linarith
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => key a b).trans_eq ?_
  have t1 : ∑ a, ∑ b, p a b * log (P a) = -∑ a, negMulLog (P a) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_mul]
    simp only [negMulLog, hP]
    ring
  have t2 : ∑ a, ∑ b, p a b * log (Q b) = -∑ b, negMulLog (Q b) := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_mul]
    simp only [negMulLog, hQ]
    ring
  have t3 : ∑ a, ∑ b, P a * Q b = 1 := by
    rw [← sum_mul_sum]
    have h1 : ∑ a, P a = 1 := one
    have h2 : ∑ b, Q b = 1 := by
      rw [← one, sum_comm]
    rw [h1, h2, one_mul]
  simp only [sum_add_distrib, sum_sub_distrib, sum_neg_distrib, t1, t2, t3]
  rw [one]
  ring

lemma negMulLog_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negMulLog (a + b) ≤ negMulLog a + negMulLog b := by
  have part : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d → -(c * log (c + d)) ≤ negMulLog c := by
    intro c d hc hd
    rcases eq_or_lt_of_le hc with h | h
    · simp [← h]
    unfold negMulLog
    have := mul_le_mul_of_nonneg_left (log_le_log h (le_add_of_nonneg_right hd)) hc
    linarith
  have h1 := part a b ha hb
  have h2 := part b a hb ha
  rw [add_comm b a] at h2
  have : negMulLog (a + b) = -(a * log (a + b)) + -(b * log (a + b)) := by
    unfold negMulLog
    ring
  linarith

/-- The entropy of a mixture of two laws. -/
lemma sum_negMulLog_mix (t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) (p q : α → ℝ) (p0 : ∀ a, 0 ≤ p a)
    (q0 : ∀ a, 0 ≤ q a) (ps : ∑ a, p a = 1) (qs : ∑ a, q a = 1) :
    ∑ a, negMulLog ((1 - t) * p a + t * q a) ≤
      binEntropy t + (1 - t) * ∑ a, negMulLog (p a) + t * ∑ a, negMulLog (q a) := by
  have s : 0 ≤ 1 - t := by linarith
  refine (sum_le_sum fun a _ => negMulLog_add_le (mul_nonneg s (p0 a))
    (mul_nonneg t0 (q0 a))).trans_eq ?_
  simp only [negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum, ps, qs]
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

/-- Entropy grows by at most the logarithm of the size of the forgotten coordinate. -/
lemma sum_negMulLog_le_card (p : α → β → ℝ) (p0 : ∀ a b, 0 ≤ p a b) (one : ∑ a, ∑ b, p a b = 1)
    [Nonempty β] : ∑ a, ∑ b, negMulLog (p a b) ≤
      ∑ a, negMulLog (∑ b, p a b) + log (Fintype.card β) := by
  refine (sum_negMulLog_le_marginals p p0 one).trans (add_le_add le_rfl ?_)
  set Q := fun b => ∑ a, p a b with hQ
  have Q0 : ∀ b, 0 ≤ Q b := fun b => sum_nonneg fun a _ => p0 a b
  have Qs : ∑ b, Q b = 1 := by rw [← one, sum_comm]
  have n : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have key : ∀ b, negMulLog (Q b) ≤ Q b * log (Fintype.card β) +
      ((Fintype.card β : ℝ)⁻¹ - Q b) := by
    intro b
    rcases eq_or_lt_of_le (Q0 b) with h | h
    · rw [← h]
      simp
    have := log_le_sub_one_of_pos (inv_pos.mpr (mul_pos h n))
    rw [log_inv, log_mul h.ne' n.ne'] at this
    have := mul_le_mul_of_nonneg_left this h.le
    have e : Q b * ((Q b * Fintype.card β)⁻¹ - 1) = (Fintype.card β : ℝ)⁻¹ - Q b := by
      field_simp
    rw [e] at this
    unfold negMulLog
    linarith
  refine (sum_le_sum fun b _ => key b).trans_eq ?_
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, Qs, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- The entropy of a marginal is at most the entropy of the joint law. -/
lemma sum_negMulLog_marginal_le (p : α → β → ℝ) (p0 : ∀ a b, 0 ≤ p a b) :
    ∑ a, negMulLog (∑ b, p a b) ≤ ∑ a, ∑ b, negMulLog (p a b) :=
  sum_le_sum fun a _ => le_sum_of_subadditive_on_pred negMulLog (fun x => 0 ≤ x) negMulLog_zero.le
    (fun _ _ hx hy => negMulLog_add_le hx hy) (fun _ _ => add_nonneg)
    (fun b => p a b) fun b _ => p0 a b

/-! ## Translations and multiplication by an old sign -/

/-- Coordinatewise addition modulo two. -/
def shift (x h : ι → Bool) : ι → Bool := fun i => xor (x i) (h i)

/-- A set of translations which is closed under addition and contains zero. -/
structure Translations (H : Finset (ι → Bool)) : Prop where
  zero : (fun _ => false) ∈ H
  add : ∀ a ∈ H, ∀ b ∈ H, shift a b ∈ H

omit [Fintype ι] [DecidableEq ι] in
lemma shift_shift (x h : ι → Bool) : shift (shift x h) h = x := by
  funext i
  simp [shift]

/-- Translation as a permutation of the cube. -/
def shiftEquiv (h : ι → Bool) : (ι → Bool) ≃ (ι → Bool) :=
  ⟨(shift · h), (shift · h), fun x => shift_shift x h, fun x => shift_shift x h⟩

omit [Fintype ι] [DecidableEq ι] in
lemma chi_shift (S : Finset ι) (x h : ι → Bool) : chi S (shift x h) = chi S x * chi S h := by
  unfold chi
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases hx : x i <;> cases hh : h i <;> simp [shift, hx, hh]

omit [Fintype ι] [DecidableEq ι] in
lemma chi_sq (S : Finset ι) (x : ι → Bool) : chi S x * chi S x = 1 := by
  unfold chi
  rw [← prod_mul_distrib]
  refine prod_eq_one fun i _ => ?_
  split_ifs <;> norm_num

omit [Fintype ι] [DecidableEq ι] in
lemma chi_zero (S : Finset ι) : chi S (fun _ => false) = 1 := by
  simp [chi]

lemma mean_shift (F : (ι → Bool) → ℝ) (h : ι → Bool) : (mean fun x => F (shift x h)) = mean F := by
  unfold mean
  exact congrArg (· / _) (Equiv.sum_comp (shiftEquiv h) F)

lemma coef_shift (F : (ι → Bool) → ℝ) (h : ι → Bool) (S : Finset ι) :
    coef (fun x => F (shift x h)) S = chi S h * coef F S := by
  unfold coef
  rw [← mean_mul_left, ← mean_shift (fun x => chi S h * (F x * chi S x)) h]
  congr 1
  funext x
  rw [chi_shift]
  linear_combination (-(F (shift x h) * chi S x)) * chi_sq S h

lemma plancherel (F G : (ι → Bool) → ℝ) :
    ∑ S, coef F S * coef G S = mean fun x => F x * G x := by
  have add : ∀ (a b : (ι → Bool) → ℝ) (S), coef (fun x => a x + b x) S = coef a S + coef b S := by
    intro a b S
    unfold coef
    rw [← mean_add]
    congr 1
    funext x
    ring
  have h := parseval fun x => F x + G x
  have e : (fun x => (F x + G x) ^ 2) = fun x => F x ^ 2 + 2 * (F x * G x) + G x ^ 2 := by
    funext x
    ring
  rw [e, mean_add, mean_add, mean_mul_left, ← parseval F, ← parseval G] at h
  simp only [add, add_sq, sum_add_distrib, mul_assoc, ← mul_sum] at h
  linarith

lemma autocorrelation (F : (ι → Bool) → ℝ) (h : ι → Bool) :
    (mean fun x => F x * F (shift x h)) = ∑ S, chi S h * coef F S ^ 2 := by
  rw [← plancherel]
  refine sum_congr rfl fun S _ => ?_
  rw [coef_shift]
  ring

/-- The frequencies whose characters agree with that of `S` on `H`. -/
noncomputable def freqClass (H : Finset (ι → Bool)) (S : Finset ι) : Finset (Finset ι) :=
  open Classical in univ.filter fun T => ∀ h ∈ H, chi T h = chi S h

lemma sum_chi_chi {H : Finset (ι → Bool)} (hH : Translations H) (S T : Finset ι) :
    open Classical in
    ∑ h ∈ H, chi S h * chi T h = if ∀ h ∈ H, chi T h = chi S h then (H.card : ℝ) else 0 := by
  split_ifs with e
  · rw [sum_congr rfl fun h hh => by rw [e h hh, chi_sq], sum_const, nsmul_eq_mul, mul_one]
  push Not at e
  obtain ⟨h0, h0H, ne⟩ := e
  have inv : ∑ h ∈ H, chi S h * chi T h = ∑ h ∈ H, chi S (shift h h0) * chi T (shift h h0) := by
    refine sum_bij' (fun h _ => shift h h0) (fun h _ => shift h h0) (fun h hh => hH.add _ hh _ h0H)
      (fun h hh => hH.add _ hh _ h0H) (fun h _ => shift_shift h h0) (fun h _ => shift_shift h h0)
      fun h _ => ?_
    simp only [shift_shift]
  have pm : ∀ U : Finset ι, chi U h0 = 1 ∨ chi U h0 = -1 :=
    fun U => mul_self_eq_one_iff.mp (chi_sq U h0)
  have neg : chi S h0 * chi T h0 = -1 := by
    rcases pm S with a | a <;> rcases pm T with b | b <;> rw [a, b] at ne ⊢ <;>
      simp_all
  have : ∑ h ∈ H, chi S (shift h h0) * chi T (shift h h0) = -∑ h ∈ H, chi S h * chi T h := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun h _ => ?_
    rw [chi_shift, chi_shift]
    linear_combination (chi S h * chi T h) * neg
  linarith

/-- The spectral mass of a class is determined by the autocorrelations along `H`. -/
lemma sum_freqClass {H : Finset (ι → Bool)} (hH : Translations H) (F : (ι → Bool) → ℝ)
    (S : Finset ι) : ∑ T ∈ freqClass H S, coef F T ^ 2 =
      (∑ h ∈ H, chi S h * mean fun x => F x * F (shift x h)) / H.card := by
  classical
  have n : (H.card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr ⟨_, hH.zero⟩).ne'
  rw [eq_div_iff n]
  simp_rw [autocorrelation, mul_sum]
  rw [sum_comm, freqClass, sum_filter, sum_mul]
  refine sum_congr rfl fun T _ => ?_
  have : ∑ h ∈ H, chi S h * (chi T h * coef F T ^ 2) =
      (∑ h ∈ H, chi S h * chi T h) * coef F T ^ 2 := by
    rw [sum_mul]
    exact sum_congr rfl fun h _ => by ring
  rw [this, sum_chi_chi hH]
  split_ifs <;> ring

lemma card_freqClass {H : Finset (ι → Bool)} (hH : Translations H) (S : Finset ι) :
    ((freqClass H S).card : ℝ) = Fintype.card (ι → Bool) / H.card := by
  classical
  have N := card_pos' (ι := ι)
  set δ : (ι → Bool) → ℝ := fun x => if x = fun _ => false then 1 else 0 with hδ
  set n : ℝ := (Fintype.card (ι → Bool) : ℝ) with hn
  have point : ∀ G : (ι → Bool) → ℝ, (mean fun x => δ x * G x) = G (fun _ => false) / n := by
    intro G
    unfold mean
    rw [← hn]
    simp [hδ]
  have c : ∀ T, coef δ T = 1 / n := by
    intro T
    unfold coef
    rw [point, chi_zero]
  have zero : ∀ h : ι → Bool, shift (fun _ => false) h = h := by
    intro h
    funext i
    simp [shift]
  have h := sum_freqClass hH δ S
  have e : ∑ h ∈ H, chi S h * (mean fun x => δ x * δ (shift x h)) = 1 / n := by
    rw [sum_eq_single_of_mem _ hH.zero]
    · rw [chi_zero, point, zero, hδ]
      simp
    · intro b _ nb
      rw [point, zero, hδ]
      simp [nb]
  rw [e, sum_congr rfl fun T _ => by rw [c T], sum_const, nsmul_eq_mul] at h
  have : (H.card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr ⟨_, hH.zero⟩).ne'
  field_simp at h ⊢
  linear_combination h

/-- Entropy inside one block exceeds that of its total mass by at most the log of its size. -/
lemma sum_negMulLog_le_block {α : Type*} (s : Finset α) (p : α → ℝ) (p0 : ∀ a ∈ s, 0 ≤ p a) :
    ∑ a ∈ s, negMulLog (p a) ≤ negMulLog (∑ a ∈ s, p a) + (∑ a ∈ s, p a) * log s.card := by
  rcases s.eq_empty_or_nonempty with rfl | ne
  · simp
  have n : (0 : ℝ) < s.card := by exact_mod_cast ne.card_pos
  set m := ∑ a ∈ s, p a with hm
  rcases eq_or_lt_of_le (sum_nonneg p0) with h | h
  · have z := (sum_eq_zero_iff_of_nonneg p0).mp h.symm
    rw [sum_eq_zero fun a ha => by rw [z a ha, negMulLog_zero], hm, ← h]
    simp
  have key : ∀ a ∈ s, negMulLog (p a) ≤ -(p a * log m) + p a * log s.card +
      (m / s.card - p a) := by
    intro a ha
    rcases eq_or_lt_of_le (p0 a ha) with e | e
    · rw [← e]
      simp only [negMulLog_zero, zero_mul, neg_zero, zero_add, sub_zero]
      exact (div_pos h n).le
    have := log_le_sub_one_of_pos (div_pos (div_pos h n) e)
    rw [log_div (div_pos h n).ne' e.ne', log_div h.ne' n.ne'] at this
    have := mul_le_mul_of_nonneg_left this e.le
    have x : p a * (m / s.card / p a - 1) = m / s.card - p a := by field_simp
    rw [x] at this
    unfold negMulLog
    linarith
  refine (sum_le_sum key).trans_eq ?_
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_neg_distrib, ← sum_mul, ← sum_mul,
    sum_const, nsmul_eq_mul, ← hm]
  unfold negMulLog
  field_simp
  ring

/-- The entropy in natural units. -/
noncomputable def natEntropy (F : (ι → Bool) → ℝ) : ℝ := ∑ S, negMulLog (coef F S ^ 2)

/-- Multiplying by a sign which is invariant under `H` adds at most `log (2 ^ n / #H)`. -/
lemma natEntropy_mul_le {H : Finset (ι → Bool)} (hH : Translations H) {g v : (ι → Bool) → ℝ}
    (hv : ∀ x, v x ^ 2 = 1) (inv : ∀ h ∈ H, ∀ x, v (shift x h) = v x) :
    natEntropy (fun x => g x * v x) ≤ natEntropy g
      + (mean fun x => g x ^ 2) * log (Fintype.card (ι → Bool) / H.card) := by
  classical
  set key : Finset ι → (H → ℝ) := fun S h => chi S h.1 with hkey
  have fib : ∀ S, univ.filter (fun T => key T = key S) = freqClass H S := by
    intro S
    ext T
    simp [freqClass, hkey, funext_iff]
  have split : ∀ f : Finset ι → ℝ,
      ∑ S, f S = ∑ k ∈ univ.image key, ∑ S ∈ univ.filter (fun T => key T = k), f S :=
    fun f => (sum_fiberwise_of_maps_to (fun S _ => mem_image_of_mem _ (mem_univ S)) f).symm
  have mass : ∀ S, ∑ T ∈ freqClass H S, coef (fun x => g x * v x) T ^ 2 =
      ∑ T ∈ freqClass H S, coef g T ^ 2 := by
    intro S
    rw [sum_freqClass hH, sum_freqClass hH]
    refine congrArg (· / _) (sum_congr rfl fun h hh => ?_)
    congr 2
    funext x
    rw [inv h hh]
    linear_combination (g x * g (shift x h)) * hv x
  have total : (mean fun x => g x ^ 2) = ∑ k ∈ univ.image key,
      ∑ S ∈ univ.filter (fun T => key T = k), coef g S ^ 2 := by
    rw [← parseval, split]
  rw [total, sum_mul]
  unfold natEntropy
  rw [split fun S => negMulLog (coef (fun x => g x * v x) S ^ 2),
    split fun S => negMulLog (coef g S ^ 2), ← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨S, -, rfl⟩ := mem_image.mp hk
  rw [fib]
  refine (sum_negMulLog_le_block _ _ fun T _ => sq_nonneg _).trans ?_
  rw [mass, card_freqClass hH]
  refine add_le_add ?_ le_rfl
  exact le_sum_of_subadditive_on_pred negMulLog (fun x => 0 ≤ x) negMulLog_zero.le
    (fun _ _ hx hy => negMulLog_add_le hx hy) (fun _ _ => add_nonneg) (fun T => coef g T ^ 2)
    fun _ _ => sq_nonneg _

/-! ## The gated extension lemma -/

/-- The probability that the sign `u` equals `-1`. -/
noncomputable def prob (u : (ι → Bool) → ℝ) : ℝ := mean fun x => if u x = 1 then 0 else 1

/-- The old phase `g`, multiplied by the old sign `v` on the private event `u ≠ 1`. In the
notation of the proof this is `g (1 - 2 A B)` with `A = {u = -1}` and `B = {v = -1}`. -/
noncomputable def gate (g v : (ι → Bool) → ℝ) (u : (κ → Bool) → ℝ) : (ι ⊕ κ → Bool) → ℝ :=
  fun z => if u (fun j => z (.inr j)) = 1 then g (fun i => z (.inl i))
    else g (fun i => z (.inl i)) * v (fun i => z (.inl i))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma gate_join (g v : (ι → Bool) → ℝ) (u : (κ → Bool) → ℝ) (y : ι → Bool) (x : κ → Bool) :
    gate g v u (join y x) = if u x = 1 then g y else g y * v y := rfl

lemma sign_cases {a : ℝ} (h : a ^ 2 = 1) : a = 1 ∨ a = -1 := sq_eq_one_iff.mp h

lemma prob_nonneg (u : (ι → Bool) → ℝ) : 0 ≤ prob u :=
  mean_nonneg fun x => by split_ifs <;> norm_num

lemma prob_le_one (u : (ι → Bool) → ℝ) : prob u ≤ 1 := by
  refine (mean_mono fun x => ?_).trans_eq (mean_const 1)
  split_ifs <;> norm_num

lemma mean_ite (u : (ι → Bool) → ℝ) (a b : ℝ) :
    (mean fun x => if u x = 1 then a else b) = (1 - prob u) * a + prob u * b := by
  have e : (fun x => if u x = 1 then a else b) =
      fun x => a + (b - a) * (if u x = 1 then (0 : ℝ) else 1) := by
    funext x
    split_ifs <;> ring
  rw [e, mean_add, mean_mul_left, mean_const]
  unfold prob
  ring

lemma coef_empty (F : (ι → Bool) → ℝ) : coef F ∅ = mean F := by
  simp [coef, chi]

lemma coef_const (c : ℝ) (S : Finset ι) :
    coef (fun _ : ι → Bool => c) S = if S = ∅ then c else 0 := by
  have z : ∀ T : Finset ι, T ≠ ∅ → coef (fun _ : ι → Bool => (1 : ℝ)) T = 0 := by
    intro T hT
    have h := sum_sq_of_sign (F := fun _ : ι → Bool => (1 : ℝ)) fun _ => one_pow 2
    rw [← sum_erase_add _ _ (mem_univ ∅), coef_empty, mean_const, one_pow] at h
    have z := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp (add_eq_right.mp h) T
      (mem_erase.mpr ⟨hT, mem_univ T⟩)
    exact pow_eq_zero_iff two_ne_zero |>.mp z
  have e : coef (fun _ : ι → Bool => c) S = c * coef (fun _ : ι → Bool => (1 : ℝ)) S := by
    unfold coef
    rw [← mean_mul_left]
    simp
  rw [e]
  split_ifs with h
  · rw [h, coef_empty, mean_const, mul_one]
  · rw [z S h, mul_zero]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma gate_sq {g v : (ι → Bool) → ℝ} {u : (κ → Bool) → ℝ} (hg : ∀ y, g y ^ 2 = 1)
    (hv : ∀ y, v y ^ 2 = 1) (z : ι ⊕ κ → Bool) : gate g v u z ^ 2 = 1 := by
  unfold gate
  split_ifs
  · exact hg _
  · rw [mul_pow, hg, hv, one_mul]

/-- The Walsh weight of a nonempty old event is at least the density of its stabiliser. -/
lemma le_prob {H : Finset (ι → Bool)} {v : (ι → Bool) → ℝ} (inv : ∀ h ∈ H, ∀ x, v (shift x h) = v x)
    (active : ∃ y, v y ≠ 1) : (H.card : ℝ) / Fintype.card (ι → Bool) ≤ prob v := by
  classical
  obtain ⟨y, hy⟩ := active
  unfold prob mean
  refine div_le_div_of_nonneg_right ?_ card_pos'.le
  have e : ∑ x, (if v x = 1 then (0 : ℝ) else 1) = (univ.filter fun x => ¬v x = 1).card := by
    rw [card_filter]
    push_cast
    exact sum_congr rfl fun x _ => by split_ifs <;> rfl
  rw [e]
  exact_mod_cast card_le_card_of_injOn (shift y) (fun h hh => by
    simpa [inv h hh] using hy) (fun a _ b _ ab => by
    funext i
    have := congrFun ab i
    revert this
    cases hy : y i <;> cases ha : a i <;> cases hb : b i <;> simp [shift, hy, ha, hb])

/-- **Gated extension, entropy.** In natural units, with `D = log (2 ^ n / #H)`. -/
theorem natEntropy_gate_le {H : Finset (ι → Bool)} (hH : Translations H) {g v : (ι → Bool) → ℝ}
    {u : (κ → Bool) → ℝ} (hg : ∀ y, g y ^ 2 = 1) (hv : ∀ y, v y ^ 2 = 1)
    (hu : ∀ x, u x ^ 2 = 1) (inv : ∀ h ∈ H, ∀ x, v (shift x h) = v x)
    (active : ∃ y, v y ≠ 1) :
    natEntropy (gate g v u) ≤ natEntropy g + binEntropy (prob u)
      + prob u * log (Fintype.card (ι → Bool) / H.card) + prob v * natEntropy u
      + 4 * prob v * prob u * (log (Fintype.card (ι → Bool) / H.card) + 1) := by
  classical
  set D := log (Fintype.card (ι → Bool) / H.card) with hD
  set α := prob u with hα
  set β := prob v with hβ
  set f := gate g v u with hf
  have α0 : 0 ≤ α := prob_nonneg u
  have α1 : α ≤ 1 := prob_le_one u
  have β0 : 0 ≤ β := prob_nonneg v
  have β1 : β ≤ 1 := prob_le_one v
  have total : ∑ S : Finset ι, ∑ T : Finset κ, coef f (S.disjSum T) ^ 2 = 1 := by
    rw [← sum_frequencies fun U => coef f U ^ 2]
    exact sum_sq_of_sign (gate_sq hg hv)
  have split : natEntropy f ≤ ∑ S : Finset ι, negMulLog (∑ T : Finset κ, coef f (S.disjSum T) ^ 2)
      + ∑ T : Finset κ, negMulLog (∑ S : Finset ι, coef f (S.disjSum T) ^ 2) := by
    unfold natEntropy
    rw [sum_frequencies fun U => negMulLog (coef f U ^ 2)]
    exact sum_negMulLog_le_marginals _ (fun _ _ => sq_nonneg _) total
  have gv : ∀ x, (g x * v x) ^ 2 = 1 := fun x => by rw [mul_pow, hg, hv, one_mul]
  have old : ∀ S, ∑ T : Finset κ, coef f (S.disjSum T) ^ 2 =
      (1 - α) * coef g S ^ 2 + α * coef (fun y => g y * v y) S ^ 2 := by
    intro S
    rw [marginal_left, hα, ← mean_ite]
    congr 1
    funext x
    by_cases h : u x = 1 <;> simp [hf, gate_join, h]
  have new : ∀ T, ∑ S : Finset ι, coef f (S.disjSum T) ^ 2 =
      (1 - β) * (if T = ∅ then 1 else 0) + β * coef u T ^ 2 := by
    intro T
    rw [marginal_right, hβ, ← mean_ite]
    congr 1
    funext y
    by_cases h : v y = 1
    · have : (fun x => f (join y x)) = fun _ => g y := by
        funext x
        simp [hf, gate_join, h]
      rw [this, coef_const, ite_eq_left h]
      split_ifs
      · exact hg y
      · ring
    · have m : v y = -1 := (sign_cases (hv y)).resolve_left h
      have : (fun x => f (join y x)) = fun x => g y * u x := by
        funext x
        rcases sign_cases (hu x) with a | a <;> simp [hf, gate_join, a, m]; norm_num
      have c : coef (fun x => g y * u x) T = g y * coef u T := by
        unfold coef
        rw [← mean_mul_left]
        simp only [mul_assoc]
      rw [this, c, ite_eq_right h, mul_pow, hg, one_mul]
  have oldb : ∑ S : Finset ι, negMulLog (∑ T : Finset κ, coef f (S.disjSum T) ^ 2) ≤
      natEntropy g + binEntropy α + α * D := by
    simp only [old]
    refine (sum_negMulLog_mix α α0 α1 _ _ (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
      (sum_sq_of_sign hg) (sum_sq_of_sign gv)).trans ?_
    have h := natEntropy_mul_le hH (g := g) hv inv
    have m : (mean fun x => g x ^ 2) = 1 := by
      simp only [hg, mean_const]
    rw [m, one_mul, ← hD] at h
    have := mul_le_mul_of_nonneg_left h α0
    change binEntropy α + (1 - α) * natEntropy g + α * natEntropy (fun y => g y * v y) ≤ _
    linarith
  set w := 4 * α * (1 - α) with hw
  have w0 : 0 ≤ w := mul_nonneg (by linarith) (by linarith)
  have w4 : w ≤ 4 * α := by nlinarith
  have um : coef u ∅ ^ 2 = 1 - w := by
    have e : u = fun x => if u x = 1 then 1 else -1 := by
      funext x
      rcases sign_cases (hu x) with a | a <;> simp [a]
    have : coef u ∅ = (1 - α) * 1 + α * (-1) := by
      rw [coef_empty, hα, ← mean_ite]
      exact congrArg mean e
    rw [this, hw]
    ring
  have rest : ∑ T ∈ univ.erase ∅, coef u T ^ 2 = w := by
    have h := sum_sq_of_sign hu
    rw [← sum_erase_add _ _ (mem_univ ∅), um] at h
    linarith
  have ue : natEntropy u = ∑ T ∈ univ.erase ∅, negMulLog (coef u T ^ 2) + negMulLog (1 - w) := by
    rw [natEntropy, ← sum_erase_add _ _ (mem_univ ∅), um]
  have newb : ∑ T : Finset κ, negMulLog (∑ S : Finset ι, coef f (S.disjSum T) ^ 2) ≤
      β * natEntropy u + β * w * (1 - log β) := by
    simp only [new]
    rw [← sum_erase_add _ _ (mem_univ ∅), ite_eq_left rfl, um, mul_one]
    have e : ∀ T ∈ univ.erase (∅ : Finset κ),
        negMulLog ((1 - β) * (if T = ∅ then 1 else 0) + β * coef u T ^ 2) =
        coef u T ^ 2 * negMulLog β + β * negMulLog (coef u T ^ 2) := by
      intro T hT
      rw [ite_eq_right (mem_erase.mp hT).1, mul_zero, zero_add, negMulLog_mul]
    rw [sum_congr rfl e, sum_add_distrib, ← sum_mul, ← mul_sum, rest]
    have a : (1 - β) + β * (1 - w) = 1 - β * w := by ring
    have bw : β * w ≤ 1 := by
      have : w ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * α)]
      calc β * w ≤ 1 * 1 := mul_le_mul β1 this w0 zero_le_one
        _ = 1 := one_mul 1
    have b := negMulLog_le_one_sub_self (x := 1 - β * w) (by linarith)
    have c : 0 ≤ negMulLog (1 - w) :=
      negMulLog_nonneg (by rw [← um]; positivity) (by linarith)
    have d : w * negMulLog β = -(β * w * log β) := by
      unfold negMulLog
      ring
    rw [a, ue, d]
    nlinarith [mul_nonneg β0 c]
  have lb : -log β ≤ D := by
    have Hp : (0 : ℝ) < H.card := by exact_mod_cast card_pos.mpr ⟨_, hH.zero⟩
    have := log_le_log (div_pos Hp card_pos') (le_prob inv active)
    rw [log_div Hp.ne' card_pos'.ne', ← hβ] at this
    rw [hD, log_div card_pos'.ne' Hp.ne']
    linarith
  have D0 : 0 ≤ D := le_trans (by linarith [log_nonpos β0 β1]) lb
  have fin : β * w * (1 - log β) ≤ 4 * β * α * (D + 1) := by
    refine mul_le_mul (by nlinarith) (by linarith) (by linarith [log_nonpos β0 β1]) ?_
    positivity
  linarith

/-- **Gated extension, influence.** -/
theorem influence_gate_ge {g v : (ι → Bool) → ℝ} {u : (κ → Bool) → ℝ} (hg : ∀ y, g y ^ 2 = 1)
    (hv : ∀ y, v y ^ 2 = 1) (hu : ∀ x, u x ^ 2 = 1) :
    influence g - prob u * influence v + prob v * influence u ≤ influence (gate g v u) := by
  have ne : ∀ {a : ℝ}, a ^ 2 = 1 → a ≠ 0 := fun h z => by simp [z] at h
  have fl : ∀ (i : ι) (y : ι → Bool) (x : κ → Bool),
      flip (.inl i) (join y x) = join (flip i y) x := by
    intro i y x
    unfold flip join
    rw [Sum.update_elim_inl]
    rfl
  have fr : ∀ (j : κ) (y : ι → Bool) (x : κ → Bool),
      flip (.inr j) (join y x) = join y (flip j x) := by
    intro j y x
    unfold flip join
    rw [Sum.update_elim_inr]
    rfl
  have newc : ∀ j, infl (gate g v u) (.inr j) = prob v * infl u j := by
    intro j
    unfold infl
    rw [mean_join]
    have e : ∀ y : ι → Bool, (mean fun x : κ → Bool =>
        if gate g v u (flip (.inr j) (join y x)) = gate g v u (join y x) then (0 : ℝ) else 1) =
        (mean fun x => if u (flip j x) = u x then (0 : ℝ) else 1) *
          (if v y = 1 then 0 else 1) := by
      intro y
      rw [mul_comm, ← mean_mul_left]
      congr 1
      funext x
      rw [fr, gate_join, gate_join]
      rcases sign_cases (hv y) with b | b
      · simp [b]
      have gy := ne (hg y)
      have gm : g y ≠ -g y := fun h => gy (by linarith)
      rcases sign_cases (hu x) with a | a <;> rcases sign_cases (hu (flip j x)) with c | c <;>
        norm_num [a, b, c, gm, gm.symm]
    simp only [e]
    unfold prob
    rw [mul_comm (mean _), ← mean_mul_left]
  have oldc : ∀ i, infl g i - prob u * infl v i ≤ infl (gate g v u) (.inl i) := by
    intro i
    have e : infl g i - prob u * infl v i = mean fun y => mean fun x : κ → Bool =>
        (if g (flip i y) = g y then (0 : ℝ) else 1)
          - (if u x = 1 then 0 else 1) * (if v (flip i y) = v y then 0 else 1) := by
      have inner : ∀ y : ι → Bool, (mean fun x : κ → Bool =>
          (if g (flip i y) = g y then (0 : ℝ) else 1)
            - (if u x = 1 then 0 else 1) * (if v (flip i y) = v y then 0 else 1)) =
          (if g (flip i y) = g y then (0 : ℝ) else 1)
            + (-prob u) * (if v (flip i y) = v y then 0 else 1) := by
        intro y
        have : (fun x : κ → Bool => (if g (flip i y) = g y then (0 : ℝ) else 1)
            - (if u x = 1 then 0 else 1) * (if v (flip i y) = v y then 0 else 1)) =
            fun x => (if g (flip i y) = g y then (0 : ℝ) else 1)
              + (-(if v (flip i y) = v y then (0 : ℝ) else 1))
                * (if u x = 1 then 0 else 1) := by
          funext x
          ring
        rw [this, mean_add, mean_const, mean_mul_left]
        unfold prob
        ring
      simp only [inner]
      rw [mean_add, mean_mul_left]
      unfold infl
      ring
    rw [e]
    unfold infl
    rw [mean_join]
    refine mean_mono fun y => mean_mono fun x => ?_
    rw [fl, gate_join, gate_join]
    rcases sign_cases (hu x) with a | a
    · simp [a]
    have a1 : u x ≠ 1 := by rw [a]; norm_num
    rw [ite_eq_right a1, ite_eq_right a1, ite_eq_right a1, one_mul]
    by_cases h : v (flip i y) = v y
    · rw [h, ite_eq_left rfl, sub_zero]
      simp [mul_left_inj' (ne (hv y))]
    · rw [ite_eq_right h]
      split_ifs <;> norm_num
  unfold influence
  rw [Fintype.sum_sum_type]
  simp only [newc, mul_sum]
  rw [← sum_sub_distrib]
  exact add_le_add (sum_le_sum fun i _ => oldc i) le_rfl

/-! ## Edge isoperimetry -/

lemma binEntropy_chord {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 2⁻¹) : 2 * p * log 2 ≤ binEntropy p := by
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have m1 : (2⁻¹ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have c := strictConcave_binEntropy.concaveOn.2 m0 m1
    (show 0 ≤ 1 - 2 * p by linarith) (show 0 ≤ 2 * p by linarith) (by ring)
  rw [binEntropy_zero, binEntropy_two_inv] at c
  simp only [smul_eq_mul, mul_zero, zero_add] at c
  have : 2 * p * 2⁻¹ = p := by ring
  rwa [this] at c

lemma two_block {a b c : ℕ} (ha : c ≤ a) (hb : c ≤ b) :
    (a : ℝ) * log a + b * log b + 2 * c * log 2 ≤ (a + b : ℕ) * log (a + b : ℕ) := by
  have main : ∀ a b : ℕ, a ≤ b →
      (a : ℝ) * log a + b * log b + 2 * a * log 2 ≤ (a + b : ℕ) * log (a + b : ℕ) := by
    intro a b ab
    rcases Nat.eq_zero_or_pos a with rfl | ap
    · simp
    have x : (0 : ℝ) < a := by exact_mod_cast ap
    have y : (0 : ℝ) < b := by exact_mod_cast lt_of_lt_of_le ap ab
    have s : (0 : ℝ) < a + b := by linarith
    have le : (a : ℝ) ≤ b := by exact_mod_cast ab
    have h := binEntropy_chord (p := a / (a + b)) (div_nonneg x.le s.le) (by
      rw [div_le_iff₀ s]
      linarith)
    have q : 1 - (a : ℝ) / (a + b) = b / (a + b) := by
      field_simp
      ring
    rw [binEntropy, q, inv_div, inv_div, log_div s.ne' x.ne', log_div s.ne' y.ne'] at h
    have := mul_le_mul_of_nonneg_left h s.le
    have l : (a + b : ℝ) * (2 * (a / (a + b)) * log 2) = 2 * a * log 2 := by field_simp
    have r : (a + b : ℝ) * (a / (a + b) * (log (a + b) - log a)
        + b / (a + b) * (log (a + b) - log b)) =
        a * (log (a + b) - log a) + b * (log (a + b) - log b) := by field_simp
    rw [l, r] at this
    push_cast
    linarith
  have l2 : (0 : ℝ) ≤ log 2 := log_nonneg one_le_two
  rcases le_total a b with h | h
  · have : (c : ℝ) ≤ a := by exact_mod_cast ha
    have := mul_le_mul_of_nonneg_right this l2
    have := main a b h
    linarith
  · have : (c : ℝ) ≤ b := by exact_mod_cast hb
    have := mul_le_mul_of_nonneg_right this l2
    have := main b a h
    rw [add_comm b a] at this
    linarith

lemma flip_cons_zero {n : ℕ} (b : Bool) (y : Fin n → Bool) :
    flip 0 (Fin.cons b y : Fin (n + 1) → Bool) = Fin.cons (!b) y := by
  unfold flip
  rw [Fin.update_cons_zero, Fin.cons_zero]

lemma flip_cons_succ {n : ℕ} (b : Bool) (y : Fin n → Bool) (i : Fin n) :
    flip i.succ (Fin.cons b y : Fin (n + 1) → Bool) = Fin.cons b (flip i y) := by
  unfold flip
  rw [Fin.cons_succ, Fin.cons_update]

/-- A subset of the `n`-cube of size `a` spans at most `a log₂ a` directed edges. -/
lemma internal_edges : ∀ (n : ℕ) (A : Finset (Fin n → Bool)),
    (∑ x ∈ A, ((univ.filter fun i => flip i x ∈ A).card : ℝ)) * log 2 ≤ A.card * log A.card := by
  intro n
  induction n with
  | zero =>
    intro A
    have : ∀ x ∈ A, ((univ.filter fun i : Fin 0 => flip i x ∈ A).card : ℝ) = 0 := by simp
    rw [sum_eq_zero this, zero_mul]
    rcases Nat.eq_zero_or_pos A.card with h | h
    · simp [h]
    · exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast h))
  | succ n ih =>
    intro A
    set B : Bool → Finset (Fin n → Bool) := fun b => univ.filter fun y => Fin.cons b y ∈ A with hB
    have mem : ∀ b y, y ∈ B b ↔ Fin.cons b y ∈ A := fun b y => by simp [hB]
    have split : ∀ f : (Fin (n + 1) → Bool) → ℝ,
        ∑ x ∈ A, f x = ∑ b : Bool, ∑ y ∈ B b, f (Fin.cons b y) := by
      intro f
      have e : ∑ x ∈ A, f x = ∑ x : Fin (n + 1) → Bool, if x ∈ A then f x else 0 := by
        rw [sum_ite_mem, univ_inter]
      rw [e, ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) => Bool),
        Fintype.sum_prod_type]
      refine sum_congr rfl fun b _ => ?_
      rw [hB]
      exact (sum_filter _ _).symm
    have deg : ∀ b, ∀ y ∈ B b,
        ((univ.filter fun i => flip i (Fin.cons b y : Fin (n + 1) → Bool) ∈ A).card : ℝ) =
        (if y ∈ B (!b) then 1 else 0) + (univ.filter fun i => flip i y ∈ B b).card := by
      intro b y _
      rw [card_filter, card_filter, Fin.sum_univ_succ]
      push_cast
      rw [flip_cons_zero]
      simp only [flip_cons_succ, mem]
    have size : A.card = (B false).card + (B true).card := by
      have h := split fun _ => 1
      simp only [sum_const, nsmul_eq_mul, mul_one, Fintype.sum_bool] at h
      rw [add_comm (B false).card]
      exact_mod_cast h
    have cross : ∀ b, ∑ y ∈ B b, (if y ∈ B (!b) then (1 : ℝ) else 0) =
        (B false ∩ B true).card := by
      intro b
      rw [sum_boole, filter_mem_eq_inter]
      cases b
      · rfl
      · rw [inter_comm]
        rfl
    have total : ∑ x ∈ A, ((univ.filter fun i => flip i x ∈ A).card : ℝ) =
        ∑ y ∈ B false, ((univ.filter fun i => flip i y ∈ B false).card : ℝ)
        + ∑ y ∈ B true, ((univ.filter fun i => flip i y ∈ B true).card : ℝ)
        + 2 * (B false ∩ B true).card := by
      rw [split, Fintype.sum_bool, sum_congr rfl (deg true), sum_congr rfl (deg false),
        sum_add_distrib, sum_add_distrib, cross, cross]
      ring
    rw [total, size]
    have h := two_block (a := (B false).card) (b := (B true).card) (c := (B false ∩ B true).card)
      (card_le_card inter_subset_left) (card_le_card inter_subset_right)
    have h0 := ih (B false)
    have h1 := ih (B true)
    linarith

omit [Fintype ι] in
lemma flip_flip (i : ι) (x : ι → Bool) : flip i (flip i x) = x := by
  unfold flip
  simp

/-- **Edge isoperimetry** for the total influence of a sign. -/
lemma influence_ge_fin {n : ℕ} (u : (Fin n → Bool) → ℝ) (hu : ∀ x, u x ^ 2 = 1) :
    2 * prob u * -log (prob u) ≤ influence u * log 2 := by
  set A : Finset (Fin n → Bool) := univ.filter fun x => ¬u x = 1 with hA
  have mem : ∀ x, x ∈ A ↔ ¬u x = 1 := fun x => by simp [hA]
  set N : ℝ := (Fintype.card (Fin n → Bool) : ℝ) with hN
  have Np : 0 < N := card_pos'
  have lN : log N = n * log 2 := by
    rw [hN, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [log_pow]
  have pr : prob u = A.card / N := by
    unfold prob mean
    rw [← hN, hA, card_filter]
    push_cast
    exact congrArg (· / N) (sum_congr rfl fun x _ => by split_ifs <;> rfl)
  have edge : ∀ i, infl u i = 2 * (∑ x ∈ A, if flip i x ∈ A then (0 : ℝ) else 1) / N := by
    intro i
    unfold infl mean
    rw [← hN]
    refine congrArg (· / N) ?_
    have e : ∀ x, (if u (flip i x) = u x then (0 : ℝ) else 1) =
        (if x ∈ A then (if flip i x ∈ A then (0 : ℝ) else 1) else 0)
        + (if flip i x ∈ A then (if x ∈ A then (0 : ℝ) else 1) else 0) := by
      intro x
      have ne : (1 : ℝ) ≠ -1 := by norm_num
      rcases sign_cases (hu x) with a | a <;> rcases sign_cases (hu (flip i x)) with b | b <;>
        norm_num [mem, a, b, ne, ne.symm]
    have swap : ∑ x, (if flip i x ∈ A then (if x ∈ A then (0 : ℝ) else 1) else 0)
        = ∑ x, (if x ∈ A then (if flip i x ∈ A then (0 : ℝ) else 1) else 0) := by
      let σ : (Fin n → Bool) ≃ (Fin n → Bool) :=
        ⟨flip i, flip i, flip_flip i, flip_flip i⟩
      rw [← Equiv.sum_comp σ]
      refine sum_congr rfl fun x _ => ?_
      change (if flip i (flip i x) ∈ A then (if flip i x ∈ A then (0 : ℝ) else 1) else 0) = _
      rw [flip_flip]
    simp only [e]
    rw [sum_add_distrib, swap, sum_ite_mem, univ_inter]
    ring
  have count : influence u = 2 * (∑ x ∈ A, ((n : ℝ) - (univ.filter fun i => flip i x ∈ A).card))
      / N := by
    unfold influence
    simp only [edge]
    rw [← sum_div, ← mul_sum, sum_comm]
    refine congrArg (2 * · / N) (sum_congr rfl fun x _ => ?_)
    have : ∀ i, (if flip i x ∈ A then (0 : ℝ) else 1) = 1 - if flip i x ∈ A then 1 else 0 := by
      intro i
      split_ifs <;> ring
    simp only [this, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, sum_boole]
  rcases Nat.eq_zero_or_pos A.card with h | h
  · rw [pr, h]
    simp only [Nat.cast_zero, zero_div, mul_zero, zero_mul]
    exact mul_nonneg (sum_nonneg fun i _ => mean_nonneg fun x => by split_ifs <;> norm_num)
      (log_nonneg one_le_two)
  have Ap : (0 : ℝ) < A.card := by exact_mod_cast h
  rw [pr, log_div Ap.ne' Np.ne', count, lN, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have e := internal_edges n A
  have l : 2 * (A.card / N) * -(log A.card - n * log 2)
      = 2 * (A.card * n * log 2 - A.card * log A.card) / N := by ring
  have r : 2 * (A.card * (n : ℝ) - ∑ x ∈ A, ((univ.filter fun i => flip i x ∈ A).card : ℝ)) / N
      * log 2 = 2 * (A.card * n * log 2
        - (∑ x ∈ A, ((univ.filter fun i => flip i x ∈ A).card : ℝ)) * log 2) / N := by ring
  rw [l, r]
  exact div_le_div_of_nonneg_right (by linarith) Np.le

/-- **Edge isoperimetry** on an arbitrary finite cube. -/
theorem influence_ge (u : (ι → Bool) → ℝ) (hu : ∀ x, u x ^ 2 = 1) :
    2 * prob u * -log (prob u) ≤ influence u * log 2 := by
  set e := Fintype.equivFin ι with he
  set σ : (Fin (Fintype.card ι) → Bool) ≃ (ι → Bool) := Equiv.arrowCongr e.symm (Equiv.refl _)
    with hσ
  have ap : ∀ x i, σ x i = x (e i) := fun x i => rfl
  have tr : ∀ F : (ι → Bool) → ℝ, mean (fun x => F (σ x)) = mean F := by
    intro F
    unfold mean
    rw [Equiv.sum_comp σ, Fintype.card_congr σ]
  have fl : ∀ x i, σ (flip (e i) x) = flip i (σ x) := by
    intro x i
    funext j
    unfold flip
    rw [ap, Function.update_apply, Function.update_apply, ap, ap]
    simp only [e.injective.eq_iff]
  have pr : prob (fun x => u (σ x)) = prob u := tr fun x => if u x = 1 then 0 else 1
  have inf : influence (fun x => u (σ x)) = influence u := by
    unfold influence
    refine (Fintype.sum_equiv e _ _ fun i => ?_).symm
    unfold infl
    rw [← tr]
    simp only [fl]
  have h := influence_ge_fin (fun x => u (σ x)) fun x => hu _
  rwa [pr, inf] at h

/-! ## Closure under an influence budget -/

/-- The Fourier entropy of a constant sign vanishes. -/
lemma entropy_const {c : ℝ} (hc : c ^ 2 = 1) : entropy (fun _ : ι → Bool => c) = 0 := by
  unfold entropy
  rw [sum_eq_zero fun S _ => ?_, zero_div]
  rw [coef_const]
  split_ifs
  · rw [hc, negMulLog_one]
  · norm_num

lemma influence_const (c : ℝ) : influence (fun _ : ι → Bool => c) = 0 := by
  unfold influence infl
  simp [mean_const]

lemma influence_nonneg (F : (ι → Bool) → ℝ) : 0 ≤ influence F :=
  sum_nonneg fun i _ => mean_nonneg fun x => by split_ifs <;> norm_num

/-- The constant of one attachment: `C₀` bounds the private gates, `D` the Fourier rank. -/
noncomputable def bracket (D : ℕ) (C₀ : ℝ) : ℝ :=
  C₀ + 2 * (D + (log 2)⁻¹) + 2 ^ D / 2 * (1 + D + (log 2)⁻¹)

/-- **One attachment.** Under the influence budget, entropy and influence increments are
controlled by the private gate. -/
theorem gate_increments {H : Finset (ι → Bool)} (hH : Translations H) {g v : (ι → Bool) → ℝ}
    {u : (κ → Bool) → ℝ} (hg : ∀ y, g y ^ 2 = 1) (hv : ∀ y, v y ^ 2 = 1)
    (hu : ∀ x, u x ^ 2 = 1) (inv : ∀ h ∈ H, ∀ x, v (shift x h) = v x)
    (active : ∃ y, v y ≠ 1) {D : ℕ} (rank : Fintype.card (ι → Bool) ≤ 2 ^ D * H.card)
    (rare : prob u ≤ 2⁻¹) {C₀ ε : ℝ} (ent : entropy u ≤ C₀ * influence u)
    (budget : prob u * influence v ≤ (1 - ε) * (prob v * influence u)) :
    entropy (gate g v u) - entropy g ≤ bracket D C₀ * (prob v * influence u) ∧
      ε * (prob v * influence u) ≤ influence (gate g v u) - influence g := by
  constructor
  swap
  · have := influence_gate_ge (u := u) hg hv hu
    linarith
  set α := prob u with hα
  set β := prob v with hβ
  set I := influence u with hI
  set L := log (2 : ℝ) with hL
  have L0 : 0 < L := log_pos one_lt_two
  have α0 : 0 ≤ α := prob_nonneg u
  have β0 : 0 ≤ β := prob_nonneg v
  have I0 : 0 ≤ I := influence_nonneg u
  have Hp : (0 : ℝ) < H.card := by exact_mod_cast card_pos.mpr ⟨_, hH.zero⟩
  have rankR : (Fintype.card (ι → Bool) : ℝ) ≤ 2 ^ D * H.card := by exact_mod_cast rank
  set Δ := log (Fintype.card (ι → Bool) / H.card) with hΔ
  have Δle : Δ ≤ D * L := by
    rw [hΔ, hL, ← log_pow]
    exact log_le_log (div_pos card_pos' Hp) ((div_le_iff₀ Hp).mpr rankR)
  have βpow : 1 ≤ β * 2 ^ D := by
    have h := le_prob inv active
    rw [← hβ, div_le_iff₀ card_pos'] at h
    have : (H.card : ℝ) ≤ β * 2 ^ D * H.card := by
      calc (H.card : ℝ) ≤ β * Fintype.card (ι → Bool) := h
        _ ≤ β * (2 ^ D * H.card) := mul_le_mul_of_nonneg_left rankR β0
        _ = β * 2 ^ D * H.card := by ring
    exact le_of_mul_le_mul_right (by rwa [one_mul]) Hp
  have iso := influence_ge u hu
  rw [← hα, ← hI, ← hL] at iso
  have two : 2 * α ≤ I ∧ 2 * α * -log α ≤ I * L := by
    refine ⟨?_, iso⟩
    rcases eq_or_lt_of_le α0 with h | h
    · rw [← h]
      linarith
    have : L ≤ -log α := by
      have := log_le_log h rare
      rw [log_inv, ← hL] at this
      linarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * α by linarith)
    exact le_of_mul_le_mul_right (this.trans iso) L0
  have hbin : binEntropy α ≤ α * (1 - log α) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have := negMulLog_le_one_sub_self (x := 1 - α) (by linarith [prob_le_one u])
    have e : negMulLog α = -(α * log α) := by
      unfold negMulLog
      ring
    linarith
  have main := natEntropy_gate_le hH hg hv hu inv active
  rw [← hα, ← hβ, ← hΔ] at main
  have en : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (F : (τ → Bool) → ℝ),
      natEntropy F = entropy F * L := by
    intro τ _ _ F
    unfold natEntropy entropy
    rw [← hL, div_mul_cancel₀ _ L0.ne']
  rw [en, en, en] at main
  have first : binEntropy α + α * Δ ≤ I * (L + 1 + D * L) / 2 := by
    have a := mul_le_mul_of_nonneg_left Δle α0
    have b := mul_le_mul_of_nonneg_right two.1 (show 0 ≤ 1 + D * L by positivity)
    have c := two.2
    linarith
  have second : binEntropy α + α * Δ ≤ β * I * (2 ^ D / 2 * (L + 1 + D * L)) := by
    refine first.trans ?_
    have : 0 ≤ I * (L + 1 + D * L) / 2 := by positivity
    have := mul_le_mul_of_nonneg_right βpow this
    rw [one_mul] at this
    exact this.trans_eq (by ring)
  have third : 4 * β * α * (Δ + 1) ≤ β * I * (2 * (D * L + 1)) := by
    have Δ1 : Δ + 1 ≤ D * L + 1 := by linarith
    have Δ0 : 0 ≤ Δ := by
      refine log_nonneg ((one_le_div Hp).mpr ?_)
      exact_mod_cast card_le_univ H
    have p : 4 * β * α ≤ 2 * β * I := by nlinarith [mul_le_mul_of_nonneg_left two.1 β0]
    have := mul_le_mul p Δ1 (by linarith) (by positivity)
    exact this.trans_eq (by ring)
  have priv : β * (entropy u * L) ≤ β * I * (C₀ * L) := by
    have := mul_le_mul_of_nonneg_right ent L0.le
    exact (mul_le_mul_of_nonneg_left this β0).trans_eq (by ring)
  have goal : (entropy (gate g v u) - entropy g) * L ≤ bracket D C₀ * (β * I) * L := by
    have e : bracket D C₀ * (β * I) * L
        = β * I * (C₀ * L) + β * I * (2 ^ D / 2 * (L + 1 + D * L))
          + β * I * (2 * (D * L + 1)) := by
      unfold bracket
      rw [← hL]
      field_simp
      ring
    rw [e, sub_mul]
    linarith
  exact le_of_mul_le_mul_right goal L0

/-- Phases built from a constant sign by gated attachments of Fourier rank at most `D`, private
gates with entropy at most `C₀` times their influence, and influence margin `ε`. -/
inductive Built (D : ℕ) (C₀ ε : ℝ) :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ((ι → Bool) → ℝ) → Prop
  | base (ι : Type) [Fintype ι] [DecidableEq ι] (c : ℝ) (hc : c ^ 2 = 1) :
      Built D C₀ ε ι fun _ => c
  | step {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      {g v : (ι → Bool) → ℝ} {u : (κ → Bool) → ℝ} {H : Finset (ι → Bool)}
      (prev : Built D C₀ ε ι g) (hH : Translations H) (hv : ∀ y, v y ^ 2 = 1)
      (hu : ∀ x, u x ^ 2 = 1) (inv : ∀ h ∈ H, ∀ x, v (shift x h) = v x)
      (active : ∃ y, v y ≠ 1) (rank : Fintype.card (ι → Bool) ≤ 2 ^ D * H.card)
      (rare : prob u ≤ 2⁻¹) (ent : entropy u ≤ C₀ * influence u)
      (budget : prob u * influence v ≤ (1 - ε) * (prob v * influence u)) :
      Built D C₀ ε (ι ⊕ κ) (gate g v u)

lemma Built.sq {D : ℕ} {C₀ ε : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → ℝ}
    (h : Built D C₀ ε ι f) : ∀ x, f x ^ 2 = 1 := by
  induction h with
  | base _ c hc => exact fun _ => hc
  | step _ _ hv _ _ _ _ _ _ _ ih => exact gate_sq ih hv

/-- **Closure theorem.** Every such phase satisfies the entropy–influence inequality with a
constant depending only on `D`, `C₀` and `ε`. -/
theorem Built.entropy_le {D : ℕ} {C₀ ε : ℝ} (C0 : 0 ≤ C₀) (ε0 : 0 < ε) {ι : Type} [Fintype ι]
    [DecidableEq ι] {f : (ι → Bool) → ℝ} (h : Built D C₀ ε ι f) :
    entropy f ≤ bracket D C₀ / ε * influence f := by
  have K : 0 ≤ bracket D C₀ := by
    unfold bracket
    have : 0 < log (2 : ℝ) := log_pos one_lt_two
    positivity
  induction h with
  | base _ c hc => rw [entropy_const hc, influence_const, mul_zero]
  | step prev hH hv hu inv active rank rare ent budget ih =>
    obtain ⟨a, b⟩ := gate_increments hH prev.sq hv hu inv active rank rare ent budget
    have := mul_le_mul_of_nonneg_left b (div_nonneg K ε0.le)
    have e : ∀ t, bracket D C₀ / ε * (ε * t) = bracket D C₀ * t := by
      intro t
      field_simp
    rw [e, mul_sub] at this
    linarith

/-! ## Conjunction selectors and monomial phases -/

/-- The sign which is `-1` exactly when all coordinates of `R` are set. -/
def andSign (R : Finset ι) (y : ι → Bool) : ℝ := if ∀ i ∈ R, y i = true then -1 else 1

lemma andSign_sq (R : Finset ι) (y : ι → Bool) : andSign R y ^ 2 = 1 := by
  unfold andSign
  split_ifs <;> norm_num

lemma andSign_conditions (R : Finset ι) :
    ∃ H : Finset (ι → Bool), Translations H ∧ (∀ h ∈ H, ∀ x, andSign R (shift x h) = andSign R x) ∧
      (∃ y, andSign R y ≠ 1) ∧ Fintype.card (ι → Bool) ≤ 2 ^ R.card * H.card := by
  set H : Finset (ι → Bool) := univ.filter fun h => ∀ i ∈ R, h i = false with hH
  have mem : ∀ h, h ∈ H ↔ ∀ i ∈ R, h i = false := fun h => by simp [hH]
  refine ⟨H, ⟨by simp [mem], fun a ha b hb => ?_⟩, fun h hh x => ?_, ⟨fun _ => true, ?_⟩, ?_⟩
  · rw [mem] at ha hb ⊢
    intro i hi
    simp [shift, ha i hi, hb i hi]
  · have : ∀ i ∈ R, shift x h i = x i := fun i hi => by simp [shift, (mem h).mp hh i hi]
    unfold andSign
    exact ite_cond_congr (propext (forall₂_congr fun i hi => by rw [this i hi]))
  · rw [andSign, ite_eq_left fun _ _ => rfl]
    norm_num
  · let clear : (ι → Bool) → (ι → Bool) := fun x i => if i ∈ R then false else x i
    have hc : ∀ x, clear x ∈ H := fun x => (mem _).mpr fun i hi => by simp [clear, hi]
    have inj : Function.Injective fun x : ι → Bool =>
        ((fun i : R => x i.1), (⟨clear x, hc x⟩ : H)) := by
      intro a b ab
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp ab
      funext i
      by_cases hi : i ∈ R
      · exact congrFun h1 ⟨i, hi⟩
      · have := congrFun (congrArg Subtype.val h2) i
        simpa [clear, hi] using this
    refine (Fintype.card_le_of_injective _ inj).trans_eq ?_
    simp

lemma prob_andSign_le (R : Finset ι) : prob (andSign R) * influence (andSign R)
    ≤ prob (andSign R) * (2 * prob (andSign R) * R.card) := by
  refine mul_le_mul_of_nonneg_left ?_ (prob_nonneg _)
  have other : ∀ i ∉ R, infl (andSign R) i = 0 := by
    intro i hi
    have : ∀ x, andSign R (flip i x) = andSign R x := by
      intro x
      have : ∀ j ∈ R, flip i x j = x j := by
        intro j hj
        exact Function.update_of_ne (fun e => hi (by rw [← e]; exact hj)) _ _
      unfold andSign
      exact ite_cond_congr (propext (forall₂_congr fun j hj => by rw [this j hj]))
    unfold infl
    simp [this, mean_const]
  have each : ∀ i, infl (andSign R) i ≤ 2 * prob (andSign R) := by
    intro i
    have tr : (mean fun x => if andSign R (flip i x) = 1 then (0 : ℝ) else 1)
        = prob (andSign R) := by
      unfold prob mean
      exact congrArg (· / _) (Equiv.sum_comp ⟨flip i, flip i, flip_flip i, flip_flip i⟩
        fun x => if andSign R x = 1 then (0 : ℝ) else 1)
    have : infl (andSign R) i ≤ mean fun x => (if andSign R (flip i x) = 1 then (0 : ℝ) else 1)
        + (if andSign R x = 1 then 0 else 1) := by
      refine mean_mono fun x => ?_
      split_ifs with h1 h2 h3 <;> norm_num
      all_goals exact absurd (by simp_all) h1
    rw [mean_add, tr] at this
    unfold prob at this ⊢
    linarith
  unfold influence
  rw [← sum_subset (subset_univ R) fun i _ hi => other i hi]
  refine (sum_le_sum fun i _ => each i).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]

/-- A conjunction selector on at most `R` old bits satisfies the budget with margin
`1 / (R + 1)` as soon as the private gate has `I(u) ≥ 2 (r + 1) α`. -/
theorem Built.conjunction {R : ℕ} {C₀ : ℝ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {g : (ι → Bool) → ℝ} {u : (κ → Bool) → ℝ}
    (prev : Built R C₀ (1 / (R + 1)) ι g) (S : Finset ι) (hS : S.card ≤ R)
    (hu : ∀ x, u x ^ 2 = 1) (rare : prob u ≤ 2⁻¹) (ent : entropy u ≤ C₀ * influence u)
    (heavy : 2 * (S.card + 1) * prob u ≤ influence u) :
    Built R C₀ (1 / (R + 1)) (ι ⊕ κ) (gate g (andSign S) u) := by
  obtain ⟨H, hH, inv, active, rank⟩ := andSign_conditions S
  refine prev.step hH (andSign_sq S) hu inv active
    (rank.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hS))) rare ent ?_
  set α := prob u
  set β := prob (andSign S)
  set I := influence u
  have α0 : 0 ≤ α := prob_nonneg u
  have β0 : 0 ≤ β := prob_nonneg _
  have key : 2 * α * S.card ≤ (1 - 1 / (R + 1)) * I := by
    have e : (1 : ℝ) - 1 / (R + 1) = R / (R + 1) := by
      field_simp
      ring
    have le : (S.card : ℝ) ≤ R := by exact_mod_cast hS
    rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left heavy (Nat.cast_nonneg (α := ℝ) R)
    nlinarith [mul_le_mul_of_nonneg_left le α0]
  calc α * influence (andSign S)
      ≤ β * (2 * α * S.card) := by
        have h := prob_andSign_le S
        change β * influence (andSign S) ≤ β * (2 * β * S.card) at h
        have b : influence (andSign S) ≤ 2 * β * S.card := by
          rcases eq_or_lt_of_le β0 with z | z
          · obtain ⟨y, hy⟩ := active
            have hb := le_prob inv ⟨y, hy⟩
            change _ ≤ β at hb
            have Hp : (0 : ℝ) < H.card := by exact_mod_cast card_pos.mpr ⟨_, hH.zero⟩
            have := div_pos Hp (card_pos' (ι := ι))
            linarith
          · exact le_of_mul_le_mul_left h z
        exact (mul_le_mul_of_nonneg_left b α0).trans_eq (by ring)
    _ ≤ β * ((1 - 1 / (R + 1)) * I) := mul_le_mul_of_nonneg_left key β0
    _ = (1 - 1 / (R + 1)) * (β * I) := by ring

section Monomial

variable (κ)

/-- The monomial phase of all coordinates. -/
def monomial : (κ → Bool) → ℝ := andSign univ

variable {κ}

lemma monomial_eq (x : κ → Bool) : monomial κ x = if x = fun _ => true then -1 else 1 := by
  unfold monomial andSign
  exact ite_cond_congr (by simp [funext_iff])

lemma prob_monomial : prob (monomial κ) = 1 / Fintype.card (κ → Bool) := by
  unfold prob mean
  congr 1
  have : ∀ x : κ → Bool, (if monomial κ x = 1 then (0 : ℝ) else 1)
      = if x = fun _ => true then 1 else 0 := by
    intro x
    have ne : (-1 : ℝ) ≠ 1 := by norm_num
    rw [monomial_eq]
    split_ifs <;> first | rfl | exact absurd rfl ‹_›
  simp only [this, sum_ite_eq', mem_univ, ite_true]

lemma infl_monomial (j : κ) : infl (monomial κ) j = 2 * prob (monomial κ) := by
  rw [prob_monomial]
  unfold infl mean
  rw [mul_one_div]
  congr 1
  set t : κ → Bool := fun _ => true with ht
  have ft : flip j t ≠ t := fun h => by
    have := congrFun h j
    simp [flip, ht] at this
  have e : ∀ x : κ → Bool, (if monomial κ (flip j x) = monomial κ x then (0 : ℝ) else 1)
      = (if x = t then 1 else 0) + (if x = flip j t then 1 else 0) := by
    intro x
    have ne : (-1 : ℝ) ≠ 1 := by norm_num
    have iff : flip j x = t ↔ x = flip j t :=
      ⟨fun h => by rw [← h, flip_flip], fun h => by rw [h, flip_flip]⟩
    rw [monomial_eq, monomial_eq, ← ht]
    simp only [iff]
    by_cases a : x = t
    · subst a
      simp [ft.symm, ne.symm]
    by_cases b : x = flip j t
    · simp [b, ft, ne]
    simp [a, b]
  simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  norm_num

lemma influence_monomial :
    influence (monomial κ) = 2 * Fintype.card κ * prob (monomial κ) := by
  unfold influence
  simp only [infl_monomial, sum_const, card_univ, nsmul_eq_mul]
  ring

lemma entropy_monomial [Nonempty κ] : entropy (monomial κ) ≤ 4 * influence (monomial κ) := by
  set α := prob (monomial κ) with hα
  set N : ℝ := (Fintype.card (κ → Bool) : ℝ) with hN
  set k := Fintype.card κ with hk
  have k1 : 1 ≤ k := Fintype.card_pos
  have Np : 0 < N := card_pos'
  have Nk : N = 2 ^ k := by
    rw [hN, Fintype.card_fun, Fintype.card_bool, ← hk]
    push_cast
    rfl
  have αN : α = 1 / N := by rw [hα, hN, prob_monomial]
  have N2 : 2 ≤ N := by
    rw [Nk]
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ k := pow_le_pow_right₀ one_le_two k1
  have α0 : 0 < α := by rw [αN]; positivity
  have α2 : α ≤ 2⁻¹ := by
    rw [αN, one_div]
    exact inv_anti₀ two_pos N2
  set L := log (2 : ℝ) with hL
  have L0 : 0 < L := log_pos one_lt_two
  have L1 : 1 / 2 ≤ L := by
    have := Real.log_two_gt_d9
    rw [← hL] at this
    linarith
  have logα : log α = -(k * L) := by
    rw [αN, one_div, log_inv, Nk, log_pow]
  have c : ∀ T, coef (monomial κ) T = (if T = ∅ then 1 else 0) - 2 * chi T (fun _ => true) * α := by
    intro T
    have one := coef_const (ι := κ) 1 T
    unfold coef at one ⊢
    have e : (fun x => monomial κ x * chi T x) = fun x => 1 * chi T x
        + (-2) * (if x = fun _ => true then chi T x else 0) := by
      funext x
      rw [monomial_eq]
      split_ifs <;> ring
    have m : (mean fun x : κ → Bool => if x = fun _ => true then chi T x else 0)
        = chi T (fun _ => true) * α := by
      unfold mean
      rw [sum_ite_eq' univ, ite_eq_left (mem_univ _), αN, ← hN]
      ring
    rw [e, mean_add, one, mean_mul_left, m]
    ring
  set w := 4 * α * (1 - α) with hw
  have c0 : coef (monomial κ) ∅ ^ 2 = 1 - w := by
    rw [c, ite_eq_left rfl, hw]
    have : chi (∅ : Finset κ) (fun _ => true) = 1 := prod_empty
    rw [this]
    ring
  have cT : ∀ T ∈ univ.erase (∅ : Finset κ), coef (monomial κ) T ^ 2 = 4 * α ^ 2 := by
    intro T hT
    rw [c, ite_eq_right (mem_erase.mp hT).1]
    have := chi_sq T (fun _ => true)
    linear_combination (4 * α ^ 2) * this
  have cnt : ((univ.erase (∅ : Finset κ)).card : ℝ) * (4 * α ^ 2) = w := by
    have : (univ.erase (∅ : Finset κ)).card + 1 = Fintype.card (κ → Bool) := by
      rw [card_erase_add_one (mem_univ _), card_univ, Fintype.card_finset, Fintype.card_fun,
        Fintype.card_bool]
    have : ((univ.erase (∅ : Finset κ)).card : ℝ) = N - 1 := by
      rw [hN, ← this]
      push_cast
      ring
    rw [this, hw, αN]
    field_simp
  have w0 : 0 ≤ w := mul_nonneg (by linarith) (by linarith)
  have w4 : w ≤ 4 * α := by nlinarith
  have l4 : negMulLog (4 * α ^ 2) = 4 * α ^ 2 * (2 * k - 2) * L := by
    have l : log (4 * α ^ 2) = 2 * L + 2 * log α := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [log_mul four_ne_zero (pow_ne_zero 2 α0.ne'), this, log_pow, log_pow, ← hL]
      push_cast
      ring
    unfold negMulLog
    rw [l, logα]
    ring
  have nat : natEntropy (monomial κ) ≤ w + w * (2 * k - 2) * L := by
    unfold natEntropy
    rw [← sum_erase_add _ _ (mem_univ ∅), c0,
      sum_congr rfl fun T hT => by rw [cT T hT, l4], sum_const, nsmul_eq_mul]
    have z := negMulLog_le_one_sub_self (x := 1 - w) (by rw [← c0]; positivity)
    have e : ((univ.erase (∅ : Finset κ)).card : ℝ) * (4 * α ^ 2 * (2 * k - 2) * L)
        = w * (2 * k - 2) * L := by
      rw [← cnt]
      ring
    rw [e]
    linarith
  have kR : (1 : ℝ) ≤ k := by exact_mod_cast k1
  rw [influence_monomial, ← hα, ← hk]
  unfold entropy
  change natEntropy (monomial κ) / L ≤ _
  rw [div_le_iff₀ L0]
  have a : w * (2 * k - 2) * L ≤ 4 * α * (2 * k - 2) * L :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w4 (by linarith)) L0.le
  have b := mul_le_mul_of_nonneg_left L1 (show 0 ≤ 8 * α by linarith)
  linarith

end Monomial

/-- Exclusive-or of monomials, ordered so that each one reuses at most `R` earlier variables and
has more fresh variables than reused ones. -/
inductive Monomials (R : ℕ) : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ((ι → Bool) → ℝ) → Prop
  | base (ι : Type) [Fintype ι] [DecidableEq ι] (c : ℝ) (hc : c ^ 2 = 1) :
      Monomials R ι fun _ => c
  | step {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      {g : (ι → Bool) → ℝ} (prev : Monomials R ι g) (S : Finset ι) (hS : S.card ≤ R)
      (fresh : S.card + 1 ≤ Fintype.card κ) :
      Monomials R (ι ⊕ κ) (gate g (andSign S) (monomial κ))

/-- The new phase of a monomial step is the old phase times the sign of one monomial. -/
lemma gate_monomial (g : (ι → Bool) → ℝ) (S : Finset ι) (y : ι → Bool) (x : κ → Bool) :
    gate g (andSign S) (monomial κ) (join y x)
      = g y * if (∀ i ∈ S, y i = true) ∧ ∀ j, x j = true then -1 else 1 := by
  have ne : (-1 : ℝ) ≠ 1 := by norm_num
  rw [gate_join, monomial_eq]
  unfold andSign
  by_cases a : x = fun _ => true
  · have b : ∀ j, x j = true := fun j => congrFun a j
    rw [ite_eq_left a, ite_eq_right ne]
    simp [b]
  · have b : ¬∀ j, x j = true := fun h => a (funext h)
    rw [ite_eq_right a, ite_eq_left rfl]
    simp [b]

lemma Monomials.built {R : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → ℝ}
    (h : Monomials R ι f) : Built R 4 (1 / (R + 1)) ι f := by
  induction h with
  | base _ c hc => exact .base _ c hc
  | @step ι κ _ _ _ _ g _ S hS fresh ih =>
    have : Nonempty κ := Fintype.card_pos_iff.mp (lt_of_lt_of_le (Nat.succ_pos _) fresh)
    refine ih.conjunction S hS (fun x => andSign_sq _ x) ?_ entropy_monomial ?_
    · rw [prob_monomial, one_div]
      refine inv_anti₀ two_pos ?_
      rw [Fintype.card_fun, Fintype.card_bool]
      exact_mod_cast Nat.le_self_pow Fintype.card_ne_zero 2
    · rw [influence_monomial]
      have : (S.card : ℝ) + 1 ≤ Fintype.card κ := by exact_mod_cast fresh
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this zero_le_two)
        (prob_nonneg _)

/-- **Monomial phases.** The entropy–influence inequality holds with a constant depending only on
the number `R` of reused variables, with no bound on degrees or on the number of monomials. -/
theorem Monomials.entropy_le {R : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → ℝ}
    (h : Monomials R ι f) :
    entropy f ≤ (R + 1) * bracket R 4 * influence f := by
  have := h.built.entropy_le (by norm_num) (by positivity)
  rwa [div_div_eq_mul_div, div_one, mul_comm (bracket R 4)] at this

end GatedEntropy
