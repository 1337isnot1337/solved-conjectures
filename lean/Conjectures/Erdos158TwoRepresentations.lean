import Conjectures.Erdos158TwoRepresentations.Boxes
import Mathlib.Tactic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An infinite set with at most two representations and exponent `√6 - 2`

This module formalizes the theorem of `results/erdos-158-two-representations/power.md`
(a partial result on Erdős Problem 158). `exists_two_representation_set` produces one set `A` of
positive integers such that every integer has at most two representations `a + b` with `a, b ∈ A`
and `a ≤ b`, and whose counting function lies between `x^(√6-2) exp(-C √(log x))` and `x^(√6-2)`
for every sufficiently large real `x`. Nothing is assumed.

The proof follows the written one, with four simplifications that do not affect the statement.

* The digit at position `i` is shifted by a random linear combination of earlier raw digits
  modulo a prime `M i ≥ 2 q i`. The written proof rounds a real combination instead.
* The sphere condition gives a nonzero integer minor. The distinct primes `M i` that divide it
  have a product at most `2^(2k+3)`, which bounds the loss at positions where independence fails.
* Block `k` uses the primes in `(N (k-1), N k]`, so the lower Chebyshev bound for `π` suffices.
* The coefficients come from an infinite product of uniform measures and Borel–Cantelli.

The restriction on a counterexample, Theorem 1 of `boxes.md`, is in the submodule `Boxes`.
-/

set_option linter.style.header false

namespace Erdos158TwoRepresentations

open MeasureTheory

/-! ## The primes used as moduli -/

/-- A prime in `(2^(i+1), 2^(i+2)]`, from Bertrand's postulate. -/
noncomputable def q (i : ℕ) : ℕ :=
  (Nat.exists_prime_lt_and_le_two_mul (2 ^ (i + 1)) (by positivity)).choose

lemma q_prime (i : ℕ) : (q i).Prime :=
  (Nat.exists_prime_lt_and_le_two_mul (2 ^ (i + 1)) (by positivity)).choose_spec.1

lemma lt_q (i : ℕ) : 2 ^ (i + 1) < q i :=
  (Nat.exists_prime_lt_and_le_two_mul (2 ^ (i + 1)) (by positivity)).choose_spec.2.1

lemma q_le (i : ℕ) : q i ≤ 2 ^ (i + 2) := by
  have := (Nat.exists_prime_lt_and_le_two_mul (2 ^ (i + 1)) (by positivity)).choose_spec.2.2
  calc q i ≤ 2 * 2 ^ (i + 1) := this
    _ = 2 ^ (i + 2) := by ring

lemma q_strictMono : StrictMono q :=
  strictMono_nat_of_lt_succ fun i => (q_le i).trans_lt (lt_q (i + 1))

/-- The prime modulus of the encoded digit at position `i`. -/
noncomputable def M (i : ℕ) : ℕ := q (i + 2)

instance (i : ℕ) : Fact (M i).Prime := ⟨q_prime _⟩

lemma M_pos (i : ℕ) : 0 < M i := (q_prime _).pos

lemma two_q_le_M (i : ℕ) : 2 * q i ≤ M i := by
  have h1 := q_le i
  have h2 := lt_q (i + 2)
  have : 2 ^ (i + 2 + 1) = 2 * 2 ^ (i + 2) := by ring
  unfold M; omega

lemma M_le (i : ℕ) : M i ≤ 8 * q i := by
  have h1 := q_le (i + 2)
  have h2 := lt_q i
  have : 2 ^ (i + 2 + 2) = 8 * 2 ^ (i + 1) := by ring
  unfold M; omega

/-- The product of the first `k` discrete logarithm moduli. -/
noncomputable def Q (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, q i

/-- The place value of position `k`. -/
noncomputable def W (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, 4 * M i

lemma Q_pos (k : ℕ) : 0 < Q k := Finset.prod_pos fun i _ => (q_prime i).pos

lemma W_pos (k : ℕ) : 0 < W k := Finset.prod_pos fun i _ => by have := M_pos i; omega

lemma Q_succ (k : ℕ) : Q (k + 1) = Q k * q k := Finset.prod_range_succ _ _

lemma W_succ (k : ℕ) : W (k + 1) = W k * (4 * M k) := Finset.prod_range_succ _ _

lemma W_mono : Monotone W := monotone_nat_of_le_succ fun k => by
  rw [W_succ]; exact Nat.le_mul_of_pos_right _ (by have := M_pos k; omega)

lemma Q_le_W (k : ℕ) : Q k ≤ W k :=
  Finset.prod_le_prod fun i _ => by have := two_q_le_M i; omega

lemma W_le (k : ℕ) : W k ≤ 32 ^ k * Q k := by
  calc W k ≤ ∏ i ∈ Finset.range k, 32 * q i :=
        Finset.prod_le_prod fun i _ => by have := M_le i; omega
    _ = 32 ^ k * Q k := by simp [Finset.prod_mul_distrib, Q]

lemma two_pow_le_Q (k : ℕ) : 2 ^ (k * k) ≤ Q k ^ 2 := by
  induction k with
  | zero => simp [Q]
  | succ k ih =>
    rw [Q_succ, mul_pow]
    calc 2 ^ ((k + 1) * (k + 1)) ≤ 2 ^ (k * k) * (2 ^ (k + 1)) ^ 2 := by
          rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      _ ≤ _ := Nat.mul_le_mul ih (Nat.pow_le_pow_left (lt_q k).le 2)

lemma Q_le_two_pow (k : ℕ) : Q k ≤ 2 ^ (k * (k + 2)) := by
  induction k with
  | zero => simp [Q]
  | succ k ih =>
    rw [Q_succ]
    calc Q k * q k ≤ 2 ^ (k * (k + 2)) * 2 ^ (k + 2) := Nat.mul_le_mul ih (q_le k)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- Congruences modulo each prime combine to one modulo the product. -/
lemma modEq_Q {a b k : ℕ} (h : ∀ i < k, a ≡ b [MOD q i]) : a ≡ b [MOD Q k] := by
  induction k with
  | zero => simpa [Q] using Nat.modEq_one
  | succ k ih =>
    rw [Q_succ, ← Nat.modEq_and_modEq_iff_modEq_mul]
    · exact ⟨ih fun i hi => h i (by omega), h k (by omega)⟩
    · exact Nat.Coprime.prod_left fun i hi => (Nat.coprime_primes (q_prime i) (q_prime k)).2
        (q_strictMono.injective.ne (by have := Finset.mem_range.1 hi; omega))

/-! ## Discrete logarithms -/

lemma exists_dlog {p : ℕ} (hp : p.Prime) : ∃ L : ℕ → ℕ, (∀ n, L n < p) ∧
    ∀ a b c d : ℕ, a.Coprime p → b.Coprime p → c.Coprime p → d.Coprime p →
      L a + L b = L c + L d → a * b ≡ c * d [MOD p] := by
  have := Fact.mk hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have key : ∀ u : (ZMod p)ˣ, ∃ n < p, g ^ n = u := by
    intro u
    obtain ⟨n, hn, h⟩ := (isOfFinOrder_of_finite g).mem_zpowers_iff_mem_range_orderOf.1 (hg u)
      |> Finset.mem_image.1
    refine ⟨n, (Finset.mem_range.1 hn).trans_le ?_, h⟩
    calc orderOf g ≤ Fintype.card (ZMod p)ˣ := orderOf_le_card_univ
      _ ≤ p := by rw [ZMod.card_units]; omega
  choose f hf hf' using key
  refine ⟨fun n => if h : n.Coprime p then f (ZMod.unitOfCoprime n h) else 0, fun n => ?_, ?_⟩
  · dsimp only; split_ifs
    · exact hf _
    · exact hp.pos
  · intro a b c d ha hb hc hd h
    have h' : f (ZMod.unitOfCoprime a ha) + f (ZMod.unitOfCoprime b hb) =
        f (ZMod.unitOfCoprime c hc) + f (ZMod.unitOfCoprime d hd) := by
      simpa only [dite_eq_left ha, dite_eq_left hb, dite_eq_left hc, dite_eq_left hd] using h
    have h2 := congrArg (g ^ ·) h'
    simp only [pow_add, hf'] at h2
    have h3 := congrArg Units.val h2
    simp only [Units.val_mul, ZMod.coe_unitOfCoprime] at h3
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (by push_cast; exact h3)

/-- The raw digit `b i n`: a discrete logarithm of `n` modulo `q i`. -/
noncomputable def b (i : ℕ) : ℕ → ℕ := (exists_dlog (q_prime i)).choose

lemma b_lt (i n : ℕ) : b i n < q i := (exists_dlog (q_prime i)).choose_spec.1 n

lemma b_mul {i a b' c d : ℕ} (ha : a.Coprime (q i)) (hb : b'.Coprime (q i))
    (hc : c.Coprime (q i)) (hd : d.Coprime (q i)) (h : b i a + b i b' = b i c + b i d) :
    a * b' ≡ c * d [MOD q i] :=
  (exists_dlog (q_prime i)).choose_spec.2 a b' c d ha hb hc hd h

/-! ## The encoding -/

/-- The coefficient space: at position `i`, a row of `i` residues modulo `M i`. -/
abbrev Rows : Type := ∀ i : ℕ, Fin i → ZMod (M i)

/-- The shifted digit. -/
noncomputable def dig (θ : Rows) (i p : ℕ) : ℕ :=
  ((b i p : ZMod (M i)) + ∑ h : Fin i, θ i h * (b h p : ZMod (M i))).val

/-- The encoded integer of `p` in a block of length `k`. -/
noncomputable def enc (θ : Rows) (k p : ℕ) : ℕ := ∑ i ∈ Finset.range k, (M i + dig θ i p) * W i

/-- The digit at every position, zero beyond the length of the block. -/
noncomputable def pad (θ : Rows) (k p i : ℕ) : ℕ := if i < k then M i + dig θ i p else 0

lemma dig_lt (θ : Rows) (i p : ℕ) : dig θ i p < M i := ZMod.val_lt _

lemma pad_lt (θ : Rows) (k p i : ℕ) : pad θ k p i < 2 * M i := by
  have := dig_lt θ i p
  have := M_pos i
  unfold pad; split_ifs <;> omega

lemma enc_eq_pad (θ : Rows) {k K : ℕ} (h : k ≤ K) (p : ℕ) :
    enc θ k p = ∑ i ∈ Finset.range K, pad θ k p i * W i := by
  unfold enc
  rw [← Finset.sum_subset (Finset.range_mono h)]
  · exact Finset.sum_congr rfl fun i hi => by simp [pad, Finset.mem_range.1 hi]
  · intro i _ hi; simp [pad, show ¬ i < k by simpa using hi]

lemma digits_lt {K : ℕ} {e : ℕ → ℕ} (he : ∀ i < K, e i < 4 * M i) :
    ∑ i ∈ Finset.range K, e i * W i < W K := by
  induction K with
  | zero => simp [W]
  | succ K ih =>
    rw [Finset.sum_range_succ, W_succ]
    have h1 := ih fun i hi => he i (by omega)
    have h2 : (e K + 1) * W K ≤ 4 * M K * W K := Nat.mul_le_mul_right _ (he K (by omega))
    nlinarith

lemma digits_unique {K : ℕ} {e f : ℕ → ℕ} (he : ∀ i < K, e i < 4 * M i)
    (hf : ∀ i < K, f i < 4 * M i)
    (h : ∑ i ∈ Finset.range K, e i * W i = ∑ i ∈ Finset.range K, f i * W i) :
    ∀ i < K, e i = f i := by
  induction K with
  | zero => intro i hi; omega
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h
    have h1 := digits_lt fun i (hi : i < K) => he i (by omega)
    have h2 := digits_lt fun i (hi : i < K) => hf i (by omega)
    have hK : e K = f K := by
      have := congrArg (· / W K) h
      simpa [Nat.add_mul_div_right _ _ (W_pos K), Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]
        using this
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih (fun i hi => he i (by omega)) (fun i hi => hf i (by omega))
        (by rw [hK] at h; omega) i hi
    · exact hK

lemma enc_lt (θ : Rows) (k p : ℕ) : enc θ k p < W k :=
  digits_lt fun i _ => by have := dig_lt θ i p; have := M_pos i; omega

lemma le_enc (θ : Rows) (k p : ℕ) : W k ≤ enc θ (k + 1) p := by
  unfold enc
  rw [Finset.sum_range_succ]
  have := M_pos k
  calc W k ≤ (M k + dig θ k p) * W k := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ _ := Nat.le_add_left _ _

/-- Equal sums have equal digit sums at every position. -/
lemma pad_sum {θ : Rows} {k l k' l' p r p' r' : ℕ}
    (h : enc θ k p + enc θ l r = enc θ k' p' + enc θ l' r') (i : ℕ) :
    pad θ k p i + pad θ l r i = pad θ k' p' i + pad θ l' r' i := by
  set K := k + l + k' + l' + i + 1 with hK
  rw [enc_eq_pad θ (show k ≤ K by omega), enc_eq_pad θ (show l ≤ K by omega),
    enc_eq_pad θ (show k' ≤ K by omega), enc_eq_pad θ (show l' ≤ K by omega),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at h
  simp only [← add_mul] at h
  refine digits_unique (fun i _ => ?_) (fun i _ => ?_) h i (by omega)
  · have := pad_lt θ k p i; have := pad_lt θ l r i; omega
  · have := pad_lt θ k' p' i; have := pad_lt θ l' r' i; omega

/-- A sum determines the unordered pair of block lengths. -/
lemma lengths_eq {θ : Rows} {k l k' l' p r p' r' : ℕ} (hl : l ≤ k) (hl' : l' ≤ k')
    (h : enc θ k p + enc θ l r = enc θ k' p' + enc θ l' r') : k = k' ∧ l = l' := by
  have key : ∀ i, (i < k ↔ i < k') ∧ (i < l ↔ i < l') := by
    intro i
    have h := pad_sum h i
    have := M_pos i
    have := dig_lt θ i p
    have := dig_lt θ i r
    have := dig_lt θ i p'
    have := dig_lt θ i r'
    unfold pad at h
    split_ifs at h <;> omega
  have h1 := (key k).1; have h2 := (key k').1; have h3 := (key l).2; have h4 := (key l').2
  omega

/-- Positions present in both summands determine the sums of raw digits. -/
lemma raw_sum {θ : Rows} {k l p r p' r' : ℕ} (hl : l ≤ k)
    (h : enc θ k p + enc θ l r = enc θ k p' + enc θ l r') :
    ∀ i < l, b i p + b i r = b i p' + b i r' := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have h1 := pad_sum h i
    simp only [pad, hi, hi.trans_le hl, ite_true] at h1
    have h2 : dig θ i p + dig θ i r = dig θ i p' + dig θ i r' := by omega
    have h3 := congrArg (Nat.cast : ℕ → ZMod (M i)) h2
    simp only [dig, Nat.cast_add, ZMod.natCast_val, ZMod.cast_id', id_eq] at h3
    have h4 : ∑ h : Fin i, θ i h * (b h p : ZMod (M i)) + ∑ h : Fin i, θ i h * (b h r : ZMod (M i))
        = ∑ h : Fin i, θ i h * (b h p' : ZMod (M i)) +
          ∑ h : Fin i, θ i h * (b h r' : ZMod (M i)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := congrArg (Nat.cast : ℕ → ZMod (M i)) (ih j j.2 (by omega))
      push_cast at this
      rw [← mul_add, ← mul_add, this]
    have h5 : ((b i p + b i r : ℕ) : ZMod (M i)) = ((b i p' + b i r' : ℕ) : ZMod (M i)) := by
      push_cast; linear_combination h3 - h4
    have h6 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h5
    have := b_lt i p; have := b_lt i r; have := b_lt i p'; have := b_lt i r'
    have := two_q_le_M i
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h6

/-- Positions present only in the larger summand. -/
lemma high_dig {θ : Rows} {k l p r p' r' : ℕ}
    (h : enc θ k p + enc θ l r = enc θ k p' + enc θ l r') :
    ∀ i < k, l ≤ i → dig θ i p = dig θ i p' := by
  intro i hi hl
  have h1 := pad_sum h i
  simp only [pad, hi, not_lt.2 hl, ite_true, ite_false] at h1
  omega

/-- The primes in block `k` avoid all moduli used by the block. -/
lemma coprime_q {p k : ℕ} (hp : p.Prime) (hq : ∀ i < k, q i < p) : ∀ i < k, p.Coprime (q i) :=
  fun i hi => (Nat.coprime_primes hp (q_prime i)).2 (hq i hi).ne'

/-- Equality of sums gives a congruence between the products of the encoded primes. -/
lemma prod_modEq {θ : Rows} {k l p r p' r' : ℕ} (hl : l ≤ k)
    (hp : ∀ i < l, p.Coprime (q i)) (hr : ∀ i < l, r.Coprime (q i))
    (hp' : ∀ i < l, p'.Coprime (q i)) (hr' : ∀ i < l, r'.Coprime (q i))
    (h : enc θ k p + enc θ l r = enc θ k p' + enc θ l r') : p * r ≡ p' * r' [MOD Q l] :=
  modEq_Q fun i hi => b_mul (hp i hi) (hr i hi) (hp' i hi) (hr' i hi) (raw_sum hl h i hi)

/-- The first `t` raw digits determine a number below `Q t`. -/
lemma eq_of_raw {p r t : ℕ} (hp : ∀ i < t, p.Coprime (q i)) (hr : ∀ i < t, r.Coprime (q i))
    (hpt : p < Q t) (hrt : r < Q t) (h : ∀ i < t, b i p = b i r) : p = r := by
  have : p ≡ r [MOD Q t] := modEq_Q fun i hi => by
    have := b_mul (hp i hi) (hp i hi) (hr i hi) (hp i hi) (by rw [h i hi])
    exact Nat.ModEq.cancel_right_of_coprime (Nat.coprime_comm.1 (hp i hi)) this
  exact Nat.ModEq.eq_of_lt_of_lt this hpt hrt

/-! ## Two independent conditions -/

/-- Three distinct integer vectors of the same norm have a nonzero `2 × 2` minor. -/
lemma exists_minor {t : ℕ} {x y z : ℕ → ℤ}
    (hxy : ∑ i ∈ Finset.range t, y i ^ 2 = ∑ i ∈ Finset.range t, x i ^ 2)
    (hxz : ∑ i ∈ Finset.range t, z i ^ 2 = ∑ i ∈ Finset.range t, x i ^ 2)
    (h1 : ∃ i < t, y i ≠ x i) (h2 : ∃ i < t, z i ≠ x i) (h3 : ∃ i < t, z i ≠ y i) :
    ∃ h < t, ∃ h' < t,
      (y h - x h) * (z h' - x h') - (y h' - x h') * (z h - x h) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨j, hj, hj'⟩ := h1
  set m := y j - x j with hm
  set n := z j - x j with hn
  have hm0 : m ≠ 0 := sub_ne_zero.2 hj'
  have key : ∀ i < t, m * (z i - x i) = n * (y i - x i) := fun i hi => by
    have := hcon j hj i hi; rw [← hm, ← hn] at this; linarith
  set S := ∑ i ∈ Finset.range t, (y i - x i) ^ 2 with hS
  have e1 : S + 2 * ∑ i ∈ Finset.range t, x i * (y i - x i) = 0 := by
    have : S + 2 * ∑ i ∈ Finset.range t, x i * (y i - x i)
        = ∑ i ∈ Finset.range t, y i ^ 2 - ∑ i ∈ Finset.range t, x i ^ 2 := by
      rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hxy, sub_self]
  have e2 : ∑ i ∈ Finset.range t, (z i - x i) ^ 2 +
      2 * ∑ i ∈ Finset.range t, x i * (z i - x i) = 0 := by
    have : ∑ i ∈ Finset.range t, (z i - x i) ^ 2 +
        2 * ∑ i ∈ Finset.range t, x i * (z i - x i)
        = ∑ i ∈ Finset.range t, z i ^ 2 - ∑ i ∈ Finset.range t, x i ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hxz, sub_self]
  have e3 : m ^ 2 * ∑ i ∈ Finset.range t, (z i - x i) ^ 2 = n ^ 2 * S := by
    rw [hS, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← mul_pow, ← mul_pow, key i (Finset.mem_range.1 hi)]
  have e4 : m * ∑ i ∈ Finset.range t, x i * (z i - x i) =
      n * ∑ i ∈ Finset.range t, x i * (y i - x i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    linear_combination x i * key i (Finset.mem_range.1 hi)
  have hSpos : 0 < S := Finset.sum_pos' (fun i _ => sq_nonneg _)
    ⟨j, Finset.mem_range.2 hj, by positivity⟩
  have e5 : n * (n - m) * S = 0 := by
    linear_combination m ^ 2 * e2 - e3 - 2 * m * e4 - n * m * e1
  rcases mul_eq_zero.1 e5 with e5 | e5
  · rcases mul_eq_zero.1 e5 with e5 | e5
    · obtain ⟨i, hi, hi'⟩ := h2
      have := key i hi
      rw [e5, zero_mul] at this
      exact hi' (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hm0))
    · obtain ⟨i, hi, hi'⟩ := h3
      have := key i hi
      rw [sub_eq_zero.1 e5] at this
      have := mul_left_cancel₀ hm0 this
      exact hi' (by linarith)
  · exact hSpos.ne' e5

/-- Two independent linear conditions cut the number of rows by the square of the modulus. -/
lemma card_two_conditions {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (u v : Fin n → F) (c c' : F) (h h' : Fin n) (hD : u h * v h' - u h' * v h ≠ 0) :
    (Finset.univ.filter fun x : Fin n → F => ∑ i, x i * u i = c ∧ ∑ i, x i * v i = c').card *
      Fintype.card F ^ 2 ≤ Fintype.card (Fin n → F) := by
  have hne : h ≠ h' := by rintro rfl; exact hD (by ring)
  set S := Finset.univ.filter fun x : Fin n → F => ∑ i, x i * u i = c ∧ ∑ i, x i * v i = c'
  let f : (Fin n → F) × (F × F) → (Fin n → F) :=
    fun a => a.1 + Pi.single h a.2.1 + Pi.single h' a.2.2
  have hf : ∀ (a : (Fin n → F) × (F × F)) (w : Fin n → F),
      ∑ i, f a i * w i = ∑ i, a.1 i * w i + a.2.1 * w h + a.2.2 * w h' := by
    intro a w
    simp [f, add_mul, Finset.sum_add_distrib, Pi.single_apply]
  have hcard : (S ×ˢ (Finset.univ : Finset (F × F))).card = S.card * Fintype.card F ^ 2 := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, sq]
  rw [← hcard, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  rintro ⟨x, r, s⟩ hx ⟨y, r', s'⟩ hy hxy
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, S, Finset.mem_filter,
    Finset.mem_univ, true_and] at hx hy
  have h1 := hf (x, r, s) u; have h2 := hf (y, r', s') u
  have h3 := hf (x, r, s) v; have h4 := hf (y, r', s') v
  rw [hxy] at h1 h3
  simp only [hx.1.1, hx.1.2, hy.1.1, hy.1.2] at h1 h2 h3 h4
  have e1 : (r - r') * u h + (s - s') * u h' = 0 := by linear_combination h2 - h1
  have e2 : (r - r') * v h + (s - s') * v h' = 0 := by linear_combination h4 - h3
  have hr : r = r' := by
    have : (r - r') * (u h * v h' - u h' * v h) = 0 := by linear_combination v h' * e1 - u h' * e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hD)
  have hs : s = s' := by
    have : (s - s') * (u h * v h' - u h' * v h) = 0 := by linear_combination u h * e2 - v h * e1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hD)
  subst hr hs
  have : x = y := by simpa [f] using hxy
  rw [this]

/-- The uniform product measure on the coefficient space. -/
noncomputable def rowMeasure : Measure Rows :=
  Measure.infinitePi fun i : ℕ => ProbabilityTheory.uniformOn (Set.univ : Set (Fin i → ZMod (M i)))

instance : IsProbabilityMeasure rowMeasure := by unfold rowMeasure; infer_instance

/-- The rows at position `i` for which the shifted digits of the three primes agree. -/
def rowEvent (p₁ p₂ p₃ i : ℕ) : Set (Fin i → ZMod (M i)) :=
  {x | ∑ h, x h * ((b h p₂ : ZMod (M i)) - b h p₁) = (b i p₁ : ZMod (M i)) - b i p₂ ∧
    ∑ h, x h * ((b h p₃ : ZMod (M i)) - b h p₁) = (b i p₁ : ZMod (M i)) - b i p₃}

lemma row_of_dig {θ : Rows} {i p r : ℕ} (h : dig θ i r = dig θ i p) :
    ∑ j, θ i j * ((b j r : ZMod (M i)) - b j p) = (b i p : ZMod (M i)) - b i r := by
  have h1 := ZMod.val_injective _ h
  simp only [mul_sub, Finset.sum_sub_distrib]
  linear_combination h1

lemma rowEvent_le {p₁ p₂ p₃ i h h' : ℕ} (hh : h < i) (hh' : h' < i)
    (hD : ¬ (M i : ℤ) ∣ ((b h p₂ : ℤ) - b h p₁) * ((b h' p₃ : ℤ) - b h' p₁) -
      ((b h' p₂ : ℤ) - b h' p₁) * ((b h p₃ : ℤ) - b h p₁)) :
    ProbabilityTheory.uniformOn Set.univ (rowEvent p₁ p₂ p₃ i) ≤
      ENNReal.ofReal (1 / (M i : ℝ) ^ 2) := by
  classical
  have hM : (0 : ℝ) < M i := by exact_mod_cast M_pos i
  have hD' : ((b h p₂ : ZMod (M i)) - b h p₁) * ((b h' p₃ : ZMod (M i)) - b h' p₁) -
      ((b h' p₂ : ZMod (M i)) - b h' p₁) * ((b h p₃ : ZMod (M i)) - b h p₁) ≠ 0 := by
    intro h0
    apply hD
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact h0
  have hc := card_two_conditions (fun j : Fin i => (b j p₂ : ZMod (M i)) - b j p₁)
    (fun j : Fin i => (b j p₃ : ZMod (M i)) - b j p₁) ((b i p₁ : ZMod (M i)) - b i p₂)
    ((b i p₁ : ZMod (M i)) - b i p₃) ⟨h, hh⟩ ⟨h', hh'⟩ hD'
  rw [ZMod.card] at hc
  set S := Finset.univ.filter fun x : Fin i → ZMod (M i) =>
    ∑ j, x j * ((b j p₂ : ZMod (M i)) - b j p₁) = (b i p₁ : ZMod (M i)) - b i p₂ ∧
    ∑ j, x j * ((b j p₃ : ZMod (M i)) - b j p₁) = (b i p₁ : ZMod (M i)) - b i p₃ with hS
  have hSe : rowEvent p₁ p₂ p₃ i = (S : Set (Fin i → ZMod (M i))) := by
    ext x; simp [rowEvent, hS]
  have hN : (0 : ℝ) < Fintype.card (Fin i → ZMod (M i)) := by exact_mod_cast Fintype.card_pos
  rw [hSe, ProbabilityTheory.uniformOn_univ, Measure.count_apply_finset,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hN]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_div_iff₀ hN (by positivity), one_mul]
  exact_mod_cast hc

/-- The event that the shifted digits of three primes agree on the positions in `[s,k)`. -/
def highEvent (s k p₁ p₂ p₃ : ℕ) : Set Rows :=
  {θ | ∀ i ∈ Finset.Ico s k, dig θ i p₂ = dig θ i p₁ ∧ dig θ i p₃ = dig θ i p₁}

lemma b_sub_abs (i p r : ℕ) : |(b i p : ℤ) - b i r| ≤ q i := by
  have := b_lt i p; have := b_lt i r
  rw [abs_le]; constructor <;> omega

lemma highEvent_le {t s k p₁ p₂ p₃ : ℕ} (hts : t ≤ s) (hsk : s ≤ k)
    (hs₂ : ∑ i ∈ Finset.range t, b i p₂ ^ 2 = ∑ i ∈ Finset.range t, b i p₁ ^ 2)
    (hs₃ : ∑ i ∈ Finset.range t, b i p₃ ^ 2 = ∑ i ∈ Finset.range t, b i p₁ ^ 2)
    (h1 : ∃ i < t, b i p₂ ≠ b i p₁) (h2 : ∃ i < t, b i p₃ ≠ b i p₁)
    (h3 : ∃ i < t, b i p₃ ≠ b i p₂) :
    rowMeasure (highEvent s k p₁ p₂ p₃) ≤
      ENNReal.ofReal (2 ^ (4 * k + 6) * ((Q s : ℝ) / Q k) ^ 2) := by
  classical
  obtain ⟨h, hh, h', hh', hD⟩ := exists_minor (t := t) (x := fun i => (b i p₁ : ℤ))
    (y := fun i => (b i p₂ : ℤ)) (z := fun i => (b i p₃ : ℤ)) (by exact_mod_cast hs₂)
    (by exact_mod_cast hs₃) (by simpa using h1) (by simpa using h2) (by simpa using h3)
  set D : ℤ := ((b h p₂ : ℤ) - b h p₁) * ((b h' p₃ : ℤ) - b h' p₁) -
      ((b h' p₂ : ℤ) - b h' p₁) * ((b h p₃ : ℤ) - b h p₁) with hDdef
  have hDle : |D| ≤ 2 ^ (2 * k + 3) := by
    have hq : ∀ j < t, (q j : ℤ) ≤ 2 ^ (k + 1) := fun j hj => by
      have : q j ≤ 2 ^ (k + 1) :=
        (q_le j).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast this
    have hb : ∀ j < t, ∀ p r : ℕ, |(b j p : ℤ) - b j r| ≤ 2 ^ (k + 1) :=
      fun j hj p r => (b_sub_abs j p r).trans (hq j hj)
    calc |D| ≤ |((b h p₂ : ℤ) - b h p₁) * ((b h' p₃ : ℤ) - b h' p₁)| +
          |((b h' p₂ : ℤ) - b h' p₁) * ((b h p₃ : ℤ) - b h p₁)| := abs_sub _ _
      _ ≤ 2 ^ (k + 1) * 2 ^ (k + 1) + 2 ^ (k + 1) * 2 ^ (k + 1) := by
          rw [abs_mul, abs_mul]
          gcongr <;> apply_rules [hb]
      _ = 2 ^ (2 * k + 3) := by ring
  set B := (Finset.Ico s k).filter fun i => (M i : ℤ) ∣ D with hB
  have hprod : ∏ i ∈ B, (M i : ℝ) ≤ 2 ^ (2 * k + 3) := by
    have hdvd : (∏ i ∈ B, (M i : ℤ)) ∣ D := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro i _ j _ hij
        exact Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes (q_prime _) (q_prime _)).2
          (q_strictMono.injective.ne (by omega)))
      · exact fun i hi => (Finset.mem_filter.1 hi).2
    have hdvd : (∏ i ∈ B, M i) ∣ D.natAbs := by
      rw [← Int.natCast_dvd]; exact_mod_cast hdvd
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 hD) hdvd
    have h2 : (D.natAbs : ℤ) ≤ 2 ^ (2 * k + 3) := by rw [Int.natCast_natAbs]; exact hDle
    have h3 : (∏ i ∈ B, M i) ≤ 2 ^ (2 * k + 3) := h1.trans (by exact_mod_cast h2)
    exact_mod_cast h3
  have hsub : highEvent s k p₁ p₂ p₃ ⊆
      Set.pi (Finset.Ico s k : Set ℕ) (rowEvent p₁ p₂ p₃) := fun θ hθ i hi =>
    ⟨row_of_dig (hθ i hi).1, row_of_dig (hθ i hi).2⟩
  have hrow : ∀ i ∈ Finset.Ico s k,
      ProbabilityTheory.uniformOn Set.univ (rowEvent p₁ p₂ p₃ i) ≤
        ENNReal.ofReal ((if (M i : ℤ) ∣ D then (M i : ℝ) ^ 2 else 1) * (1 / (q i : ℝ) ^ 2)) := by
    intro i hi
    have hi' := Finset.mem_Ico.1 hi
    have hqpos : (0 : ℝ) < q i := by exact_mod_cast (q_prime i).pos
    have hqM : (q i : ℝ) ≤ M i := by exact_mod_cast (by have := two_q_le_M i; omega : q i ≤ M i)
    split_ifs with hdiv
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
      gcongr
    · refine (rowEvent_le (h := h) (h' := h') (by omega) (by omega) hdiv).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      rw [one_mul]
      gcongr
  have hQ : ∏ i ∈ Finset.Ico s k, (q i : ℝ) = Q k / Q s := by
    have : Q s * ∏ i ∈ Finset.Ico s k, q i = Q k := Finset.prod_range_mul_prod_Ico _ hsk
    have hpos : (Q s : ℝ) ≠ 0 := by exact_mod_cast (Q_pos s).ne'
    rw [eq_div_iff hpos, mul_comm]
    exact_mod_cast this
  calc rowMeasure (highEvent s k p₁ p₂ p₃)
      ≤ rowMeasure (Set.pi (Finset.Ico s k : Set ℕ) (rowEvent p₁ p₂ p₃)) := measure_mono hsub
    _ = ∏ i ∈ Finset.Ico s k,
          ProbabilityTheory.uniformOn Set.univ (rowEvent p₁ p₂ p₃ i) :=
        Measure.infinitePi_pi _ fun i _ => (Set.toFinite _).measurableSet
    _ ≤ ∏ i ∈ Finset.Ico s k, ENNReal.ofReal
          ((if (M i : ℤ) ∣ D then (M i : ℝ) ^ 2 else 1) * (1 / (q i : ℝ) ^ 2)) :=
        Finset.prod_le_prod hrow
    _ = ENNReal.ofReal (∏ i ∈ Finset.Ico s k,
          ((if (M i : ℤ) ∣ D then (M i : ℝ) ^ 2 else 1) * (1 / (q i : ℝ) ^ 2))) :=
        (ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_pow,
          Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow, hQ]
        calc (∏ i ∈ B, (M i : ℝ)) ^ 2 * (1 / ((Q k : ℝ) / Q s) ^ 2)
            ≤ (2 ^ (2 * k + 3)) ^ 2 * (1 / ((Q k : ℝ) / Q s) ^ 2) := by gcongr
          _ = 2 ^ (4 * k + 6) * ((Q s : ℝ) / Q k) ^ 2 := by
              rw [one_div, ← inv_pow, inv_div]; ring

/-! ## Blocks of retained primes -/

/-- The exponent `√6 - 2`. -/
noncomputable def α : ℝ := √6 - 2

/-- The upper end of block `k`. -/
noncomputable def N (k : ℕ) : ℕ := ⌊(Q k : ℝ) ^ α / 2 ^ (5 * k)⌋₊

/-- The properties of the retained primes used by the deletion argument. The set `P k` holds the
primes of block `k`, and the first `t k` raw digits of these primes lie on a common sphere. -/
structure Blocks (k₀ : ℕ) (P : ℕ → Finset ℕ) (t : ℕ → ℕ) : Prop where
  prime : ∀ k ≥ k₀, ∀ p ∈ P k, p.Prime
  gt : ∀ k ≥ k₀, ∀ p ∈ P k, ∀ i < k, q i < p
  le : ∀ k ≥ k₀, ∀ p ∈ P k, p ≤ N k
  lt : ∀ l ≥ k₀, ∀ k, l < k → ∀ p ∈ P k, ∀ r ∈ P l, r < p
  sq_lt : ∀ k ≥ k₀, N k * N k < Q k
  t_le : ∀ k ≥ k₀, t k ≤ k
  lt_Q : ∀ k ≥ k₀, N k < Q (t k)
  Q_le : ∀ k ≥ k₀, Q (t k) ≤ N k * 2 ^ (k + 1)
  sphere : ∀ k ≥ k₀, ∀ p ∈ P k, ∀ r ∈ P k,
    ∑ i ∈ Finset.range (t k), b i p ^ 2 = ∑ i ∈ Finset.range (t k), b i r ^ 2
  large : ∀ k ≥ k₀, (Q k : ℝ) ^ α ≤ (P k).card * 2 ^ (8 * k)

/-- Three pairs of primes that satisfy the necessary product congruences. -/
noncomputable def triples (P : ℕ → Finset ℕ) (k l : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :=
  ((P k ×ˢ P l) ×ˢ (P k ×ˢ P l) ×ˢ (P k ×ˢ P l)).filter fun x =>
    (x.2.1.1 ≠ x.1.1 ∧ x.2.2.1 ≠ x.1.1 ∧ x.2.2.1 ≠ x.2.1.1) ∧
    x.1.1 * x.1.2 ≡ x.2.1.1 * x.2.1.2 [MOD Q l] ∧ x.1.1 * x.1.2 ≡ x.2.2.1 * x.2.2.2 [MOD Q l]

/-- The elements of block `k` deleted for the coefficients `θ`. -/
def Deleted (k₀ : ℕ) (P : ℕ → Finset ℕ) (t : ℕ → ℕ) (θ : Rows) (k p : ℕ) : Prop :=
  ∃ l ∈ Finset.Ico k₀ k, ∃ x ∈ triples P k l, x.1.1 = p ∧
    θ ∈ highEvent (max l (t k)) k x.1.1 x.2.1.1 x.2.2.1

/-- The set of surviving encoded integers. -/
def survivors (k₀ : ℕ) (P : ℕ → Finset ℕ) (t : ℕ → ℕ) (θ : Rows) : Set ℕ :=
  {a | ∃ k ≥ k₀, ∃ p ∈ P k, ¬ Deleted k₀ P t θ k p ∧ a = enc θ k p}

/-- Two primes from different blocks are recovered from their product. -/
lemma pair_unique {p r p' r' : ℕ} (hp : p.Prime) (hp' : p'.Prime) (hr' : r'.Prime)
    (h1 : r' < p) (h : p * r = p' * r') : p = p' ∧ r = r' := by
  have hd : p ∣ p' * r' := h ▸ dvd_mul_right p r
  have : p = p' := by
    rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
    · exact (Nat.prime_dvd_prime_iff_eq hp hp').1 hd
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hr').1 hd) (by omega)
  subst this
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos h⟩

namespace Blocks

variable {k₀ : ℕ} {P : ℕ → Finset ℕ} {t : ℕ → ℕ}

lemma coprime (H : Blocks k₀ P t) {k p i : ℕ} (hk : k₀ ≤ k) (hp : p ∈ P k) (hi : i < k) :
    p.Coprime (q i) := coprime_q (H.prime k hk p hp) (H.gt k hk p hp) i hi

lemma eq_of_raw (H : Blocks k₀ P t) {k p r : ℕ} (hk : k₀ ≤ k) (hp : p ∈ P k) (hr : r ∈ P k)
    (h : ∀ i < t k, b i p = b i r) : p = r :=
  Erdos158TwoRepresentations.eq_of_raw
    (fun _ hi => H.coprime hk hp (hi.trans_le (H.t_le k hk)))
    (fun _ hi => H.coprime hk hr (hi.trans_le (H.t_le k hk)))
    ((H.le k hk p hp).trans_lt (H.lt_Q k hk)) ((H.le k hk r hr).trans_lt (H.lt_Q k hk)) h

/-- The encoding is injective on each block. -/
lemma enc_inj (H : Blocks k₀ P t) {θ : Rows} {k p r : ℕ} (hk : k₀ ≤ k) (hp : p ∈ P k)
    (hr : r ∈ P k) (h : enc θ k p = enc θ k r) : p = r :=
  H.eq_of_raw hk hp hr fun i hi => by
    have := raw_sum (θ := θ) (k := k) (l := k) (p := p) (r := p) (p' := r) (r' := r) le_rfl
      (by rw [h]) i (hi.trans_le (H.t_le k hk))
    omega

lemma card_le (H : Blocks k₀ P t) {k : ℕ} (hk : k₀ ≤ k) : (P k).card ≤ N k := by
  calc (P k).card ≤ (Finset.Ioc 0 (N k)).card := Finset.card_le_card fun p hp =>
        Finset.mem_Ioc.2 ⟨(H.prime k hk p hp).pos, H.le k hk p hp⟩
    _ = N k := by simp

lemma triple_nonempty (H : Blocks k₀ P t) {k l : ℕ} (hl : k₀ ≤ l) (hlk : l < k)
    (h : (triples P k l).Nonempty) : Q l ≤ N k * N l := by
  obtain ⟨⟨⟨p, r⟩, ⟨p', r'⟩, ⟨p'', r''⟩⟩, hx⟩ := h
  simp only [triples, Finset.mem_filter, Finset.mem_product] at hx
  obtain ⟨⟨⟨hp, hr⟩, ⟨hp', hr'⟩, -⟩, ⟨hne, -, -⟩, hmod, -⟩ := hx
  by_contra hcon
  push Not at hcon
  have hk : k₀ ≤ k := hl.trans hlk.le
  have h1 : p * r < Q l := (Nat.mul_le_mul (H.le k hk p hp) (H.le l hl r hr)).trans_lt hcon
  have h2 : p' * r' < Q l := (Nat.mul_le_mul (H.le k hk p' hp') (H.le l hl r' hr')).trans_lt hcon
  have := Nat.ModEq.eq_of_lt_of_lt hmod h1 h2
  exact hne (pair_unique (H.prime k hk p hp) (H.prime k hk p' hp') (H.prime l hl r' hr')
    (H.lt l hl k hlk p hp r' hr') this).1.symm

/-- The number of triples that pass the product congruences. -/
lemma card_triples (H : Blocks k₀ P t) {k l : ℕ} (hl : k₀ ≤ l) (hlk : l < k) :
    (triples P k l).card * Q l ^ 2 ≤ 4 * (N k * N l) ^ 3 := by
  classical
  rcases (triples P k l).eq_empty_or_nonempty with h0 | h0
  · simp [h0]
  have hY := H.triple_nonempty hl hlk h0
  have hk : k₀ ≤ k := hl.trans hlk.le
  set U := N k * N l with hU
  set S := P k ×ˢ P l with hS
  let C : ℕ × ℕ → Finset (ℕ × ℕ) := fun x => S.filter fun y => x.1 * x.2 ≡ y.1 * y.2 [MOD Q l]
  have hC : ∀ x, (C x).card ≤ U / Q l + 1 := by
    intro x
    rw [← Finset.card_range (U / Q l + 1)]
    refine Finset.card_le_card_of_injOn (fun y => y.1 * y.2 / Q l) ?_ ?_
    · intro y hy
      have hy := Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).1
      exact Finset.mem_coe.2 (Finset.mem_range_succ_iff.2 (Nat.div_le_div_right
        (Nat.mul_le_mul (H.le k hk _ hy.1) (H.le l hl _ hy.2))))
    · intro y hy z hz hyz
      have hy := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
      have hz := Finset.mem_filter.1 (Finset.mem_coe.1 hz)
      have hy1 := Finset.mem_product.1 hy.1
      have hz1 := Finset.mem_product.1 hz.1
      have hm : y.1 * y.2 % Q l = z.1 * z.2 % Q l := hy.2.symm.trans hz.2
      have he : y.1 * y.2 = z.1 * z.2 := by
        rw [← Nat.div_add_mod (y.1 * y.2) (Q l), ← Nat.div_add_mod (z.1 * z.2) (Q l), hm]
        simp only at hyz
        rw [hyz]
      have := pair_unique (H.prime k hk _ hy1.1) (H.prime k hk _ hz1.1) (H.prime l hl _ hz1.2)
        (H.lt l hl k hlk _ hy1.1 _ hz1.2) he
      exact Prod.ext this.1 this.2
  have hcard : (triples P k l).card ≤ U * (U / Q l + 1) ^ 2 := by
    calc (triples P k l).card ≤ (S.sigma fun x => C x ×ˢ C x).card := by
          refine Finset.card_le_card_of_injOn (fun x => ⟨x.1, x.2⟩) ?_ ?_
          · intro x hx
            have hx := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
            have h1 := Finset.mem_product.1 hx.1
            have h2 := Finset.mem_product.1 h1.2
            exact Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨h1.1, Finset.mem_product.2
              ⟨Finset.mem_filter.2 ⟨h2.1, hx.2.2.1⟩, Finset.mem_filter.2 ⟨h2.2, hx.2.2.2⟩⟩⟩)
          · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
            simpa using h
      _ = ∑ x ∈ S, (C x).card * (C x).card := by simp [Finset.card_sigma, Finset.card_product]
      _ ≤ ∑ _x ∈ S, (U / Q l + 1) ^ 2 := Finset.sum_le_sum fun x _ => by
          rw [sq]; exact Nat.mul_le_mul (hC x) (hC x)
      _ = S.card * (U / Q l + 1) ^ 2 := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by
          rw [hS, Finset.card_product]; exact Nat.mul_le_mul (H.card_le hk) (H.card_le hl))
  have hdiv : (U / Q l + 1) * Q l ≤ 2 * U := by
    have := Nat.div_mul_le_self U (Q l)
    rw [add_mul, one_mul]; omega
  calc (triples P k l).card * Q l ^ 2 ≤ U * (U / Q l + 1) ^ 2 * Q l ^ 2 :=
        Nat.mul_le_mul_right _ hcard
    _ = U * ((U / Q l + 1) * Q l) ^ 2 := by ring
    _ ≤ U * (2 * U) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdiv 2)
    _ = 4 * U ^ 3 := by ring

/-- Two equal sums from one block come from the same unordered pair. -/
lemma same_block (H : Blocks k₀ P t) {θ : Rows} {k p r p' r' : ℕ} (hk : k₀ ≤ k) (hp : p ∈ P k)
    (hr : r ∈ P k) (hp' : p' ∈ P k) (hr' : r' ∈ P k)
    (h : enc θ k p + enc θ k r = enc θ k p' + enc θ k r') :
    (p = p' ∧ r = r') ∨ (p = r' ∧ r = p') := by
  have hm := prod_modEq le_rfl (fun _ hi => H.coprime hk hp hi) (fun _ hi => H.coprime hk hr hi)
    (fun _ hi => H.coprime hk hp' hi) (fun _ hi => H.coprime hk hr' hi) h
  have he := Nat.ModEq.eq_of_lt_of_lt hm
    ((Nat.mul_le_mul (H.le k hk p hp) (H.le k hk r hr)).trans_lt (H.sq_lt k hk))
    ((Nat.mul_le_mul (H.le k hk p' hp') (H.le k hk r' hr')).trans_lt (H.sq_lt k hk))
  have hP := H.prime k hk p hp
  have hd : p ∣ p' * r' := he ▸ dvd_mul_right p r
  rcases (Nat.Prime.dvd_mul hP).1 hd with hd | hd
  · have := (Nat.prime_dvd_prime_iff_eq hP (H.prime k hk p' hp')).1 hd
    subst this
    exact Or.inl ⟨rfl, Nat.eq_of_mul_eq_mul_left hP.pos he⟩
  · have := (Nat.prime_dvd_prime_iff_eq hP (H.prime k hk r' hr')).1 hd
    subst this
    exact Or.inr ⟨rfl, Nat.eq_of_mul_eq_mul_left hP.pos (by rw [he, mul_comm])⟩

/-- A representation with the summand from the longer block listed first. -/
lemma sorted_rep {θ : Rows} {x : ℕ × ℕ} (h1 : x.1 ∈ survivors k₀ P t θ)
    (h2 : x.2 ∈ survivors k₀ P t θ) : ∃ k l p r, k₀ ≤ l ∧ l ≤ k ∧ p ∈ P k ∧ r ∈ P l ∧
      ¬ Deleted k₀ P t θ k p ∧
      ((x.1 = enc θ k p ∧ x.2 = enc θ l r) ∨ (x.1 = enc θ l r ∧ x.2 = enc θ k p)) := by
  obtain ⟨k, hk, p, hp, hpd, e1⟩ := h1
  obtain ⟨l, hl, r, hr, hrd, e2⟩ := h2
  rcases le_total l k with h | h
  · exact ⟨k, l, p, r, hl, h, hp, hr, hpd, Or.inl ⟨e1, e2⟩⟩
  · exact ⟨l, k, r, p, hk, h, hr, hp, hrd, Or.inr ⟨e1, e2⟩⟩

/-- After the deletions every integer has at most two representations. -/
lemma survivors_two (H : Blocks k₀ P t) (θ : Rows) (n : ℕ) :
    {x : ℕ × ℕ | x.1 ∈ survivors k₀ P t θ ∧ x.2 ∈ survivors k₀ P t θ ∧ x.1 ≤ x.2 ∧
      x.1 + x.2 = n}.encard ≤ 2 := by
  by_contra hcon
  have h3 : (3 : ℕ∞) ≤ _ := (by norm_num : (3 : ℕ∞) = 2 + 1) ▸
    Order.add_one_le_of_lt (not_le.1 hcon)
  obtain ⟨s, hs, hs3⟩ := Set.exists_subset_encard_eq h3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.1 hs3
  have hx := hs (show x ∈ ({x, y, z} : Set (ℕ × ℕ)) by simp)
  have hy := hs (show y ∈ ({x, y, z} : Set (ℕ × ℕ)) by simp)
  have hz := hs (show z ∈ ({x, y, z} : Set (ℕ × ℕ)) by simp)
  obtain ⟨k, l, p, r, hl, hlk, hp, hr, hpd, ex⟩ := sorted_rep hx.1 hx.2.1
  obtain ⟨k', l', p', r', -, hlk', hp', hr', -, ey⟩ := sorted_rep hy.1 hy.2.1
  obtain ⟨k'', l'', p'', r'', -, hlk'', hp'', hr'', -, ez⟩ := sorted_rep hz.1 hz.2.1
  have sx := hx.2.2.2; have sy := hy.2.2.2; have sz := hz.2.2.2
  have ox := hx.2.2.1; have oy := hy.2.2.1; have oz := hz.2.2.1
  have e1 : enc θ k p + enc θ l r = enc θ k' p' + enc θ l' r' := by omega
  have e2 : enc θ k p + enc θ l r = enc θ k'' p'' + enc θ l'' r'' := by omega
  obtain ⟨rfl, rfl⟩ := lengths_eq hlk hlk' e1
  obtain ⟨rfl, rfl⟩ := lengths_eq hlk hlk'' e2
  have hk : k₀ ≤ k := hl.trans hlk
  -- representations with the same unordered pair of values coincide
  have key : ∀ u v : ℕ × ℕ, u.1 ≤ u.2 → v.1 ≤ v.2 → u.1 + u.2 = v.1 + v.2 →
      (u.1 = v.1 ∨ u.1 = v.2) → u = v := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h1 h2 h3 h4
    simp only at h1 h2 h3 h4
    ext <;> simp only <;> omega
  rcases hlk.eq_or_lt with rfl | hlt
  · refine hxy (key x y ox oy (by omega) ?_)
    rcases H.same_block hk hp hr hp' hr' e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · have ne : ∀ u v : ℕ × ℕ, ∀ p r p' r', u ≠ v → u.1 ≤ u.2 → v.1 ≤ v.2 →
        u.1 + u.2 = v.1 + v.2 →
        ((u.1 = enc θ k p ∧ u.2 = enc θ l r) ∨ (u.1 = enc θ l r ∧ u.2 = enc θ k p)) →
        ((v.1 = enc θ k p' ∧ v.2 = enc θ l r') ∨ (v.1 = enc θ l r' ∧ v.2 = enc θ k p')) →
        p' ≠ p := by
      rintro u v p r p' r' huv h1 h2 h3 h4 h5 rfl
      exact huv (key u v h1 h2 h3 (by omega))
    have n1 := ne x y p r p' r' hxy ox oy (by omega) ex ey
    have n2 := ne x z p r p'' r'' hxz ox oz (by omega) ex ez
    have n3 := ne y z p' r' p'' r'' hyz oy oz (by omega) ey ez
    have m : ∀ p' r', p' ∈ P k → r' ∈ P l → enc θ k p + enc θ l r = enc θ k p' + enc θ l r' →
        p * r ≡ p' * r' [MOD Q l] := fun p' r' hp' hr' e =>
      prod_modEq hlk (fun _ hi => H.coprime hk hp (hi.trans_le hlk))
        (fun _ hi => H.coprime hl hr hi) (fun _ hi => H.coprime hk hp' (hi.trans_le hlk))
        (fun _ hi => H.coprime hl hr' hi) e
    refine hpd ⟨l, Finset.mem_Ico.2 ⟨hl, hlt⟩, ((p, r), (p', r'), (p'', r'')), ?_, rfl, ?_⟩
    · simp only [triples, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hp, hr⟩, ⟨hp', hr'⟩, ⟨hp'', hr''⟩⟩, ⟨n1, n2, n3⟩, m _ _ hp' hr' e1,
        m _ _ hp'' hr'' e2⟩
    · intro i hi
      have hi := Finset.mem_Ico.1 hi
      have hli : l ≤ i := (le_max_left _ _).trans hi.1
      exact ⟨(high_dig e1 i hi.2 hli).symm, (high_dig e2 i hi.2 hli).symm⟩

/-- The probability of the high coincidences for a triple. -/
lemma triple_prob (H : Blocks k₀ P t) {k l : ℕ} (hk : k₀ ≤ k) (hlk : l < k)
    {x : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)} (hx : x ∈ triples P k l) :
    rowMeasure (highEvent (max l (t k)) k x.1.1 x.2.1.1 x.2.2.1) ≤
      ENNReal.ofReal (2 ^ (4 * k + 6) * ((Q (max l (t k)) : ℝ) / Q k) ^ 2) := by
  simp only [triples, Finset.mem_filter, Finset.mem_product] at hx
  obtain ⟨⟨⟨hp, -⟩, ⟨hp', -⟩, ⟨hp'', -⟩⟩, ⟨n1, n2, n3⟩, -⟩ := hx
  have key : ∀ p ∈ P k, ∀ r ∈ P k, p ≠ r → ∃ i < t k, b i p ≠ b i r := by
    intro p hp r hr hne
    by_contra hcon
    push Not at hcon
    exact hne (H.eq_of_raw hk hp hr hcon)
  exact highEvent_le (le_max_right _ _) (max_le hlk.le (H.t_le k hk))
    (H.sphere k hk _ hp' _ hp) (H.sphere k hk _ hp'' _ hp) (key _ hp' _ hp n1)
    (key _ hp'' _ hp n2) (key _ hp'' _ hp' n3)

end Blocks

/-! ## Exponent estimates -/

lemma alpha_quad : α ^ 2 + 4 * α = 2 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  unfold α; nlinarith

lemma alpha_gt : 0.4 < α := by
  have : (2.4 : ℝ) < √6 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold α; linarith

lemma alpha_lt : α < 0.45 := by
  have : √6 < (2.45 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold α; linarith

lemma one_le_Q (k : ℕ) : (1 : ℝ) ≤ Q k := by exact_mod_cast Q_pos k

lemma N_le (k : ℕ) : (N k : ℝ) ≤ (Q k : ℝ) ^ α / 2 ^ (5 * k) :=
  Nat.floor_le (by positivity)

/-- The critical exponent estimate used when the shorter block is long. -/
lemma critical {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h : y ≤ x ^ α * y ^ α) :
    (x ^ α) ^ 2 * (y ^ α) ^ 3 ≤ x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have ha := alpha_gt
  have ha' := alpha_lt
  have h1 : y ^ (1 - α) ≤ x ^ α := by
    rw [Real.rpow_sub hy0, Real.rpow_one, div_le_iff₀ (by positivity)]
    exact h
  have h2 : (y ^ (1 - α)) ^ (3 * α / (1 - α)) ≤ (x ^ α) ^ (3 * α / (1 - α)) :=
    Real.rpow_le_rpow (by positivity) h1 (div_nonneg (by linarith) (by linarith))
  rw [← Real.rpow_mul hy0.le, ← Real.rpow_mul hx0.le,
    show (1 - α) * (3 * α / (1 - α)) = 3 * α by field_simp [show 1 - α ≠ 0 by linarith],
    show α * (3 * α / (1 - α)) = 2 - 2 * α by
      rw [mul_div_assoc', div_eq_iff (by linarith)]; linarith [alpha_quad]] at h2
  calc (x ^ α) ^ 2 * (y ^ α) ^ 3 = x ^ (2 * α) * y ^ (3 * α) := by
        rw [← Real.rpow_natCast (x ^ α), ← Real.rpow_natCast (y ^ α), ← Real.rpow_mul hx0.le,
          ← Real.rpow_mul hy0.le]; push_cast; ring_nf
    _ ≤ x ^ (2 * α) * x ^ (2 - 2 * α) := by gcongr
    _ = x ^ 2 := by rw [← Real.rpow_add hx0, ← Real.rpow_natCast]; push_cast; ring_nf

lemma subcritical {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (x ^ α) ^ 4 * (y ^ α) ^ 3 ≤ x ^ 2 * y ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have ha' := alpha_lt
  have h1 : (x ^ α) ^ 4 ≤ x ^ 2 := by
    rw [← Real.rpow_natCast (x ^ α), ← Real.rpow_mul hx0.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)
  have h2 : (y ^ α) ^ 3 ≤ y ^ 2 := by
    rw [← Real.rpow_natCast (y ^ α), ← Real.rpow_mul hy0.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hy (by push_cast; linarith)
  gcongr

namespace Blocks

variable {k₀ : ℕ} {P : ℕ → Finset ℕ} {t : ℕ → ℕ}

/-- The expected number of triples for one pair of lengths, relative to the block size. -/
lemma term_le (H : Blocks k₀ P t) {k l : ℕ} (hl : k₀ ≤ l) (hlk : l < k) :
    ((triples P k l).card : ℝ) * (2 ^ (4 * k + 6) * ((Q (max l (t k)) : ℝ) / Q k) ^ 2) ≤
      2 ^ 8 * (P k).card / 8 ^ k := by
  rcases (triples P k l).eq_empty_or_nonempty with h0 | h0
  · rw [h0]; simp only [Finset.card_empty, Nat.cast_zero, zero_mul]; positivity
  have hk : k₀ ≤ k := hl.trans hlk.le
  have hY : (Q l : ℝ) ≤ N k * N l := by exact_mod_cast H.triple_nonempty hl hlk h0
  have hc : ((triples P k l).card : ℝ) * (Q l : ℝ) ^ 2 ≤ 4 * ((N k : ℝ) * N l) ^ 3 := by
    exact_mod_cast H.card_triples hl hlk
  have hd := H.large k hk
  have hu := N_le k
  have hv : (N l : ℝ) ≤ (Q l : ℝ) ^ α := (N_le l).trans
    (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))
  have hx := one_le_Q k
  have hy := one_le_Q l
  have hz : Q (max l (t k)) = Q l ∨ (Q (max l (t k)) : ℝ) ≤ N k * 2 ^ (k + 1) := by
    rcases le_total l (t k) with h | h
    · right; rw [max_eq_right h]; exact_mod_cast H.Q_le k hk
    · left; rw [max_eq_left h]
  set c : ℝ := ((triples P k l).card : ℝ)
  set d : ℝ := ((P k).card : ℝ)
  set x : ℝ := (Q k : ℝ)
  set y : ℝ := (Q l : ℝ)
  set u : ℝ := (N k : ℝ)
  set v : ℝ := (N l : ℝ)
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hu0 : 0 ≤ u := Nat.cast_nonneg _
  have hv0 : 0 ≤ v := Nat.cast_nonneg _
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  set X : ℝ := x ^ α
  set Y : ℝ := y ^ α
  have hX : 0 < X := Real.rpow_pos_of_pos hx0 _
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hy0 _
  set e : ℝ := 2 ^ k with he
  have he1 : 1 ≤ e := one_le_pow₀ (by norm_num)
  have he2 : 2 ≤ e := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have p5 : (2 : ℝ) ^ (5 * k) = e ^ 5 := by rw [he, ← pow_mul, mul_comm]
  have p8 : (2 : ℝ) ^ (8 * k) = e ^ 8 := by rw [he, ← pow_mul, mul_comm]
  have p4 : (2 : ℝ) ^ (4 * k + 6) = 64 * e ^ 4 := by rw [he, ← pow_mul, pow_add]; ring
  have p1 : (2 : ℝ) ^ (k + 1) = 2 * e := by rw [he]; ring
  have p3 : (8 : ℝ) ^ k = e ^ 3 := by
    rw [he, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [p5] at hu
  rw [p8] at hd
  rw [p1] at hz
  rw [p4, p3]
  have huX : u ≤ X := hu.trans (div_le_self hX.le (one_le_pow₀ he1))
  have hu3 : u ^ 3 ≤ X * d / e ^ 7 * X := by
    calc u ^ 3 ≤ (X / e ^ 5) ^ 3 := by gcongr
      _ = X / e ^ 15 * X * X := by field_simp
      _ ≤ d * e ^ 8 / e ^ 15 * X * X := by gcongr
      _ = _ := by field_simp
  have hu5 : u ^ 5 ≤ X ^ 4 * d / e ^ 17 := by
    calc u ^ 5 ≤ (X / e ^ 5) ^ 5 := by gcongr
      _ = X ^ 4 * X / e ^ 25 := by field_simp
      _ ≤ X ^ 4 * (d * e ^ 8) / e ^ 25 := by gcongr
      _ = _ := by field_simp
  have hv3 : v ^ 3 ≤ Y ^ 3 := by gcongr
  rw [div_pow]
  rcases hz with hz | hz
  · rw [hz]
    have hcrit : X ^ 2 * Y ^ 3 ≤ x ^ 2 := critical hx hy (hY.trans (by gcongr))
    calc c * (64 * e ^ 4 * (y ^ 2 / x ^ 2)) = 64 * e ^ 4 / x ^ 2 * (c * y ^ 2) := by ring
      _ ≤ 64 * e ^ 4 / x ^ 2 * (4 * (u * v) ^ 3) := by gcongr
      _ = 256 * e ^ 4 / x ^ 2 * (u ^ 3 * v ^ 3) := by ring
      _ ≤ 256 * e ^ 4 / x ^ 2 * ((X * d / e ^ 7 * X) * Y ^ 3) := by gcongr
      _ = 256 * d / (e ^ 3 * x ^ 2) * (X ^ 2 * Y ^ 3) := by field_simp
      _ ≤ 256 * d / (e ^ 3 * x ^ 2) * x ^ 2 := by gcongr
      _ = 2 ^ 8 * d / e ^ 3 := by field_simp; ring
  · have hsub : X ^ 4 * Y ^ 3 ≤ x ^ 2 * y ^ 2 := subcritical hx hy
    have hz0 : (0 : ℝ) ≤ Q (max l (t k)) := Nat.cast_nonneg _
    have hcy : c ≤ 4 * (u * v) ^ 3 / y ^ 2 := by rwa [le_div_iff₀ (by positivity)]
    calc c * (64 * e ^ 4 * ((Q (max l (t k)) : ℝ) ^ 2 / x ^ 2))
        ≤ 4 * (u * v) ^ 3 / y ^ 2 * (64 * e ^ 4 * ((u * (2 * e)) ^ 2 / x ^ 2)) := by gcongr
      _ = 1024 * e ^ 6 / (x ^ 2 * y ^ 2) * (u ^ 5 * v ^ 3) := by field_simp; ring
      _ ≤ 1024 * e ^ 6 / (x ^ 2 * y ^ 2) * ((X ^ 4 * d / e ^ 17) * Y ^ 3) := by gcongr
      _ = 1024 * d / (e ^ 11 * (x ^ 2 * y ^ 2)) * (X ^ 4 * Y ^ 3) := by field_simp
      _ ≤ 1024 * d / (e ^ 11 * (x ^ 2 * y ^ 2)) * (x ^ 2 * y ^ 2) := by gcongr
      _ = 2 ^ 8 * d / e ^ 3 * (4 / e ^ 8) := by field_simp; ring
      _ ≤ 2 ^ 8 * d / e ^ 3 * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          calc (4 : ℝ) ≤ 2 ^ 8 := by norm_num
            _ ≤ e ^ 8 := by gcongr
      _ = _ := mul_one _

end Blocks

/-! ## The choice of coefficients -/

lemma measurableSet_highEvent (s k p₁ p₂ p₃ : ℕ) :
    MeasurableSet (highEvent s k p₁ p₂ p₃) := by
  have : highEvent s k p₁ p₂ p₃ = ⋂ i ∈ Finset.Ico s k,
      {θ : Rows | dig θ i p₂ = dig θ i p₁ ∧ dig θ i p₃ = dig θ i p₁} := by
    ext θ; simp [highEvent]
  rw [this]
  refine Finset.measurableSet_biInter _ fun i _ => ?_
  let f : (Fin i → ZMod (M i)) → ℕ → ℕ := fun x p =>
    ((b i p : ZMod (M i)) + ∑ h : Fin i, x h * (b h p : ZMod (M i))).val
  exact (measurable_pi_apply (X := fun i : ℕ => Fin i → ZMod (M i)) i)
    (Set.toFinite {x | f x p₂ = f x p₁ ∧ f x p₃ = f x p₁}).measurableSet

namespace Blocks

variable {k₀ : ℕ} {P : ℕ → Finset ℕ} {t : ℕ → ℕ}

open Classical in
/-- The elements deleted from block `k`. -/
noncomputable def deleted (k₀ : ℕ) (P : ℕ → Finset ℕ) (t : ℕ → ℕ) (θ : Rows) (k : ℕ) : Finset ℕ :=
  (P k).filter fun p => Deleted k₀ P t θ k p

open Classical in
lemma card_deleted_le (θ : Rows) (k : ℕ) : ((deleted k₀ P t θ k).card : ENNReal) ≤
    ∑ l ∈ Finset.Ico k₀ k, ∑ x ∈ triples P k l,
      (highEvent (max l (t k)) k x.1.1 x.2.1.1 x.2.2.1).indicator 1 θ := by
  have h1 : (deleted k₀ P t θ k).card ≤ ∑ l ∈ Finset.Ico k₀ k, ((triples P k l).filter fun x =>
      θ ∈ highEvent (max l (t k)) k x.1.1 x.2.1.1 x.2.2.1).card := by
    calc (deleted k₀ P t θ k).card ≤ ((Finset.Ico k₀ k).biUnion fun l =>
          ((triples P k l).filter fun x =>
            θ ∈ highEvent (max l (t k)) k x.1.1 x.2.1.1 x.2.2.1).image fun x => x.1.1).card := by
          refine Finset.card_le_card fun p hp => ?_
          obtain ⟨l, hl, x, hx, rfl, hθ⟩ := (Finset.mem_filter.1 hp).2
          exact Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_image.2
            ⟨x, Finset.mem_filter.2 ⟨hx, hθ⟩, rfl⟩⟩
      _ ≤ _ := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun l _ => Finset.card_image_le)
  calc ((deleted k₀ P t θ k).card : ENNReal) ≤ ((∑ l ∈ Finset.Ico k₀ k, ((triples P k l).filter
        fun x => θ ∈ highEvent (max l (t k)) k x.1.1 x.2.1.1 x.2.2.1).card : ℕ) : ENNReal) := by
        exact_mod_cast h1
    _ = _ := by
        push_cast
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.card_filter]
        push_cast
        exact Finset.sum_congr rfl fun x _ => by simp [Set.indicator_apply]

/-- With small probability at least half of a block is deleted. -/
lemma bad_le (H : Blocks k₀ P t) {k : ℕ} (hk : k₀ ≤ k) :
    rowMeasure {θ | (P k).card ≤ 2 * (deleted k₀ P t θ k).card} ≤
      ENNReal.ofReal (2 ^ 9 * (1 / 4) ^ k) := by
  set f : Rows → ENNReal := fun θ => ∑ l ∈ Finset.Ico k₀ k, ∑ x ∈ triples P k l,
      (highEvent (max l (t k)) k x.1.1 x.2.1.1 x.2.2.1).indicator 1 θ with hf
  have hmeas : Measurable f := Finset.measurable_sum _ fun l _ => Finset.measurable_sum _ fun x _ =>
    measurable_one.indicator (measurableSet_highEvent _ _ _ _ _)
  have hint : ∫⁻ θ, f θ ∂rowMeasure ≤ ENNReal.ofReal (2 ^ 8 * (P k).card * (1 / 4) ^ k) := by
    rw [hf, lintegral_finsetSum _ fun l _ => Finset.measurable_sum _ fun x _ =>
      measurable_one.indicator (measurableSet_highEvent _ _ _ _ _)]
    calc ∑ l ∈ Finset.Ico k₀ k, ∫⁻ θ, ∑ x ∈ triples P k l,
          (highEvent (max l (t k)) k x.1.1 x.2.1.1 x.2.2.1).indicator 1 θ ∂rowMeasure
        ≤ ∑ _l ∈ Finset.Ico k₀ k, ENNReal.ofReal (2 ^ 8 * (P k).card / 8 ^ k) := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hl := Finset.mem_Ico.1 hl
          rw [lintegral_finsetSum _ fun x _ =>
            measurable_one.indicator (measurableSet_highEvent _ _ _ _ _)]
          calc ∑ x ∈ triples P k l, ∫⁻ θ,
                (highEvent (max l (t k)) k x.1.1 x.2.1.1 x.2.2.1).indicator 1 θ ∂rowMeasure
              ≤ ∑ _x ∈ triples P k l,
                ENNReal.ofReal (2 ^ (4 * k + 6) * ((Q (max l (t k)) : ℝ) / Q k) ^ 2) := by
                refine Finset.sum_le_sum fun x hx => ?_
                rw [lintegral_indicator_one (measurableSet_highEvent _ _ _ _ _)]
                exact H.triple_prob hk hl.2 hx
            _ = ENNReal.ofReal ((triples P k l).card *
                  (2 ^ (4 * k + 6) * ((Q (max l (t k)) : ℝ) / Q k) ^ 2)) := by
                rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                  ENNReal.ofReal_natCast]
            _ ≤ _ := ENNReal.ofReal_le_ofReal (H.term_le hl.1 hl.2)
      _ = ENNReal.ofReal ((k - k₀ : ℕ) * (2 ^ 8 * (P k).card / 8 ^ k)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast, Nat.card_Ico]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : ((k - k₀ : ℕ) : ℝ) ≤ 2 ^ k := by
            exact_mod_cast (Nat.sub_le k k₀).trans Nat.lt_two_pow_self.le
          calc ((k - k₀ : ℕ) : ℝ) * (2 ^ 8 * (P k).card / 8 ^ k)
              ≤ 2 ^ k * (2 ^ 8 * (P k).card / 8 ^ k) := by gcongr
            _ = _ := by
              rw [show (8 : ℝ) ^ k = 2 ^ k * 4 ^ k by rw [← mul_pow]; norm_num, one_div, inv_pow]
              field_simp
  have hP : (0 : ℝ) < (P k).card := by
    have := H.large k hk
    have h1 : (0 : ℝ) < (Q k : ℝ) ^ α := Real.rpow_pos_of_pos (by linarith [one_le_Q k]) _
    exact pos_of_mul_pos_left (h1.trans_le this) (by positivity)
  have hmarkov := mul_meas_ge_le_lintegral (μ := rowMeasure) hmeas
    (ENNReal.ofReal ((P k).card / 2))
  have hsub : {θ | (P k).card ≤ 2 * (deleted k₀ P t θ k).card} ⊆
      {θ | ENNReal.ofReal ((P k).card / 2) ≤ f θ} := by
    intro θ hθ
    refine le_trans ?_ (card_deleted_le θ k)
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ((P k).card : ℝ) ≤ 2 * (deleted k₀ P t θ k).card := by exact_mod_cast hθ
    linarith
  refine (measure_mono hsub).trans ?_
  have h1 := hmarkov.trans hint
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hP))
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_div_of_pos (by linarith)] at h1
  refine h1.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  field_simp

/-- Some coefficients retain more than half of every sufficiently large block. -/
lemma exists_rows (H : Blocks k₀ P t) : ∃ θ : Rows, ∀ᶠ k in Filter.atTop,
    2 * (deleted k₀ P t θ k).card < (P k).card := by
  set s : ℕ → Set Rows := fun k =>
    {θ | k₀ ≤ k ∧ (P k).card ≤ 2 * (deleted k₀ P t θ k).card} with hs
  have hle : ∀ k, rowMeasure (s k) ≤ ENNReal.ofReal (2 ^ 9 * (1 / 4) ^ k) := by
    intro k
    by_cases hk : k₀ ≤ k
    · exact (measure_mono fun θ hθ => hθ.2).trans (H.bad_le hk)
    · have : s k = ∅ := by ext θ; simp [hs, hk]
      rw [this]; simp
  have hsum : Summable fun k : ℕ => (2 : ℝ) ^ 9 * (1 / 4) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hfin : ∑' k, rowMeasure (s k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  obtain ⟨θ, hθ⟩ := (ae_eventually_notMem hfin).exists
  refine ⟨θ, ?_⟩
  filter_upwards [hθ, Filter.eventually_ge_atTop k₀] with k hk hk'
  by_contra hcon
  exact hk ⟨hk', not_lt.1 hcon⟩

end Blocks

/-! ## Construction of the blocks -/

lemma rpow_Q_succ (k : ℕ) : (Q (k + 1) : ℝ) ^ α = (Q k : ℝ) ^ α * (q k : ℝ) ^ α := by
  rw [Q_succ, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

/-- The increment of a power of `Q`, bounded below by powers of `ρ = 2^(2/5)`. -/
lemma rpow_q_ge (k : ℕ) : ((2 : ℝ) ^ (0.4 : ℝ)) ^ (k + 1) ≤ (q k : ℝ) ^ α := by
  have h : (2 : ℝ) ^ (k + 1) ≤ q k := by exact_mod_cast (lt_q k).le
  calc ((2 : ℝ) ^ (0.4 : ℝ)) ^ (k + 1) = ((2 : ℝ) ^ (k + 1)) ^ (0.4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ ((2 : ℝ) ^ (k + 1)) ^ α :=
        Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) alpha_gt.le
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h (by linarith [alpha_gt])

lemma rpow_q_le (k : ℕ) : (q k : ℝ) ^ α ≤ 2 ^ (k + 2) := by
  have h : (q k : ℝ) ≤ 2 ^ (k + 2) := by exact_mod_cast q_le k
  have h1 : (1 : ℝ) ≤ q k := by exact_mod_cast (q_prime k).pos
  calc (q k : ℝ) ^ α ≤ (q k : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by linarith [alpha_lt])
    _ ≤ _ := by rwa [Real.rpow_one]

lemma rpow_Q_ge {k : ℕ} (hk : 50 ≤ k) : (2 : ℝ) ^ (10 * k) ≤ (Q k : ℝ) ^ α := by
  have h : (2 : ℝ) ^ (k * k) ≤ (Q k : ℝ) ^ 2 := by exact_mod_cast two_pow_le_Q k
  have ha := alpha_gt
  have hk' : (50 : ℝ) ≤ k := by exact_mod_cast hk
  calc (2 : ℝ) ^ (10 * k) = (2 : ℝ) ^ ((10 * k : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ (((k * k : ℕ) : ℝ) * (α / 2)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left ha.le (show (0 : ℝ) ≤ k * k by positivity)]
    _ = ((2 : ℝ) ^ (k * k)) ^ (α / 2) := by
        rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ ((Q k : ℝ) ^ 2) ^ (α / 2) := Real.rpow_le_rpow (by positivity) h (by linarith)
    _ = (Q k : ℝ) ^ α := by
        rw [← Real.rpow_natCast (Q k : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; push_cast; ring

lemma rho_pow_13 : (32 : ℝ) ≤ ((2 : ℝ) ^ (0.4 : ℝ)) ^ 13 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  calc (32 : ℝ) = 2 ^ (5 : ℝ) := by norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

lemma one_le_rho : (1 : ℝ) < (2 : ℝ) ^ (0.4 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)

lemma N_succ {k : ℕ} (hk : 12 ≤ k) : N k ≤ N (k + 1) := by
  refine Nat.floor_le_floor ?_
  rw [rpow_Q_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (32 : ℝ) ≤ (q k : ℝ) ^ α := rho_pow_13.trans
    ((pow_le_pow_right₀ one_le_rho.le (by omega)).trans (rpow_q_ge k))
  have h2 : (0 : ℝ) ≤ (Q k : ℝ) ^ α := by positivity
  calc (Q k : ℝ) ^ α * 2 ^ (5 * (k + 1)) = (Q k : ℝ) ^ α * 32 * 2 ^ (5 * k) := by
        rw [mul_add, pow_add]; ring
    _ ≤ _ := by gcongr

lemma N_mono {l k : ℕ} (hl : 12 ≤ l) (h : l ≤ k) : N l ≤ N k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact ih.trans (N_succ (hl.trans hk))

lemma N_ge {k : ℕ} (hk : 50 ≤ k) : (2 : ℝ) ^ (5 * k) - 1 ≤ N k := by
  have h := rpow_Q_ge hk
  have h1 : (2 : ℝ) ^ (5 * k) ≤ (Q k : ℝ) ^ α / 2 ^ (5 * k) := by
    rw [le_div_iff₀ (by positivity), ← pow_add]
    convert h using 2; ring
  have := Nat.sub_one_lt_floor ((Q k : ℝ) ^ α / 2 ^ (5 * k))
  unfold N; linarith

lemma two_pow_le_N {k : ℕ} (hk : 50 ≤ k) : 2 ^ (k + 2) ≤ N k := by
  have h := N_ge hk
  have h2 : (2 : ℝ) ^ (k + 2) + 1 ≤ 2 ^ (5 * k) := by
    have h3 : (2 : ℝ) ^ (k + 2) + 1 ≤ 2 ^ (k + 3) := by
      have : (1 : ℝ) ≤ 2 ^ (k + 2) := one_le_pow₀ (by norm_num)
      rw [show k + 3 = k + 2 + 1 by ring, pow_succ (2 : ℝ) (k + 2)]; linarith
    exact h3.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have : (2 : ℝ) ^ (k + 2) ≤ N k := by linarith
  exact_mod_cast this

lemma N_sq_lt {k : ℕ} (hk : 1 ≤ k) : N k * N k < Q k := by
  have h := N_le k
  have h1 := one_le_Q k
  have h2 : ((Q k : ℝ) ^ α) ^ 2 ≤ Q k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    calc (Q k : ℝ) ^ (α * (2 : ℕ)) ≤ (Q k : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith [alpha_lt])
      _ = _ := Real.rpow_one _
  have h3 : (1 : ℝ) < 2 ^ (5 * k) := one_lt_pow₀ (by norm_num) (by omega)
  have hpos : 0 < (Q k : ℝ) ^ α := Real.rpow_pos_of_pos (by linarith) _
  have h4 : (N k : ℝ) < (Q k : ℝ) ^ α := h.trans_lt (div_lt_self hpos h3)
  have : (N k : ℝ) * N k < Q k := by
    calc (N k : ℝ) * N k < (Q k : ℝ) ^ α * (Q k : ℝ) ^ α :=
          mul_lt_mul'' h4 h4 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ ≤ _ := by rw [← sq]; exact h2
  exact_mod_cast this

/-- The length of the prefix that determines the primes of a block. -/
lemma exists_prefix {k : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N k) :
    ∃ t ≤ k, N k < Q t ∧ Q t ≤ N k * 2 ^ (k + 1) := by
  classical
  have hex : ∃ t, N k < Q t := ⟨k, (Nat.le_mul_of_pos_left _ hN).trans_lt (N_sq_lt hk)⟩
  have htk : Nat.find hex ≤ k :=
    Nat.find_min' hex ((Nat.le_mul_of_pos_left _ hN).trans_lt (N_sq_lt hk))
  refine ⟨Nat.find hex, htk, Nat.find_spec hex, ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, Nat.find hex = s + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have := Nat.find_spec hex
    rw [h0] at this
    simp [Q] at this; omega
  have hmin := Nat.find_min hex (show s < Nat.find hex by omega)
  rw [hs, Q_succ]
  exact Nat.mul_le_mul (not_lt.1 hmin)
    ((q_le s).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

lemma sphere_lt (t p : ℕ) : ∑ i ∈ Finset.range t, b i p ^ 2 < 4 ^ (t + 2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have h1 : b t p ^ 2 ≤ 4 ^ (t + 2) := by
      calc b t p ^ 2 ≤ (2 ^ (t + 2)) ^ 2 :=
            Nat.pow_le_pow_left ((b_lt t p).le.trans (q_le t)) 2
        _ = 4 ^ (t + 2) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h2 : 4 ^ (t + 1 + 2) = 4 * 4 ^ (t + 2) := by ring
    omega

/-- Many primes in `(N (k-1), N k]`, from the Chebyshev lower bound for `π`. -/
lemma card_primes_ge {k : ℕ} (hk : 51 ≤ k)
    (hgrow : 256 * ((k : ℝ) * (k + 2)) ≤ ((2 : ℝ) ^ (0.4 : ℝ)) ^ k) :
    (Q k : ℝ) ^ α / 2 ^ (5 * k) / (8 * (k * (k + 2))) ≤
      (((Finset.Ioc (N (k - 1)) (N k)).filter Nat.Prime).card : ℝ) := by
  set R : ℝ := (Q k : ℝ) ^ α / 2 ^ (5 * k) with hR
  set n := N k with hn
  have hk0 : (51 : ℝ) ≤ k := by exact_mod_cast hk
  set e : ℝ := 2 ^ k with he
  have hke : (k : ℝ) ≤ e := by rw [he]; exact_mod_cast Nat.lt_two_pow_self.le
  have he1 : (51 : ℝ) ≤ e := hk0.trans hke
  have hn1 : e ^ 5 - 1 ≤ n := by
    have := N_ge (show 50 ≤ k by omega)
    rwa [mul_comm, pow_mul] at this
  have he5 : 100 * e ^ 2 ≤ e ^ 5 := by
    have : (100 : ℝ) ≤ e ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) he1 3]
    calc 100 * e ^ 2 ≤ e ^ 3 * e ^ 2 := by gcongr
      _ = e ^ 5 := by ring
  have hn2 : 1 < n := by
    have : (1 : ℝ) < n := by nlinarith
    exact_mod_cast this
  have hRn : R / 2 ≤ n := by
    have h1 := Nat.sub_one_lt_floor R
    have h2 : R - 1 < n := h1
    have h3 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  -- the logarithm of `n`
  have hnQ : n + 1 ≤ Q k := (Nat.le_mul_of_pos_left _ (by omega)).trans_lt (N_sq_lt (by omega))
  have hlogQ : Real.log (n + 1) ≤ k * (k + 2) := by
    have h1 : (n : ℝ) + 1 ≤ 2 ^ (k * (k + 2)) := by
      exact_mod_cast hnQ.trans (Q_le_two_pow k)
    calc Real.log (n + 1) ≤ Real.log (2 ^ (k * (k + 2))) := Real.log_le_log (by positivity) h1
      _ = (k * (k + 2)) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      _ ≤ (k * (k + 2)) * 1 := by gcongr; linarith [Real.log_two_lt_d9]
      _ = _ := mul_one _
  have hlogn0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hlogn : Real.log n ≤ k * (k + 2) := (Real.log_le_log (by positivity) (by linarith)).trans hlogQ
  have hpi : (n : ℝ) / (2 * (k * (k + 2))) ≤ Nat.primeCounting n := by
    refine le_trans ?_ (Chebyshev.pi_ge n)
    have h1 : (n : ℝ) / 2 ≤ n * Real.log 2 - Real.log (n + 1) := by
      have h2 : (k : ℝ) * (k + 2) ≤ 4 * e ^ 2 := by nlinarith
      have h3 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h4 : (n : ℝ) * 0.69 ≤ n * Real.log 2 := by gcongr
      nlinarith
    calc (n : ℝ) / (2 * (k * (k + 2))) = n / 2 / (k * (k + 2)) := by rw [div_div]
      _ ≤ n / 2 / Real.log n := by gcongr
      _ ≤ _ := by gcongr
  -- the shorter blocks are negligible
  have hprev : (N (k - 1) : ℝ) ≤ R / (8 * (k * (k + 2))) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h1 := N_le j
    have h2 := rpow_q_ge j
    rw [Nat.add_sub_cancel]
    refine h1.trans ?_
    rw [hR, rpow_Q_succ, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (0 : ℝ) ≤ (Q j : ℝ) ^ α := by positivity
    have h4 := hgrow.trans h2
    calc (Q j : ℝ) ^ α * (2 ^ (5 * (j + 1)) * (8 * (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 2))))
        = (Q j : ℝ) ^ α * (256 * (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 2))) * 2 ^ (5 * j) := by
          rw [mul_add 5, pow_add]; ring
      _ ≤ _ := by gcongr
  have hcount : (Nat.primeCounting n : ℝ) ≤
      (((Finset.Ioc (N (k - 1)) n).filter Nat.Prime).card : ℝ) + N (k - 1) := by
    have : Nat.primeCounting n ≤ ((Finset.Ioc (N (k - 1)) n).filter Nat.Prime).card + N (k - 1) := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      calc ((Finset.range (n + 1)).filter Nat.Prime).card
          ≤ (((Finset.Ioc (N (k - 1)) n).filter Nat.Prime) ∪ Finset.Ioc 0 (N (k - 1))).card := by
            refine Finset.card_le_card fun p hp => ?_
            simp only [Finset.mem_filter, Finset.mem_range] at hp
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
            have := hp.2.pos
            by_cases h : p ≤ N (k - 1)
            · exact Or.inr ⟨this, h⟩
            · exact Or.inl ⟨⟨by omega, by omega⟩, hp.2⟩
        _ ≤ _ := (Finset.card_union_le _ _).trans (by simp)
    exact_mod_cast this
  have h5 : R / (4 * (k * (k + 2))) ≤ (n : ℝ) / (2 * (k * (k + 2))) := by
    rw [show R / (4 * ((k : ℝ) * (k + 2))) = R / 2 / (2 * (k * (k + 2))) by
      rw [div_div R 2]; congr 1; ring]
    gcongr
  have h6 : R / (4 * ((k : ℝ) * (k + 2))) =
      R / (8 * (k * (k + 2))) + R / (8 * (k * (k + 2))) := by
    field_simp; ring
  linarith

/-- One block of retained primes. -/
lemma exists_block {k : ℕ} (hk : 51 ≤ k)
    (hgrow : 256 * ((k : ℝ) * (k + 2)) ≤ ((2 : ℝ) ^ (0.4 : ℝ)) ^ k) :
    ∃ (P : Finset ℕ) (t : ℕ), (∀ p ∈ P, p.Prime ∧ N (k - 1) < p ∧ p ≤ N k) ∧
      t ≤ k ∧ N k < Q t ∧ Q t ≤ N k * 2 ^ (k + 1) ∧
      (∀ p ∈ P, ∀ r ∈ P, ∑ i ∈ Finset.range t, b i p ^ 2 = ∑ i ∈ Finset.range t, b i r ^ 2) ∧
      (Q k : ℝ) ^ α ≤ P.card * 2 ^ (8 * k) := by
  classical
  obtain ⟨t, htk, ht1, ht2⟩ := exists_prefix (show 1 ≤ k by omega)
    ((Nat.one_le_two_pow).trans (two_pow_le_N (show 50 ≤ k by omega)))
  set S := (Finset.Ioc (N (k - 1)) (N k)).filter Nat.Prime with hS
  have hcard := card_primes_ge hk hgrow
  rw [← hS] at hcard
  obtain ⟨y, -, hy⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := S) (t := Finset.range (4 ^ (k + 2))) (f := fun p => ∑ i ∈ Finset.range t, b i p ^ 2)
    (b := (S.card : ℝ) / 4 ^ (k + 2))
    (fun p _ => Finset.mem_range.2 ((sphere_lt t p).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by omega))))
    ⟨0, Finset.mem_range.2 (by positivity)⟩
    (by rw [Finset.card_range, nsmul_eq_mul]; push_cast; rw [mul_div_cancel₀ _ (by positivity)])
  refine ⟨S.filter fun p => ∑ i ∈ Finset.range t, b i p ^ 2 = y, t, ?_, htk, ht1, ht2, ?_, ?_⟩
  · intro p hp
    have := Finset.mem_filter.1 (Finset.mem_filter.1 hp).1
    have h := Finset.mem_Ioc.1 this.1
    exact ⟨this.2, h.1, h.2⟩
  · intro p hp r hr
    rw [(Finset.mem_filter.1 hp).2, (Finset.mem_filter.1 hr).2]
  · set c : ℝ := ((S.filter fun p => ∑ i ∈ Finset.range t, b i p ^ 2 = y).card : ℝ)
    have hk0 : (51 : ℝ) ≤ k := by exact_mod_cast hk
    set X : ℝ := (Q k : ℝ) ^ α
    set e : ℝ := 2 ^ k with he
    have he0 : 0 < e := by positivity
    have hrho : ((2 : ℝ) ^ (0.4 : ℝ)) ^ k ≤ e := by
      refine pow_le_pow_left₀ (by positivity) ?_ k
      calc (2 : ℝ) ^ (0.4 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have p5 : (2 : ℝ) ^ (5 * k) = e ^ 5 := by rw [he, ← pow_mul, mul_comm]
    have p8 : (2 : ℝ) ^ (8 * k) = e ^ 8 := by rw [he, ← pow_mul, mul_comm]
    have p4 : (4 : ℝ) ^ (k + 2) = 16 * e ^ 2 := by
      rw [he, ← pow_mul, mul_comm k 2, pow_mul, pow_add]; norm_num; ring
    rw [p4] at hy
    rw [p5] at hcard
    rw [p8]
    have hkpos : 0 < (k : ℝ) * (k + 2) := by positivity
    have h1 : X / (e ^ 5 * (8 * (k * (k + 2))) * (16 * e ^ 2)) ≤ c := by
      calc X / (e ^ 5 * (8 * (k * (k + 2))) * (16 * e ^ 2))
          = X / e ^ 5 / (8 * (k * (k + 2))) / (16 * e ^ 2) := by rw [div_div, div_div]; ring_nf
        _ ≤ S.card / (16 * e ^ 2) := by gcongr
        _ ≤ c := hy
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    rw [div_le_iff₀ (by positivity)] at h1
    calc X ≤ c * (e ^ 5 * (8 * (k * (k + 2))) * (16 * e ^ 2)) := h1
      _ = c * e ^ 7 * (128 * (k * (k + 2))) := by ring
      _ ≤ c * e ^ 7 * e := by
          have : 128 * ((k : ℝ) * (k + 2)) ≤ e := by linarith
          gcongr
      _ = c * e ^ 8 := by ring

/-- Blocks with all the required properties exist from some length on. -/
lemma exists_blocks : ∃ k₀ P t, 51 ≤ k₀ ∧ Blocks k₀ P t := by
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      256 * ((k : ℝ) * (k + 2)) ≤ ((2 : ℝ) ^ (0.4 : ℝ)) ^ k := by
    have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 2 one_le_rho).bound
      (show (0 : ℝ) < 1 / 768 by norm_num)
    filter_upwards [h, Filter.eventually_ge_atTop 1] with k hk hk1
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hk
    nlinarith
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.1 hev
  have hblock : ∀ k, max k₁ 51 ≤ k → ∃ (P : Finset ℕ) (t : ℕ),
      (∀ p ∈ P, p.Prime ∧ N (k - 1) < p ∧ p ≤ N k) ∧
      t ≤ k ∧ N k < Q t ∧ Q t ≤ N k * 2 ^ (k + 1) ∧
      (∀ p ∈ P, ∀ r ∈ P, ∑ i ∈ Finset.range t, b i p ^ 2 = ∑ i ∈ Finset.range t, b i r ^ 2) ∧
      (Q k : ℝ) ^ α ≤ P.card * 2 ^ (8 * k) := fun k hk =>
    exists_block ((le_max_right _ _).trans hk) (hk₁ k ((le_max_left _ _).trans hk))
  choose! P t h using hblock
  refine ⟨max k₁ 51, P, t, le_max_right _ _, ?_⟩
  have h51 : ∀ k ≥ max k₁ 51, 51 ≤ k := fun k hk => (le_max_right _ _).trans hk
  exact {
    prime := fun k hk p hp => ((h k hk).1 p hp).1
    gt := fun k hk p hp i hi => by
      have h1 := ((h k hk).1 p hp).2.1
      have h2 := two_pow_le_N (show 50 ≤ k - 1 by have := h51 k hk; omega)
      have h3 : q i ≤ 2 ^ (k - 1 + 2) :=
        (q_le i).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    le := fun k hk p hp => ((h k hk).1 p hp).2.2
    lt := fun l hl k hlk p hp r hr => by
      have h1 := ((h k (hl.trans hlk.le)).1 p hp).2.1
      have h2 := ((h l hl).1 r hr).2.2
      have h3 := N_mono (show 12 ≤ l by have := h51 l hl; omega) (show l ≤ k - 1 by omega)
      omega
    sq_lt := fun k hk => N_sq_lt (by have := h51 k hk; omega)
    t_le := fun k hk => (h k hk).2.1
    lt_Q := fun k hk => (h k hk).2.2.1
    Q_le := fun k hk => (h k hk).2.2.2.1
    sphere := fun k hk => (h k hk).2.2.2.2.1
    large := fun k hk => (h k hk).2.2.2.2.2 }

/-! ## The counting function -/

/-- The number of elements of `A` in `[1, x]`. -/
noncomputable def count (A : Set ℕ) (x : ℝ) : ℕ := {a : ℕ | a ∈ A ∧ 1 ≤ a ∧ (a : ℝ) ≤ x}.ncard

lemma count_finite (A : Set ℕ) (x : ℝ) : {a : ℕ | a ∈ A ∧ 1 ≤ a ∧ (a : ℝ) ≤ x}.Finite :=
  (Set.finite_Iic ⌊x⌋₊).subset fun _ ha => Nat.le_floor ha.2.2

lemma W_ge_self (k : ℕ) : k ≤ W k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [W_succ]
    have := M_pos k; have := W_pos k
    nlinarith

/-- A real number lies between two consecutive place values. -/
lemma exists_scale {K : ℕ} {x : ℝ} (hx : (W K : ℝ) ≤ x) :
    ∃ k ≥ K, (W k : ℝ) ≤ x ∧ x < W (k + 1) := by
  classical
  have hex : ∃ j, x < W j := by
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, hn.trans_le (by exact_mod_cast W_ge_self n)⟩
  have hK : K < Nat.find hex := by
    by_contra h
    have h1 : (W (Nat.find hex) : ℝ) ≤ W K := by exact_mod_cast W_mono (not_lt.1 h)
    linarith [Nat.find_spec hex]
  refine ⟨Nat.find hex - 1, by omega, ?_, ?_⟩
  · exact not_lt.1 (Nat.find_min hex (by omega))
  · have := Nat.find_spec hex
    rwa [show Nat.find hex - 1 + 1 = Nat.find hex by omega]

/-- The scale `k` is at most a constant times `√(log x)`. -/
lemma scale_le {k : ℕ} {x : ℝ} (hx : (W k : ℝ) ≤ x) : (k : ℝ) / 2 ≤ √(Real.log x) := by
  have h1 : (2 : ℝ) ^ (k * k) ≤ (Q k : ℝ) ^ 2 := by exact_mod_cast two_pow_le_Q k
  have h2 : (Q k : ℝ) ≤ x := le_trans (by exact_mod_cast Q_le_W k) hx
  have h3 := one_le_Q k
  have h4 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_pow] at h4
  have h5 : Real.log (Q k) ≤ Real.log x := Real.log_le_log (by linarith) h2
  have h6 : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine Real.le_sqrt_of_sq_le ?_
  push_cast at h4
  nlinarith [mul_le_mul_of_nonneg_left h6.le (show (0 : ℝ) ≤ k * k by positivity)]

namespace Blocks

variable {k₀ : ℕ} {P : ℕ → Finset ℕ} {t : ℕ → ℕ}

lemma survivors_pos (hk₀ : 51 ≤ k₀) (θ : Rows) : ∀ a ∈ survivors k₀ P t θ, 0 < a := by
  rintro a ⟨k, hk, p, -, -, rfl⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact (W_pos j).trans_le (le_enc θ j p)

lemma count_ge (H : Blocks k₀ P t) (hk₀ : 51 ≤ k₀) {θ : Rows} {k : ℕ} (hk : k₀ ≤ k)
    (hdel : 2 * (deleted k₀ P t θ k).card < (P k).card) {x : ℝ} (hx : (W k : ℝ) ≤ x) :
    (P k).card ≤ 2 * count (survivors k₀ P t θ) x := by
  classical
  have h1 : ((P k) \ deleted k₀ P t θ k).card ≤ count (survivors k₀ P t θ) x := by
    rw [count, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (enc θ k) ?_ ?_ (count_finite _ _)
    · intro p hp
      have hp := Finset.mem_sdiff.1 (Finset.mem_coe.1 hp)
      have hs : enc θ k p ∈ survivors k₀ P t θ := ⟨k, hk, p, hp.1, fun hd =>
        hp.2 (Finset.mem_filter.2 ⟨hp.1, hd⟩), rfl⟩
      exact ⟨hs, survivors_pos hk₀ θ _ hs, le_trans (by exact_mod_cast (enc_lt θ k p).le) hx⟩
    · intro p hp r hr h
      exact H.enc_inj hk (Finset.mem_sdiff.1 (Finset.mem_coe.1 hp)).1
        (Finset.mem_sdiff.1 (Finset.mem_coe.1 hr)).1 h
  have h2 : (deleted k₀ P t θ k).card ≤ (P k).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have h3 := Finset.le_card_sdiff (deleted k₀ P t θ k) (P k)
  omega

lemma count_le (H : Blocks k₀ P t) (hk₀ : 51 ≤ k₀) (θ : Rows) {k : ℕ} {x : ℝ}
    (hx : x < W (k + 1)) : count (survivors k₀ P t θ) x ≤ (k + 2) * N (k + 1) := by
  classical
  set F := (Finset.Icc k₀ (k + 1)).biUnion fun j => (P j).image (enc θ j) with hF
  have hsub : {a : ℕ | a ∈ survivors k₀ P t θ ∧ 1 ≤ a ∧ (a : ℝ) ≤ x} ⊆ (F : Set ℕ) := by
    rintro a ⟨⟨j, hj, p, hp, -, rfl⟩, -, hax⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h1 : W i < W (k + 1) := by
      have : (enc θ (i + 1) p : ℝ) < W (k + 1) := hax.trans_lt hx
      exact (le_enc θ i p).trans_lt (by exact_mod_cast this)
    have h2 : i < k + 1 := W_mono.reflect_lt h1
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i + 1, Finset.mem_Icc.2 ⟨hj, by omega⟩,
      Finset.mem_image_of_mem _ hp⟩)
  calc count (survivors k₀ P t θ) x ≤ (F : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub F.finite_toSet
    _ = F.card := Set.ncard_coe_finset F
    _ ≤ ∑ j ∈ Finset.Icc k₀ (k + 1), ((P j).image (enc θ j)).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.Icc k₀ (k + 1), N (k + 1) := Finset.sum_le_sum fun j hj => by
        have hj := Finset.mem_Icc.1 hj
        exact Finset.card_image_le.trans ((H.card_le hj.1).trans (N_mono (by omega) hj.2))
    _ = (k + 1 + 1 - k₀) * N (k + 1) := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end Blocks

/-! ## Main theorems -/

/-- **Theorem of `power.md`.** There is a set `A` of positive integers such that every integer has
at most two representations `a + b` with `a, b ∈ A` and `a ≤ b`, while the number of elements of
`A` in `[1, x]` lies between `x^(√6-2) exp(-C √(log x))` and `x^(√6-2)` for all large real `x`. -/
theorem exists_two_representation_set :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      (∀ n : ℕ, {x : ℕ × ℕ | x.1 ∈ A ∧ x.2 ∈ A ∧ x.1 ≤ x.2 ∧ x.1 + x.2 = n}.encard ≤ 2) ∧
      ∃ C : ℝ, ∀ᶠ x : ℝ in Filter.atTop,
        x ^ (√6 - 2) * Real.exp (-C * √(Real.log x)) ≤
            ({a : ℕ | a ∈ A ∧ 1 ≤ a ∧ (a : ℝ) ≤ x}.ncard : ℝ) ∧
          ({a : ℕ | a ∈ A ∧ 1 ≤ a ∧ (a : ℝ) ≤ x}.ncard : ℝ) ≤ x ^ (√6 - 2) := by
  obtain ⟨k₀, P, t, hk₀, H⟩ := exists_blocks
  obtain ⟨θ, hθ⟩ := H.exists_rows
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.1 hθ
  refine ⟨survivors k₀ P t θ, Blocks.survivors_pos hk₀ θ, H.survivors_two θ, 44, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (W (max k₀ k₁) : ℝ)] with x hx
  obtain ⟨k, hk, hkx, hxk⟩ := exists_scale hx
  have hkk₀ : k₀ ≤ k := (le_max_left _ _).trans hk
  have hlow := H.count_ge hk₀ hkk₀ (hk₁ k ((le_max_right _ _).trans hk)) hkx
  have hupp := H.count_le hk₀ θ hxk
  change x ^ α * _ ≤ (count (survivors k₀ P t θ) x : ℝ) ∧
    (count (survivors k₀ P t θ) x : ℝ) ≤ x ^ α
  set c := count (survivors k₀ P t θ) x
  have hQ1 := one_le_Q k
  have hQx : (Q k : ℝ) ≤ x := le_trans (by exact_mod_cast Q_le_W k) hkx
  have hx0 : 0 < x := by linarith
  have ha := alpha_gt
  have ha' := alpha_lt
  have hX0 : 0 < (Q k : ℝ) ^ α := Real.rpow_pos_of_pos (by linarith) _
  constructor
  · -- the lower bound
    have h1 : x ≤ 2 ^ (6 * k + 7) * (Q k : ℝ) := by
      have h2 : W (k + 1) ≤ 2 ^ (6 * k + 7) * Q k := by
        calc W (k + 1) ≤ 32 ^ (k + 1) * (Q k * q k) := by rw [← Q_succ]; exact W_le _
          _ ≤ 32 ^ (k + 1) * (Q k * 2 ^ (k + 2)) := by gcongr; exact q_le k
          _ = 2 ^ (6 * k + 7) * Q k := by
              rw [show 32 = 2 ^ 5 by norm_num, ← pow_mul,
                show 6 * k + 7 = 5 * (k + 1) + (k + 2) by ring, pow_add]; ring
      exact hxk.le.trans (by exact_mod_cast h2)
    have h2 : x ^ α ≤ 2 ^ (6 * k + 7) * (Q k : ℝ) ^ α := by
      calc x ^ α ≤ (2 ^ (6 * k + 7) * (Q k : ℝ)) ^ α :=
            Real.rpow_le_rpow hx0.le h1 (by linarith)
        _ = ((2 : ℝ) ^ (6 * k + 7)) ^ α * (Q k : ℝ) ^ α :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ ((2 : ℝ) ^ (6 * k + 7)) ^ (1 : ℝ) * (Q k : ℝ) ^ α := by
            gcongr
            · exact one_le_pow₀ (by norm_num)
            · linarith
        _ = _ := by rw [Real.rpow_one]
    have h3 : (Q k : ℝ) ^ α ≤ 2 * c * 2 ^ (8 * k) := by
      refine (H.large k hkk₀).trans ?_
      gcongr
      exact_mod_cast hlow
    have h4 : Real.exp (-44 * √(Real.log x)) ≤ 1 / 2 ^ (14 * k + 8) := by
      have h5 := scale_le hkx
      have h6 : (2 : ℝ) ^ (14 * k + 8) ≤ Real.exp (44 * √(Real.log x)) := by
        calc (2 : ℝ) ^ (14 * k + 8) ≤ 2 ^ (22 * k) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ Real.exp 1 ^ (22 * k) := by
              gcongr; linarith [Real.exp_one_gt_d9]
          _ = Real.exp (22 * k) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
      rw [neg_mul, Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) h6
    calc x ^ α * Real.exp (-44 * √(Real.log x))
        ≤ (2 ^ (6 * k + 7) * (2 * c * 2 ^ (8 * k))) * (1 / 2 ^ (14 * k + 8)) := by
          gcongr
          exact h2.trans (by gcongr)
      _ = c := by
          field_simp
          ring
  · -- the upper bound
    have h1 : (c : ℝ) ≤ (k + 2) * N (k + 1) := by exact_mod_cast hupp
    have h2 := N_le (k + 1)
    have h3 : ((k : ℝ) + 2) ≤ 2 ^ (k + 2) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := k + 2)).le
    calc (c : ℝ) ≤ (k + 2) * N (k + 1) := h1
      _ ≤ 2 ^ (k + 2) * ((Q k : ℝ) ^ α * 2 ^ (k + 2) / 2 ^ (5 * (k + 1))) := by
          refine mul_le_mul h3 (h2.trans ?_) (Nat.cast_nonneg _) (by positivity)
          rw [rpow_Q_succ]
          gcongr
          exact rpow_q_le k
      _ = (Q k : ℝ) ^ α * (2 ^ (2 * k + 4) / 2 ^ (5 * (k + 1))) := by
          rw [show 2 * k + 4 = (k + 2) + (k + 2) by ring, pow_add (2 : ℝ) (k + 2) (k + 2)]; ring
      _ ≤ (Q k : ℝ) ^ α * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ x ^ α := by
          rw [mul_one]
          exact Real.rpow_le_rpow (by linarith) hQx (by linarith)

/-- The bounds of the main theorem determine the exponent of a counting function. -/
lemma tendsto_exponent {f : ℝ → ℝ} {β C : ℝ}
    (h : ∀ᶠ x : ℝ in Filter.atTop, x ^ β * Real.exp (-C * √(Real.log x)) ≤ f x ∧ f x ≤ x ^ β) :
    Filter.Tendsto (fun x => Real.log (f x) / Real.log x) Filter.atTop (nhds β) := by
  have hs : Filter.Tendsto (fun x : ℝ => √(Real.log x)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  have hl : Filter.Tendsto (fun x : ℝ => β - C / √(Real.log x)) Filter.atTop (nhds β) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hs)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [h, Filter.eventually_gt_atTop 1] with x hx hx1
    have hlog := Real.log_pos hx1
    have hx0 : 0 < x := by linarith
    have hpos : 0 < x ^ β * Real.exp (-C * √(Real.log x)) := by positivity
    have h1 := Real.log_le_log hpos hx.1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hx0, Real.log_exp] at h1
    rw [le_div_iff₀ hlog]
    have h2 := Real.mul_self_sqrt hlog.le
    have h3 : 0 < √(Real.log x) := Real.sqrt_pos.2 hlog
    calc (β - C / √(Real.log x)) * Real.log x
        = β * Real.log x - C / √(Real.log x) * (√(Real.log x) * √(Real.log x)) := by rw [h2]; ring
      _ = β * Real.log x + -C * √(Real.log x) := by field_simp; ring
      _ ≤ _ := h1
  · filter_upwards [h, Filter.eventually_gt_atTop 1] with x hx hx1
    have hlog := Real.log_pos hx1
    have hx0 : 0 < x := by linarith
    have hpos : 0 < x ^ β * Real.exp (-C * √(Real.log x)) := by positivity
    have h1 := Real.log_le_log (hpos.trans_le hx.1) hx.2
    rw [Real.log_rpow hx0] at h1
    rwa [div_le_iff₀ hlog]

/-- **Corollary.** There is a set of positive integers with at most two representations of every
integer whose counting function is `x^(√6-2+o(1))` along all real `x`. -/
theorem exists_two_representation_set_exponent :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      (∀ n : ℕ, {x : ℕ × ℕ | x.1 ∈ A ∧ x.2 ∈ A ∧ x.1 ≤ x.2 ∧ x.1 + x.2 = n}.encard ≤ 2) ∧
      Filter.Tendsto
        (fun x : ℝ => Real.log ({a : ℕ | a ∈ A ∧ 1 ≤ a ∧ (a : ℝ) ≤ x}.ncard : ℝ) / Real.log x)
        Filter.atTop (nhds (√6 - 2)) := by
  obtain ⟨A, hpos, hrep, C, hC⟩ := exists_two_representation_set
  exact ⟨A, hpos, hrep, tendsto_exponent hC⟩

end Erdos158TwoRepresentations

