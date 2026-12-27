import Conjectures.KVWXColorability.Basic
import Mathlib.Analysis.MeanInequalities

/-!
# Averages over the sign cube and hypercontractivity

`mono T x` is the product of the signs `x t`, `t ∈ T`. `hypercontractive` bounds the even moments
of a polynomial of degree at most `M` by its second moment.
-/

open Finset
open scoped BigOperators

namespace KVWXColorability

/-- The sign encoded by a boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_eq (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The monomial with variables `T`. -/
def mono (T : Finset α) (x : α → Bool) : ℝ := ∏ t ∈ T, sgn (x t)

/-- Averages of products of functions of separate coordinates factor. -/
lemma expect_pi_prod {β : Type*} [Fintype β] (f : α → β → ℝ) :
    𝔼 x : α → β, ∏ a, f a (x a) = ∏ a, 𝔼 b, f a b := by
  simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, prod_const, card_univ,
    Fintype.card_fun, Nat.cast_pow]
  rw [Fintype.prod_sum]

omit [DecidableEq α] [Fintype α] in
lemma abs_mono (T : Finset α) (x : α → Bool) : |mono T x| = 1 := by
  rw [mono, abs_prod]
  exact prod_eq_one fun t _ => by rcases sgn_eq (x t) with h | h <;> simp [h]

lemma expect_mono_mul (S T : Finset α) :
    𝔼 x : α → Bool, mono S x * mono T x = if S = T then 1 else 0 := by
  set f : α → Bool → ℝ := fun a b => (if a ∈ S then sgn b else 1) * (if a ∈ T then sgn b else 1)
    with hf
  have h1 : ∀ x : α → Bool, mono S x * mono T x = ∏ a, f a (x a) := by
    intro x
    simp only [hf, prod_mul_distrib, prod_ite_mem, univ_inter, mono]
  simp only [h1]
  rw [expect_pi_prod]
  have h2 : ∀ a, 𝔼 b, f a b = if (a ∈ S ↔ a ∈ T) then 1 else 0 := by
    intro a
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
    by_cases hS : a ∈ S <;> by_cases hT : a ∈ T <;> simp [hf, hS, hT, sgn]
  simp only [h2]
  split
  · next h => exact prod_eq_one fun a _ => by rw [h]; simp
  · next h =>
    obtain ⟨a, ha⟩ := not_forall.1 (mt Finset.ext h)
    exact prod_eq_zero (mem_univ a) (ite_eq_right ha)

lemma expect_mono (T : Finset α) :
    𝔼 x : α → Bool, mono T x = if T = ∅ then 1 else 0 := by
  have := expect_mono_mul T (∅ : Finset α)
  simpa [mono] using this

/-- The second moment of a polynomial with distinct monomials. -/
lemma expect_sq_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (T : ι → Finset α)
    (hT : Set.InjOn T s) :
    𝔼 x : α → Bool, (∑ i ∈ s, a i * mono (T i) x) ^ 2 = ∑ i ∈ s, a i ^ 2 := by
  classical
  have h1 : ∀ x : α → Bool, (∑ i ∈ s, a i * mono (T i) x) ^ 2
      = ∑ i ∈ s, ∑ j ∈ s, a i * a j * (mono (T i) x * mono (T j) x) := by
    intro x
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [h1]
  rw [expect_sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [expect_sum_comm, sum_eq_single i]
  · rw [← mul_expect, expect_mono_mul, ite_eq_left rfl, mul_one, sq]
  · intro j hj hji
    rw [← mul_expect, expect_mono_mul, ite_eq_right (fun h => hji (hT hj hi h.symm)), mul_zero]
  · exact fun h => absurd hi h

lemma sum_range_odd_split (g : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ range (2 * k + 1), g j
      = ∑ l ∈ range (k + 1), g (2 * l) + ∑ l ∈ range k, g (2 * l + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun l => g (2 * l)) (k + 1), sum_range_succ (fun l => g (2 * l + 1)) k,
      show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    ring

lemma even_part_pow (u v : ℝ) (k : ℕ) :
    ((u + v) ^ (2 * k) + (-v + u) ^ (2 * k)) / 2
      = ∑ l ∈ range (k + 1), ((2 * k).choose (2 * l) : ℝ) * ((u ^ 2) ^ (k - l) * (v ^ 2) ^ l) := by
  rw [add_comm u v, add_pow, add_pow, sum_range_odd_split, sum_range_odd_split]
  have h1 : ∀ l ∈ range (k + 1), v ^ (2 * l) * u ^ (2 * k - 2 * l) * ((2 * k).choose (2 * l) : ℝ)
      = ((2 * k).choose (2 * l) : ℝ) * ((u ^ 2) ^ (k - l) * (v ^ 2) ^ l) := by
    intro l hl
    rw [← pow_mul, ← pow_mul, Nat.mul_sub]; ring
  have h2 : ∀ l ∈ range (k + 1), (-v) ^ (2 * l) * u ^ (2 * k - 2 * l) * ((2 * k).choose (2 * l) : ℝ)
      = ((2 * k).choose (2 * l) : ℝ) * ((u ^ 2) ^ (k - l) * (v ^ 2) ^ l) := by
    intro l hl
    rw [(even_two_mul l).neg_pow]; exact h1 l hl
  have h3 : ∑ l ∈ range k, (-v) ^ (2 * l + 1) * u ^ (2 * k - (2 * l + 1))
        * ((2 * k).choose (2 * l + 1) : ℝ)
      = -∑ l ∈ range k, v ^ (2 * l + 1) * u ^ (2 * k - (2 * l + 1))
        * ((2 * k).choose (2 * l + 1) : ℝ) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [(odd_two_mul_add_one l).neg_pow]; ring
  rw [sum_congr rfl h1, sum_congr rfl h2, h3]
  ring

lemma choose_two_mul_le (k l : ℕ) (hk : 1 ≤ k) (hl : l ≤ k) :
    ((2 * k).choose (2 * l) : ℝ) ≤ (k.choose l : ℝ) * (2 * k - 1) ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h := ih (by omega)
    have hlk : l + 1 ≤ k := hl
    have e1 : ((2 * k).choose (2 * (l + 1)) : ℝ) * ((2 * l + 1) * (2 * l + 2))
        = (2 * k).choose (2 * l) * ((2 * k - 2 * l) * (2 * k - 2 * l - 1)) := by
      have a1 := Nat.choose_succ_right_eq (2 * k) (2 * l)
      have a2 := Nat.choose_succ_right_eq (2 * k) (2 * l + 1)
      have b1 : (((2 * k).choose (2 * l + 1) : ℕ) : ℝ) * (2 * l + 1)
          = (2 * k).choose (2 * l) * (2 * k - 2 * l) := by
        have := congrArg (Nat.cast : ℕ → ℝ) a1
        push_cast [Nat.cast_sub (show 2 * l ≤ 2 * k by omega)] at this
        linear_combination this
      have b2 : (((2 * k).choose (2 * l + 1 + 1) : ℕ) : ℝ) * (2 * l + 2)
          = (2 * k).choose (2 * l + 1) * (2 * k - 2 * l - 1) := by
        have := congrArg (Nat.cast : ℕ → ℝ) a2
        push_cast [Nat.cast_sub (show 2 * l + 1 ≤ 2 * k by omega)] at this
        linear_combination this
      rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring]
      linear_combination (2 * (l : ℝ) + 1) * b2 + (2 * (k : ℝ) - 2 * l - 1) * b1
    have e2 : (k.choose (l + 1) : ℝ) * (l + 1) = k.choose l * (k - l) := by
      have := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq k l)
      push_cast [Nat.cast_sub (show l ≤ k by omega)] at this
      linear_combination this
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hlr : (l : ℝ) + 1 ≤ k := by exact_mod_cast hlk
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hpos : (0 : ℝ) < (2 * l + 1) * (2 * l + 2) := by positivity
    refine le_of_mul_le_mul_right ?_ hpos
    rw [e1]
    have h3 : (k.choose (l + 1) : ℝ) * (2 * k - 1) ^ (l + 1) * ((2 * l + 1) * (2 * l + 2))
        = ((k.choose l : ℝ) * (2 * k - 1) ^ l) *
          ((2 * (k : ℝ) - 2 * l) * ((2 * k - 1) * (2 * l + 1))) := by
      rw [pow_succ]
      linear_combination (2 * (2 * (k : ℝ) - 1) ^ l * (2 * k - 1) * (2 * l + 1)) * e2
    rw [h3]
    have h4 : 2 * (k : ℝ) - 2 * l - 1 ≤ (2 * k - 1) * (2 * l + 1) := by
      have := mul_nonneg (show (0 : ℝ) ≤ 2 * k - 1 by linarith) hl0
      nlinarith
    refine mul_le_mul h (mul_le_mul_of_nonneg_left h4 (by linarith)) ?_ ?_
    · exact mul_nonneg (by linarith) (by linarith)
    · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)

/-- Hölder's inequality for two mixed powers. -/
lemma expect_mixed_le {Ω : Type*} [Fintype Ω] (u v : Ω → ℝ) (hu : ∀ ω, 0 ≤ u ω)
    (hv : ∀ ω, 0 ≤ v ω) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (k l : ℕ) (hk : 1 ≤ k) (hl : l ≤ k)
    (hUA : 𝔼 ω, u ω ^ k ≤ A ^ k) (hVB : 𝔼 ω, v ω ^ k ≤ B ^ k) :
    𝔼 ω, u ω ^ (k - l) * v ω ^ l ≤ A ^ (k - l) * B ^ l := by
  have zero : ∀ (w : Ω → ℝ), (∀ ω, 0 ≤ w ω) → 𝔼 ω, w ω ^ k ≤ (0 : ℝ) ^ k → ∀ ω, w ω = 0 := by
    intro w hw h ω
    rw [zero_pow (by omega)] at h
    have h0 : 𝔼 ω, w ω ^ k = 0 :=
      le_antisymm h (expect_nonneg fun ω _ => pow_nonneg (hw ω) _)
    have := (Fintype.expect_eq_zero_iff_of_nonneg (f := fun ω => w ω ^ k)
      (fun ω => pow_nonneg (hw ω) _)).1 h0
    exact pow_eq_zero_iff (by omega) |>.1 (congr_fun this ω)
  rcases eq_or_lt_of_le hl with h | hlk
  · subst h; simpa using hVB
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · simpa using hUA
  rcases hA.eq_or_lt with h | hA'
  · rw [← h] at hUA ⊢
    have := zero u hu hUA
    simp [this, zero_pow (show k - l ≠ 0 by omega)]
  rcases hB.eq_or_lt with h | hB'
  · rw [← h] at hVB ⊢
    have := zero v hv hVB
    simp [this, zero_pow (show l ≠ 0 by omega)]
  have hkr : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  set w₁ : ℝ := ((k - l : ℕ) : ℝ) / k with hw₁
  set w₂ : ℝ := (l : ℝ) / k with hw₂
  have hw : w₁ + w₂ = 1 := by
    rw [hw₁, hw₂, ← add_div, Nat.cast_sub hl, sub_add_cancel, div_self hkr.ne']
  have hroot : ∀ y : ℝ, 0 ≤ y → ∀ m : ℕ, (y ^ k) ^ ((m : ℝ) / k) = y ^ m := by
    intro y hy m
    rw [← Real.rpow_natCast y k, ← Real.rpow_mul hy, mul_div_cancel₀ _ hkr.ne',
      Real.rpow_natCast]
  have hpt : ∀ ω, u ω ^ (k - l) * v ω ^ l
      ≤ (A ^ (k - l) * B ^ l) * (w₁ * (u ω ^ k / A ^ k) + w₂ * (v ω ^ k / B ^ k)) := by
    intro ω
    have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := w₁) (w₂ := w₂)
      (p₁ := (u ω / A) ^ k) (p₂ := (v ω / B) ^ k) (by positivity) (by positivity)
      (pow_nonneg (div_nonneg (hu ω) hA) _) (pow_nonneg (div_nonneg (hv ω) hB) _) hw
    rw [hw₁, hw₂, hroot _ (div_nonneg (hu ω) hA), hroot _ (div_nonneg (hv ω) hB), ← hw₁, ← hw₂,
      div_pow (u ω) A k, div_pow (v ω) B k] at h
    have h2 := mul_le_mul_of_nonneg_left h
      (show 0 ≤ A ^ (k - l) * B ^ l by positivity)
    refine le_trans (le_of_eq ?_) h2
    rw [div_pow, div_pow]
    field_simp
  refine (expect_le_expect fun ω _ => hpt ω).trans ?_
  rw [← mul_expect, expect_add_distrib, ← mul_expect, ← mul_expect, ← expect_div, ← expect_div]
  refine mul_le_of_le_one_right (by positivity) ?_
  have h1 : (𝔼 ω, u ω ^ k) / A ^ k ≤ 1 := (div_le_one (pow_pos hA' _)).2 hUA
  have h2 : (𝔼 ω, v ω ^ k) / B ^ k ≤ 1 := (div_le_one (pow_pos hB' _)).2 hVB
  have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ w₁ by positivity)
  have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ w₂ by positivity)
  linarith

/-- **Hypercontractivity on the sign cube**: `‖f‖_{2k} ≤ (2k-1)^{M/2} ‖f‖_2` for polynomials of
degree at most `M`, stated for the `2k`-th powers. -/
theorem hypercontractive (k : ℕ) (hk : 1 ≤ k) (s : Finset α) (M : ℕ) (a : Finset α → ℝ)
    (ha : ∀ T, M < T.card → a T = 0) :
    𝔼 x : α → Bool, (∑ T ∈ s.powerset, a T * mono T x) ^ (2 * k)
      ≤ ((2 * k - 1 : ℝ) ^ M * ∑ T ∈ s.powerset, a T ^ 2) ^ k := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc : (1 : ℝ) ≤ 2 * k - 1 := by linarith
  have hc0 : (0 : ℝ) ≤ 2 * k - 1 := by linarith
  induction s using Finset.induction_on generalizing M a with
  | empty =>
    simp only [powerset_empty, sum_singleton, mono, prod_empty, mul_one]
    rw [Fintype.expect_const, pow_mul]
    refine pow_le_pow_left₀ (sq_nonneg _) ?_ _
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hc)
  | @insert z s hz ih =>
    set U : (α → Bool) → ℝ := fun x => ∑ T ∈ s.powerset, a T * mono T x with hU
    set V : (α → Bool) → ℝ := fun x => ∑ T ∈ s.powerset, a (insert z T) * mono T x with hV
    have hzT : ∀ T ∈ s.powerset, z ∉ T := fun T hT h => hz (mem_powerset.1 hT h)
    have hsplit : ∀ x : α → Bool, ∑ T ∈ (insert z s).powerset, a T * mono T x
        = U x + sgn (x z) * V x := by
      intro x
      rw [sum_powerset_insert hz]
      simp only [hU, hV, mul_sum]
      congr 1
      refine sum_congr rfl fun T hT => ?_
      simp only [mono, prod_insert (hzT T hT)]
      ring
    set flip : (α → Bool) → (α → Bool) := fun x => Function.update x z (!x z) with hflip
    have hinv : Function.Involutive flip := by
      intro x
      funext t
      by_cases h : t = z
      · subst h; simp [hflip]
      · simp [hflip, h]
    have hmono : ∀ T ∈ s.powerset, ∀ x, mono T (flip x) = mono T x := by
      intro T hT x
      refine prod_congr rfl fun t ht => ?_
      have : t ≠ z := fun h => hzT T hT (h ▸ ht)
      simp [hflip, this]
    have hUf : ∀ x, U (flip x) = U x := fun x => sum_congr rfl fun T hT => by rw [hmono T hT]
    have hVf : ∀ x, V (flip x) = V x := fun x => sum_congr rfl fun T hT => by rw [hmono T hT]
    have hsf : ∀ x, sgn (flip x z) = -sgn (x z) := by
      intro x
      simp only [hflip, Function.update_self]
      cases x z <;> simp [sgn]
    set F : (α → Bool) → ℝ := fun x => (U x + sgn (x z) * V x) ^ (2 * k) with hF
    have hsym : 𝔼 x, F x = 𝔼 x, (F x + F (flip x)) / 2 := by
      have h1 : 𝔼 x, F (flip x) = 𝔼 x, F x :=
        Fintype.expect_equiv hinv.toPerm (fun x => F (flip x)) F (fun x => rfl)
      rw [← expect_div, expect_add_distrib, h1]
      ring
    have heven : ∀ x, (F x + F (flip x)) / 2
        = ∑ l ∈ range (k + 1), ((2 * k).choose (2 * l) : ℝ) *
          ((U x ^ 2) ^ (k - l) * (V x ^ 2) ^ l) := by
      intro x
      simp only [hF, hUf, hVf, hsf]
      rcases sgn_eq (x z) with h | h
      · rw [h, one_mul, neg_one_mul, add_comm (U x) (-V x)]
        exact even_part_pow (U x) (V x) k
      · rw [h, neg_neg, one_mul, neg_one_mul, add_comm, add_comm (U x) (-V x)]
        exact even_part_pow (U x) (V x) k
    have h1 := ih M a ha
    have h2 : 𝔼 x, V x ^ (2 * k)
        ≤ ((2 * k - 1 : ℝ) ^ (M - 1) * ∑ T ∈ s.powerset, a (insert z T) ^ 2) ^ k := by
      have h := ih (M - 1) (fun T => if z ∈ T then 0 else a (insert z T)) (fun T hT => by
        split
        · rfl
        · next h =>
          refine ha _ ?_
          rw [card_insert_of_notMem h]; omega)
      have e : ∀ T ∈ s.powerset, (if z ∈ T then 0 else a (insert z T)) = a (insert z T) :=
        fun T hT => ite_eq_right (hzT T hT)
      rw [sum_congr rfl (fun T hT => by rw [e T hT])] at h
      refine le_trans (le_of_eq ?_) h
      refine expect_congr rfl fun x _ => ?_
      rw [sum_congr rfl (fun T hT => by rw [e T hT])]
    set SU := ∑ T ∈ s.powerset, a T ^ 2 with hSU
    set SV := ∑ T ∈ s.powerset, a (insert z T) ^ 2 with hSV
    have hSU0 : 0 ≤ SU := sum_nonneg fun _ _ => sq_nonneg _
    have hSV0 : 0 ≤ SV := sum_nonneg fun _ _ => sq_nonneg _
    set A := (2 * k - 1 : ℝ) ^ M * SU with hA
    set B := (2 * k - 1 : ℝ) ^ (M - 1) * SV with hB
    have hA0 : 0 ≤ A := mul_nonneg (pow_nonneg hc0 _) hSU0
    have hB0 : 0 ≤ B := mul_nonneg (pow_nonneg hc0 _) hSV0
    have hUA : 𝔼 x, (U x ^ 2) ^ k ≤ A ^ k := by
      simp only [← pow_mul]; exact h1
    have hVB : 𝔼 x, (V x ^ 2) ^ k ≤ B ^ k := by
      simp only [← pow_mul]; exact h2
    have hsum : ∑ T ∈ (insert z s).powerset, a T ^ 2 = SU + SV := by
      rw [sum_powerset_insert hz]
    have hcB : (2 * k - 1 : ℝ) * B ≤ (2 * k - 1) ^ M * SV := by
      rcases M with _ | M
      · have : SV = 0 := sum_eq_zero fun T _ => by
          rw [ha _ (card_pos.2 (insert_nonempty _ _))]; ring
        rw [hB, this]; simp
      · rw [hB, Nat.add_sub_cancel, ← mul_assoc, ← pow_succ']
    simp only [hsplit, hsum]
    change 𝔼 x, F x ≤ _
    rw [hsym]
    simp only [heven]
    rw [expect_sum_comm]
    calc ∑ l ∈ range (k + 1), 𝔼 x, ((2 * k).choose (2 * l) : ℝ) *
          ((U x ^ 2) ^ (k - l) * (V x ^ 2) ^ l)
        ≤ ∑ l ∈ range (k + 1), ((2 * k - 1) * B) ^ l * A ^ (k - l) * (k.choose l : ℝ) := by
          refine sum_le_sum fun l hl => ?_
          have hlk : l ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hl)
          rw [← mul_expect]
          have h3 := expect_mixed_le (fun x => U x ^ 2) (fun x => V x ^ 2)
            (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) A B hA0 hB0 k l hk hlk hUA hVB
          refine (mul_le_mul (choose_two_mul_le k l hk hlk) h3
            (expect_nonneg fun _ _ => by positivity)
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hc0 _))).trans_eq ?_
          generalize (2 * (k : ℝ) - 1) = c
          rw [mul_pow]; ring
      _ = ((2 * k - 1) * B + A) ^ k := (add_pow _ _ _).symm
      _ ≤ _ := by
          refine pow_le_pow_left₀ (add_nonneg (mul_nonneg hc0 hB0) hA0) ?_ _
          rw [mul_add, ← hA]
          linarith

end KVWXColorability
