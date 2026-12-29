import Conjectures.BugeaudDigitFrequencies.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# A distribution concentrated on one digit

Every badly approximable number has at least `log₂ n - O(1)` exceptions to a fixed digit among its
first `n` digits. Uncountably many numbers have `log₂ n + O(1)` exceptions, with a common constant
of bad approximation.
-/

namespace BugeaudDigitFrequencies

open Filter Topology Finset

/-- The number of positions among the first `n` at which the digit differs from `d`. -/
noncomputable def exceptions (b : ℕ) [NeZero b] (x : ℝ) (d : Fin b) (n : ℕ) : ℕ :=
  #{j ∈ range n | Real.digits x b j ≠ d}

theorem exceptions_eq (b : ℕ) [NeZero b] (x : ℝ) (d : Fin b) (n : ℕ) :
    (exceptions b x d n : ℝ) = n - digitCount b x d n := by
  have := card_filter_add_card_filter_not (s := range n) (fun j => Real.digits x b j = d)
  rw [card_range] at this
  rw [eq_sub_iff_add_eq, add_comm]
  exact_mod_cast this

theorem ofDigits_const {b : ℕ} (hb : 2 ≤ b) (d : Fin b) :
    Real.ofDigits (fun _ : ℕ => d) = (d : ℝ) / ((b : ℝ) - 1) := by
  have h := ofDigits_mul_pow hb (fun _ : ℕ => d) 1
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  rw [eq_div_iff (by linarith)]
  simp only [pow_one, pref, mul_zero, zero_add] at h
  linarith

/-- A long run of one digit gives a good rational approximation. -/
theorem run_bound {b : ℕ} (hb : 2 ≤ b) {c : ℝ} (f : ℕ → Fin b) (h : Bad c (Real.ofDigits f))
    (d : Fin b) (m D : ℕ) (hrun : ∀ i, m ≤ i → i < 2 * m + D → f i = d) :
    c * (b : ℝ) ^ D ≤ ((b : ℝ) - 1) ^ 2 := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hT := Real.abs_ofDigits_sub_ofDigits_le (x := fun i => f (i + m)) (y := fun _ => d)
    (n := m + D) (fun i hi => hrun _ (by omega) (by omega))
  rw [ofDigits_const hb] at hT
  have hx := ofDigits_mul_pow hb f m
  set T := Real.ofDigits (fun i => f (i + m))
  have hq : 1 ≤ (b - 1) * b ^ m := Nat.mul_pos (by omega) (by positivity)
  have := h ((b - 1) * b ^ m) hq (((b - 1) * pref f m + d : ℕ) : ℤ)
  push_cast [Nat.cast_sub (show 1 ≤ b by omega)] at this
  have e : ((b : ℝ) - 1) * (b : ℝ) ^ m * Real.ofDigits f - (((b : ℝ) - 1) * pref f m + d) =
      ((b : ℝ) - 1) * (T - d / ((b : ℝ) - 1)) := by
    have : ((b : ℝ) - 1) ≠ 0 := by linarith
    field_simp
    linear_combination ((b : ℝ) - 1) * hx
  rw [e, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ b - 1)] at this
  have hp : (0 : ℝ) < (b : ℝ) ^ m := by positivity
  have hpD : (0 : ℝ) < (b : ℝ) ^ D := by positivity
  calc c * (b : ℝ) ^ D
      ≤ (((b : ℝ) - 1) * (b : ℝ) ^ m * (((b : ℝ) - 1) * ((b : ℝ) ^ (m + D))⁻¹)) * (b : ℝ) ^ D := by
        refine mul_le_mul_of_nonneg_right (this.trans ?_) hpD.le
        have : (0 : ℝ) ≤ (b : ℝ) - 1 := by linarith
        gcongr
    _ = ((b : ℝ) - 1) ^ 2 := by rw [pow_add]; field_simp

/-- **Exceptions are at least logarithmic.** The constant does not depend on the digit `d`. -/
theorem exceptions_lower {b : ℕ} [NeZero b] (hb : 2 ≤ b) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hbad : x ∈ badSet) :
    ∃ C : ℝ, ∀ d : Fin b, ∀ n : ℕ, 1 ≤ n →
      Real.logb 2 n - C ≤ (n : ℝ) - digitCount b x d n := by
  obtain ⟨c, hc, h⟩ := hbad
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  obtain ⟨D, hD⟩ := pow_unbounded_of_one_lt (((b : ℝ) - 1) ^ 2 / c) (by linarith : (1 : ℝ) < b)
  rw [div_lt_iff₀ hc] at hD
  have hxd : Real.ofDigits (Real.digits x b) = x := Real.ofDigits_digits hb hx
  -- the number of exceptions reaches `r` by position `D' 2 ^ r`
  set D' := D + 1
  have step : ∀ d : Fin b, ∀ m, exceptions b x d m + 1 ≤ exceptions b x d (2 * m + D) := by
    intro d m
    by_contra hcon
    have hrun : ∀ i, m ≤ i → i < 2 * m + D → Real.digits x b i = d := by
      intro i h1 h2
      by_contra hne
      apply hcon
      have hsub : insert i {j ∈ range m | Real.digits x b j ≠ d} ⊆
          {j ∈ range (2 * m + D) | Real.digits x b j ≠ d} := by
        intro j hj
        simp only [mem_insert, mem_filter, mem_range] at hj ⊢
        rcases hj with rfl | ⟨h3, h4⟩
        · exact ⟨h2, hne⟩
        · exact ⟨by omega, h4⟩
      have := card_le_card hsub
      rwa [card_insert_of_notMem (by simp; omega)] at this
    have := run_bound hb (Real.digits x b) (by rwa [hxd]) d m D hrun
    linarith
  have mono : ∀ d : Fin b, Monotone (exceptions b x d) := fun d m n hmn =>
    card_le_card (filter_subset_filter _ (range_subset_range.2 hmn))
  have reach : ∀ d : Fin b, ∀ r, r ≤ exceptions b x d (D' * 2 ^ r - D) := by
    intro d r
    induction r with
    | zero => exact Nat.zero_le _
    | succ r ih =>
      have h1 := step d (D' * 2 ^ r - D)
      refine (Nat.succ_le_succ ih).trans (h1.trans (mono d ?_))
      have : D' ≤ D' * 2 ^ r := Nat.le_mul_of_pos_right _ (by positivity)
      have e : D' * 2 ^ (r + 1) = 2 * (D' * 2 ^ r) := by ring
      rw [e]; omega
  refine ⟨Real.logb 2 D' + 1, fun d n hn => ?_⟩
  rw [← exceptions_eq]
  have hD'0 : (0 : ℝ) < D' := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hnD : n < D'
  · have : Real.logb 2 n ≤ Real.logb 2 D' :=
      Real.logb_le_logb_of_le (by norm_num) hn0 (by exact_mod_cast hnD.le)
    have h0 : (0 : ℝ) ≤ exceptions b x d n := by positivity
    linarith
  · push Not at hnD
    obtain ⟨r, hr1, hr2⟩ := exists_nat_pow_near (x := n / (D' : ℝ)) (y := 2)
      (by rw [le_div_iff₀ hD'0, one_mul]; exact_mod_cast hnD) (by norm_num)
    rw [le_div_iff₀ hD'0] at hr1
    rw [div_lt_iff₀ hD'0] at hr2
    have hr1' : 2 ^ r * D' ≤ n := by exact_mod_cast hr1
    have h1 : (r : ℝ) ≤ exceptions b x d n := by
      exact_mod_cast (reach d r).trans (mono d (by rw [mul_comm]; omega))
    have h2 : Real.logb 2 n < (r + 1 : ℕ) + Real.logb 2 D' := by
      have := Real.logb_lt_logb (b := 2) (by norm_num) hn0 hr2
      rwa [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one] at this
    push_cast at h2
    linarith

/-! ## The examples -/

/-- Positions `n₀ = 2`, `n_{j+1} = 2 n_j + 1` or `2 n_j + 2`, counted from one. -/
def pos (e : ℕ → Bool) : ℕ → ℕ
  | 0 => 2
  | j + 1 => 2 * pos e j + 1 + (e j).toNat

theorem pos_lower (e : ℕ → Bool) (j : ℕ) : 2 * 2 ^ j ≤ pos e j := by
  induction j with
  | zero => simp [pos]
  | succ j ih => rw [pos, pow_succ]; omega

theorem pos_upper (e : ℕ → Bool) (j : ℕ) : pos e j + 2 ≤ 4 * 2 ^ j := by
  induction j with
  | zero => simp [pos]
  | succ j ih => have := Bool.toNat_le (e j); rw [pos, pow_succ]; omega

theorem pos_lt_succ (e : ℕ → Bool) (j : ℕ) : pos e j < pos e (j + 1) := by rw [pos]; omega

theorem pos_strictMono (e : ℕ → Bool) : StrictMono (pos e) := strictMono_nat_of_lt_succ (pos_lt_succ e)

theorem pos_injective : Function.Injective pos := by
  intro e e' h
  funext j
  have h1 := congrFun h j
  have h2 := congrFun h (j + 1)
  rw [pos, pos, h1] at h2
  have h3 : (e j).toNat = (e' j).toNat := by omega
  revert h3
  cases e j <;> cases e' j <;> simp

/-- The zero-based index `i` is one of the marked positions. -/
def Marked (e : ℕ → Bool) (i : ℕ) : Prop := ∃ j, pos e j = i + 1

theorem marked_pos (e : ℕ → Bool) (j : ℕ) : Marked e (pos e j - 1) :=
  ⟨j, by have := pos_lower e j; have : 0 < 2 ^ j := by positivity
         omega⟩

theorem not_marked {e : ℕ → Bool} {j i : ℕ} (h1 : pos e j ≤ i) (h2 : i + 1 < pos e (j + 1)) :
    ¬ Marked e i := by
  rintro ⟨l, hl⟩
  have a : pos e j < pos e l := by omega
  have b : pos e l < pos e (j + 1) := by omega
  have := (pos_strictMono e).lt_iff_lt.1 a
  have := (pos_strictMono e).lt_iff_lt.1 b
  omega

theorem not_marked_zero (e : ℕ → Bool) : ¬ Marked e 0 := by
  rintro ⟨l, hl⟩
  have := pos_lower e l
  have : 0 < 2 ^ l := by positivity
  omega

/-- Sums over marked positions change only at the positions `pos e j`. -/
theorem sum_marked {A : Type*} [AddCommMonoid A] (e : ℕ → Bool) (g : ℕ → A)
    (hg : ∀ i, ¬ Marked e i → g i = 0) (j : ℕ) :
    ∀ n, pos e j ≤ n → n < pos e (j + 1) →
      ∑ i ∈ range n, g i = ∑ l ∈ range (j + 1), g (pos e l - 1) := by
  have run : ∀ j n, pos e j ≤ n → n < pos e (j + 1) →
      ∑ i ∈ range n, g i = ∑ i ∈ range (pos e j), g i := by
    intro j n h1
    induction n, h1 using Nat.le_induction with
    | base => intro _; rfl
    | succ n hn ih =>
      intro h2
      rw [sum_range_succ, ih (by omega), hg n (not_marked hn h2), add_zero]
  induction j with
  | zero =>
    intro n h1 h2
    rw [run 0 n h1 h2]
    simp [pos, sum_range_succ, hg 0 (not_marked_zero e)]
  | succ j ih =>
    intro n h1 h2
    have h3 := pos_lt_succ e j
    rw [run (j + 1) n h1 h2, sum_range_succ _ (j + 1), ← ih (pos e (j + 1) - 1) (by omega) (by omega)]
    conv_lhs => rw [show pos e (j + 1) = pos e (j + 1) - 1 + 1 by omega, sum_range_succ]

/-- Numerators of the folded fractions. -/
def num (b : ℕ) (s : ℤ) (e : ℕ → Bool) : ℕ → ℤ
  | 0 => s
  | j + 1 => (b : ℤ) ^ (1 + (e j).toNat) * num b s e j * (b : ℤ) ^ pos e j + s

theorem num_div (b : ℕ) (hb : 2 ≤ b) (s : ℤ) (e : ℕ → Bool) (j : ℕ) :
    (num b s e j : ℝ) / ((b : ℝ) ^ pos e j) = ∑ l ∈ range (j + 1), (s : ℝ) * ((b : ℝ) ^ pos e l)⁻¹ := by
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  induction j with
  | zero => simp [num, pos, div_eq_mul_inv]
  | succ j ih =>
    rw [sum_range_succ, ← ih, num]
    have : pos e (j + 1) = (1 + (e j).toNat) + pos e j + pos e j := by rw [pos]; ring
    rw [this]
    push_cast
    rw [pow_add _ _ (pos e j), pow_add _ _ (pos e j)]
    field_simp

theorem fold_num (b : ℕ) (hb : 2 ≤ b) {s : ℤ} (hs : s = 1 ∨ s = -1) (e : ℕ → Bool) (j : ℕ) :
    Fold (16 * (b : ℤ) ^ 2) (num b s e j) ((b : ℤ) ^ pos e j) := by
  have hbZ : (2 : ℤ) ≤ b := by exact_mod_cast hb
  have hb2 : (4 : ℤ) ≤ (b : ℤ) ^ 2 := by nlinarith
  induction j with
  | zero => exact fold_base hb2 hs
  | succ j ih =>
    have e1 : (b : ℤ) ^ pos e (j + 1) = (b : ℤ) ^ (1 + (e j).toNat) * ((b : ℤ) ^ pos e j) ^ 2 := by
      rw [← pow_mul, ← pow_add, pos]; congr 1; ring
    rw [e1, num]
    refine ih.step (by linarith) ?_ ?_ ?_ hs
    · have : (b : ℤ) ^ (1 + (e j).toNat) ≤ (b : ℤ) ^ 2 :=
        pow_le_pow_right₀ (by linarith) (by have := Bool.toNat_le (e j); omega)
      linarith
    · have : (b : ℤ) ^ 2 ≤ (b : ℤ) ^ pos e j :=
        pow_le_pow_right₀ (by linarith) (by
          have := pos_lower e j; have : 0 < 2 ^ j := by positivity
          omega)
      linarith
    · calc (2 : ℤ) ≤ (b : ℤ) ^ 1 := by simpa using hbZ
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)

/-- Translation by the rational `r / s` costs a factor `s²`. -/
theorem Bad.add_rat {c y : ℝ} (h : Bad c y) (r : ℤ) (s : ℕ) (hs : 1 ≤ s) :
    Bad (c / (s : ℝ) ^ 2) (y + r / s) := by
  intro q hq a
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have := h (q * s) (Nat.mul_pos hq hs) (a * s - q * r)
  rw [div_le_iff₀ (by positivity)]
  refine this.trans (le_of_eq ?_)
  have e : ((q * s : ℕ) : ℝ) * y - ((a * s - q * r : ℤ) : ℝ) = s * (q * (y + r / s) - a) := by
    push_cast; field_simp; ring
  rw [e, abs_mul, abs_of_pos hs0]
  push_cast; ring

open Classical in
/-- The digit string equal to `d'` at the marked positions and to `d` elsewhere. -/
noncomputable def foldDigits {b : ℕ} (d d' : Fin b) (e : ℕ → Bool) (i : ℕ) : Fin b :=
  if Marked e i then d' else d

theorem bad_foldDigits {b : ℕ} (hb : 2 ≤ b) (d d' : Fin b) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hd : ((d' : ℕ) : ℤ) = (d : ℕ) + s) (e : ℕ → Bool) :
    Bad (1 / (16 * (b : ℝ) ^ 2) / ((b : ℝ) - 1) ^ 2) (Real.ofDigits (foldDigits d d' e)) := by
  classical
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  set f := foldDigits d d' e with hf
  have hpos : Tendsto (pos e) atTop atTop := (pos_strictMono e).tendsto_atTop
  have hlim : Tendsto (fun j => (num b s e j : ℝ) / (((b : ℤ) ^ pos e j : ℤ) : ℝ)) atTop
      (𝓝 (Real.ofDigits f - (d : ℝ) / ((b : ℝ) - 1))) := by
    rw [← ofDigits_const hb d]
    have h1 : Tendsto (fun n => ∑ i ∈ range n, Real.ofDigitsTerm f i) atTop (𝓝 (Real.ofDigits f)) :=
      Real.summable_ofDigitsTerm.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun n => ∑ i ∈ range n, Real.ofDigitsTerm (fun _ : ℕ => d) i) atTop
        (𝓝 (Real.ofDigits (fun _ : ℕ => d))) :=
      Real.summable_ofDigitsTerm.hasSum.tendsto_sum_nat
    refine ((h1.sub h2).comp hpos).congr fun j => ?_
    simp only [Function.comp_apply]
    push_cast
    rw [num_div b hb, ← sum_sub_distrib, sum_marked e _ ?_ j _ le_rfl (pos_lt_succ e j)]
    · refine sum_congr rfl fun l _ => ?_
      have hp : pos e l - 1 + 1 = pos e l := by
        have := pos_lower e l; have : 0 < 2 ^ l := by positivity
        omega
      have hdR : ((d' : ℕ) : ℝ) = (d : ℕ) + s := by exact_mod_cast hd
      simp only [Real.ofDigitsTerm, hf, foldDigits, ite_eq_left (marked_pos e l), hp, hdR]
      ring
    · intro i hi
      simp [Real.ofDigitsTerm, hf, foldDigits, ite_eq_right hi]
  have hbZ : (2 : ℤ) ≤ b := by exact_mod_cast hb
  have hQ : Tendsto (fun j => (b : ℤ) ^ pos e j) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith)).comp hpos
  have := (bad_of_fold (by nlinarith) hQ (fold_num b hb hs e) hlim).add_rat (d : ℕ) (b - 1) (by omega)
  push_cast [Nat.cast_sub (show 1 ≤ b by omega)] at this
  simpa using this

theorem exceptions_foldDigits {b : ℕ} [NeZero b] {d d' : Fin b} (hd : d' ≠ d) (e : ℕ → Bool)
    {x : ℝ} (hx : Real.digits x b = foldDigits d d' e) (n : ℕ) (hn : 1 ≤ n) :
    |(exceptions b x d n : ℝ) - Real.logb 2 n| ≤ 2 := by
  classical
  have hc : exceptions b x d n = ∑ i ∈ range n, if Marked e i then 1 else 0 := by
    rw [exceptions, card_filter]
    refine sum_congr rfl fun i _ => ?_
    rw [hx, foldDigits]
    split_ifs <;> simp_all
  by_cases h2 : n < 2
  · obtain rfl : n = 1 := by omega
    rw [hc, sum_range_one, ite_eq_right (not_marked_zero e)]; simp
  · obtain ⟨j, hj1, hj2⟩ : ∃ j, pos e j ≤ n ∧ n < pos e (j + 1) := by
      have hex : ∃ j, n < pos e j := ⟨n, by
        have := pos_lower e n; have := Nat.lt_two_pow_self (n := n); omega⟩
      obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := by
        refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
        have := Nat.find_spec hex
        rw [h0, pos] at this; omega
      exact ⟨j, by simpa using Nat.find_min hex (m := j) (by omega), hj ▸ Nat.find_spec hex⟩
    rw [sum_marked e _ (fun i hi => ite_eq_right hi) j n hj1 hj2] at hc
    simp only [marked_pos, ite_true, sum_const, card_range, smul_eq_mul, mul_one] at hc
    have l1 := (pos_lower e j).trans hj1
    have l2 : n < 2 ^ (j + 3) := by have := pos_upper e (j + 1); rw [pow_succ] at this ⊢; rw [pow_succ]; omega
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have a1 : ((j + 1 : ℕ) : ℝ) ≤ Real.logb 2 n := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hn0, Real.rpow_natCast, pow_succ']
      exact_mod_cast l1
    have a2 : Real.logb 2 n < (j + 3 : ℕ) := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) hn0, Real.rpow_natCast]
      exact_mod_cast l2
    rw [hc, abs_le]
    push_cast at a1 a2 ⊢
    constructor <;> linarith

/-- **Uncountably many sharp examples.** For every digit `d`, uncountably many `x` are badly
approximable with the explicit constant below and have `log₂ n + O(1)` exceptions to `d` among
their first `n` digits, with error at most `2`. -/
theorem uncountable_examples {b : ℕ} [NeZero b] (hb : 2 ≤ b) (d : Fin b) :
    ¬ {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ Bad (1 / (16 * (b : ℝ) ^ 2 * ((b : ℝ) - 1) ^ 2)) x ∧
      ∀ n : ℕ, 1 ≤ n → |((n : ℝ) - digitCount b x d n) - Real.logb 2 n| ≤ 2}.Countable := by
  classical
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  obtain ⟨d', s, hs, hd⟩ : ∃ (d' : Fin b) (s : ℤ), (s = 1 ∨ s = -1) ∧
      ((d' : ℕ) : ℤ) = (d : ℕ) + s := by
    have := d.isLt
    by_cases h : (d : ℕ) + 1 < b
    · exact ⟨⟨d + 1, h⟩, 1, Or.inl rfl, by simp⟩
    · exact ⟨⟨d - 1, by omega⟩, -1, Or.inr rfl, by push_cast [Nat.cast_sub (show 1 ≤ (d : ℕ) by omega)]; ring⟩
  have hne : d' ≠ d := by
    rintro rfl
    rcases hs with rfl | rfl <;> omega
  have hbad := bad_foldDigits hb d d' hs hd
  have hc0 : 0 < 1 / (16 * (b : ℝ) ^ 2) / ((b : ℝ) - 1) ^ 2 := by
    have : (0 : ℝ) < (b : ℝ) - 1 := by linarith
    positivity
  have hdig := fun e => digits_ofDigits_of_irrational hb _ ((hbad e).irrational hc0)
  have hinj : Function.Injective fun e => Real.ofDigits (foldDigits d d' e) := by
    intro e e' h
    have h1 : foldDigits d d' e = foldDigits d d' e' := by
      rw [← (hdig e).1, ← (hdig e').1]; exact congrArg (Real.digits · b) h
    have h2 : ∀ i, Marked e i ↔ Marked e' i := by
      intro i
      have := congrFun h1 i
      simp only [foldDigits] at this
      split_ifs at this <;> simp_all
    have sub : ∀ e e' : ℕ → Bool, (∀ i, Marked e i → Marked e' i) →
        Set.range (pos e) ⊆ Set.range (pos e') := by
      rintro e e' h _ ⟨j, rfl⟩
      obtain ⟨l, hl⟩ := h _ (marked_pos e j)
      refine ⟨l, hl.trans ?_⟩
      have := pos_lower e j; have : 0 < 2 ^ j := by positivity
      omega
    exact pos_injective (((pos_strictMono e).range_inj_of_wellFoundedLT (pos_strictMono e')).1
      ((sub e e' fun i => (h2 i).1).antisymm (sub e' e fun i => (h2 i).2)))
  intro hcount
  have hcant : ¬ Countable (ℕ → Bool) := by
    rw [← Cardinal.mk_le_aleph0_iff, not_le]
    simpa using Cardinal.cantor Cardinal.aleph0
  apply hcant
  have : (Set.range fun e => Real.ofDigits (foldDigits d d' e)).Countable := by
    refine hcount.mono ?_
    rintro _ ⟨e, rfl⟩
    refine ⟨(hdig e).2, ?_, fun n hn => ?_⟩
    · rw [← div_div]; exact hbad e
    · rw [← exceptions_eq]; exact exceptions_foldDigits hne e (hdig e).1 n hn
  rw [Set.countable_iff_exists_injective] at this
  obtain ⟨φ, hφ⟩ := this
  exact ⟨⟨fun e => φ ⟨_, e, rfl⟩, fun e e' h => hinj (Subtype.ext_iff.1 (hφ h))⟩⟩

end BugeaudDigitFrequencies
