import Conjectures.MatroidBasisMatching.Crossing
import Mathlib.Tactic.NormNum

/-!
# The transition range

For `p ≥ 3` and `n = p * r - 1 + h` with `1 ≤ h ≤ min (p - 2) ((p + 1) / 2)`, the sign of
`F_{t+1}(n) - F_t(n)` is the sign of a normalized quantity `D t s`, `s = r - t`.  It is monotone in
`t` and strictly decreasing in `s`, so consecutive differences change sign at most once, from
negative to positive.
-/

namespace MatroidBasisMatching

open Finset

/-- The written `X_b(t)`. -/
noncomputable def insideP (u : ℝ) (t b : ℕ) : ℝ :=
  ∏ i ∈ range b, (((t - i : ℕ) : ℝ) / ((t : ℝ) + i * u))

/-- The written `P_v(s)`. -/
noncomputable def outsideP (u a : ℝ) (s v : ℕ) : ℝ :=
  ∏ i ∈ Ico 1 v, (((s - i : ℕ) : ℝ) / ((s : ℝ) - a + i * u))

/-- The written `D(t, s)`, with `u = 1 / (p - 1)`. -/
noncomputable def normD (p : ℕ) (a : ℝ) (t s : ℕ) : ℝ :=
  (∑ b ∈ Icc 1 p, ∑ v ∈ Icc 1 p, (p.choose (b + v) : ℝ) * (1 / ((p : ℝ) - 1)) ^ (b + v) *
    insideP (1 / ((p : ℝ) - 1)) t b * outsideP (1 / ((p : ℝ) - 1)) a s v) - 1 + a / s

section Products

variable {u a : ℝ}

lemma insideP_le_one (hu : 0 ≤ u) (t b : ℕ) : insideP u t b ≤ 1 := by
  refine prod_le_one₀ (fun i _ => by positivity) fun i _ => ?_
  have h : ((t - i : ℕ) : ℝ) ≤ t := by exact_mod_cast Nat.sub_le _ _
  have : (0 : ℝ) ≤ i * u := by positivity
  exact div_le_one_of_le₀ (by linarith) (by positivity)

lemma insideP_mono (hu : 0 ≤ u) {t : ℕ} (ht : 1 ≤ t) (b : ℕ) :
    insideP u t b ≤ insideP u (t + 1) b := by
  refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  have h0 : (0 : ℝ) ≤ i * u := by positivity
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  rcases Nat.lt_or_ge t i with h | h
  · rw [Nat.sub_eq_zero_of_le h.le]; simp; positivity
  · rw [div_le_div_iff₀ (by linarith) (by push_cast; linarith), Nat.cast_sub h,
      Nat.cast_sub (by omega)]
    push_cast
    have : (0 : ℝ) ≤ i := by positivity
    nlinarith

/-- The factors of `P_v`. -/
lemma outside_factor (hu : 0 ≤ u) (ha1 : a < 1) {s i : ℕ}
    (hs : 1 ≤ s) (hi : 1 ≤ i) :
    0 ≤ ((s - i : ℕ) : ℝ) / ((s : ℝ) - a + i * u) ∧
    ((s - i : ℕ) : ℝ) / ((s : ℝ) - a + i * u) < 1 ∧
    ((s - i : ℕ) : ℝ) / ((s : ℝ) - a + i * u) ≤
      ((s + 1 - i : ℕ) : ℝ) / (((s + 1 : ℕ) : ℝ) - a + i * u) ∧
    ((s + 1 - i : ℕ) : ℝ) / (((s + 1 : ℕ) : ℝ) - a + i * u) -
      ((s - i : ℕ) : ℝ) / ((s : ℝ) - a + i * u) ≤
        (i * (1 + u) - a) / (((s : ℝ) - a + u) * ((s : ℝ) + 1 - a + u)) := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hiu : u ≤ i * u := by nlinarith
  have d1 : 0 < (s : ℝ) - a + i * u := by nlinarith
  have d2 : 0 < (s : ℝ) + 1 - a + i * u := by nlinarith
  have d3 : 0 < (s : ℝ) - a + u := by linarith
  have d4 : 0 < (s : ℝ) + 1 - a + u := by linarith
  have num : 0 < i * (1 + u) - a := by nlinarith
  push_cast
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_lt_one d1]
    rcases Nat.lt_or_ge s i with h | h
    · rw [Nat.sub_eq_zero_of_le h.le]; simpa using d1
    · rw [Nat.cast_sub h]; nlinarith
  rcases Nat.lt_or_ge s i with h | h
  · rw [Nat.sub_eq_zero_of_le h.le, Nat.sub_eq_zero_of_le (by omega)]
    simp only [Nat.cast_zero, zero_div, le_refl, sub_self, true_and]
    positivity
  · have e : ((s + 1 - i : ℕ) : ℝ) / ((s : ℝ) + 1 - a + i * u) -
        ((s - i : ℕ) : ℝ) / ((s : ℝ) - a + i * u) =
        (i * (1 + u) - a) / (((s : ℝ) - a + i * u) * ((s : ℝ) + 1 - a + i * u)) := by
      rw [Nat.cast_sub h, Nat.cast_sub (by omega), div_sub_div _ _ d2.ne' d1.ne',
        mul_comm ((s : ℝ) + 1 - a + i * u) ((s : ℝ) - a + i * u)]
      congr 1; push_cast; ring
    constructor
    · rw [← sub_nonneg, e]; positivity
    · rw [e]
      have : ((s : ℝ) - a + u) * ((s : ℝ) + 1 - a + u) ≤
          ((s : ℝ) - a + i * u) * ((s : ℝ) + 1 - a + i * u) := by gcongr
      exact div_le_div_of_nonneg_left num.le (by positivity) this

variable (hu : 0 ≤ u) (ha1 : a < 1)
include hu ha1

lemma outsideP_nonneg {s : ℕ} (hs : 1 ≤ s) (v : ℕ) : 0 ≤ outsideP u a s v :=
  prod_nonneg fun _ hi => (outside_factor hu ha1 hs (mem_Ico.1 hi).1).1

lemma outsideP_le_one {s : ℕ} (hs : 1 ≤ s) (v : ℕ) : outsideP u a s v ≤ 1 :=
  prod_le_one₀ (fun _ hi => (outside_factor hu ha1 hs (mem_Ico.1 hi).1).1)
    fun _ hi => (outside_factor hu ha1 hs (mem_Ico.1 hi).1).2.1.le

lemma outsideP_mono {s : ℕ} (hs : 1 ≤ s) (v : ℕ) : outsideP u a s v ≤ outsideP u a (s + 1) v :=
  prod_le_prod₀ (fun _ hi => (outside_factor hu ha1 hs (mem_Ico.1 hi).1).1)
    fun _ hi => (outside_factor hu ha1 hs (mem_Ico.1 hi).1).2.2.1

/-- Telescoping the change of `P_v`. -/
lemma outsideP_change {s : ℕ} (hs : 1 ≤ s) (v : ℕ) :
    outsideP u a (s + 1) v - outsideP u a s v ≤
      (∑ i ∈ Ico (1 : ℕ) v, ((i : ℝ) * (1 + u) - a)) / (((s : ℝ) - a + u) * ((s : ℝ) + 1 - a + u)) := by
  rcases Nat.lt_or_ge v 1 with h | h
  · simp [outsideP, show v = 0 by omega]
  induction v, h using Nat.le_induction with
  | base => simp [outsideP]
  | succ v hv ih =>
    obtain ⟨f0, f1, f2, f3⟩ := outside_factor hu ha1 hs hv
    have g1 := (outside_factor hu ha1 (s := s + 1) (by omega) hv).2.1
    have e1 := outsideP_nonneg hu ha1 hs v
    have e2 := outsideP_le_one hu ha1 hs v
    have e3 := outsideP_mono hu ha1 hs v
    rw [sum_Ico_succ_top hv, add_div]
    rw [outsideP, outsideP, prod_Ico_succ_top hv, prod_Ico_succ_top hv,
      ← outsideP, ← outsideP]
    nlinarith [mul_nonneg (sub_nonneg.2 e3) (sub_nonneg.2 g1.le),
      mul_nonneg (sub_nonneg.2 e2) (sub_nonneg.2 f2)]

/-- The change of `P_3` is strictly below the telescoped bound. -/
lemma outsideP_change_three {s : ℕ} (hs : 2 ≤ s) :
    outsideP u a (s + 1) 3 - outsideP u a s 3 <
      (∑ i ∈ Ico (1 : ℕ) 3, ((i : ℝ) * (1 + u) - a)) / (((s : ℝ) - a + u) * ((s : ℝ) + 1 - a + u)) := by
  have hs1 : 1 ≤ s := by omega
  have hc := outsideP_change hu ha1 hs1 2
  obtain ⟨f0, f1, f2, f3⟩ := outside_factor hu ha1 hs1 (show 1 ≤ 2 by omega)
  have g1 := (outside_factor hu ha1 (s := s + 1) (by omega) (show 1 ≤ 2 by omega)).2.1
  have e1 := outsideP_nonneg hu ha1 hs1 2
  have e2 := outsideP_le_one hu ha1 hs1 2
  have e3 : outsideP u a s 2 < outsideP u a (s + 1) 2 := by
    have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
    simp only [outsideP, Nat.Ico_succ_singleton, prod_singleton, Nat.cast_one, one_mul]
    rw [div_lt_div_iff₀ (by linarith) (by push_cast; linarith), Nat.cast_sub hs1,
      Nat.cast_sub (by omega)]
    push_cast; nlinarith
  rw [sum_Ico_succ_top (by omega : 1 ≤ 2), add_div]
  rw [outsideP, outsideP, prod_Ico_succ_top (by omega : 1 ≤ 2), prod_Ico_succ_top (by omega : 1 ≤ 2),
    ← outsideP, ← outsideP]
  nlinarith [mul_pos (sub_pos.2 e3) (sub_pos.2 g1),
    mul_nonneg (sub_nonneg.2 e2) (sub_nonneg.2 f2)]

end Products

section Weights

/-- The total weight of triples and larger blocks. -/
lemma tail_weight {p : ℕ} (hp : 3 ≤ p) :
    ∑ j ∈ Ico 3 (p + 1), (p.choose j : ℝ) * (1 / ((p : ℝ) - 1)) ^ j ≤ 2 / 9 := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  set u : ℝ := 1 / ((p : ℝ) - 1) with hu
  have hq : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hup : u * ((p : ℝ) - 1) = 1 := by rw [hu]; field_simp
  have hu0 : 0 < u := by rw [hu]; positivity
  have key : ∀ i, (p.choose (3 + i) : ℝ) * u ^ (3 + i) ≤ 1 / 6 * (1 / 4) ^ i := by
    intro i
    induction i with
    | zero =>
      have e1 : ((p.choose 3 : ℕ) : ℝ) * 6 = p * (p - 1) * (p - 2) := by
        obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
        have a1 := Nat.choose_succ_right_eq (k + 3) 2
        have a2 := Nat.choose_succ_right_eq (k + 3) 1
        have a1' : ((k + 3).choose 3 : ℝ) * 3 = (k + 3).choose 2 * (k + 1) := by
          exact_mod_cast a1
        have a2' : ((k + 3).choose 2 : ℝ) * 2 = (k + 3) * (k + 2) := by
          rw [Nat.choose_one_right] at a2; exact_mod_cast a2
        push_cast
        linear_combination 2 * a1' + (k + 1) * a2'
      have e2 : ((p.choose 3 : ℕ) : ℝ) * u ^ 3 = (1 - u ^ 2) / 6 := by
        have : (p : ℝ) * u = 1 + u := by linarith
        have h3 : ((p : ℝ) - 2) * u = 1 - u := by linarith
        calc _ = (((p.choose 3 : ℕ) : ℝ) * 6) * u ^ 3 / 6 := by ring
          _ = ((p : ℝ) * u) * (u * ((p : ℝ) - 1)) * (((p : ℝ) - 2) * u) / 6 := by rw [e1]; ring
          _ = _ := by rw [this, hup, h3]; ring
      simp only [add_zero, pow_zero, mul_one]
      rw [e2]; nlinarith [sq_nonneg u]
    | succ i ih =>
      have e := Nat.choose_succ_right_eq p (3 + i)
      have e' : (p.choose (3 + i + 1) : ℝ) * (i + 4) = p.choose (3 + i) * ((p - (3 + i) : ℕ) : ℝ) := by
        have : ((p.choose (3 + i + 1) * (3 + i + 1) : ℕ) : ℝ) =
          (p.choose (3 + i) * (p - (3 + i)) : ℕ) := by exact_mod_cast e
        push_cast at this; rw [← this]; ring
      have hi : (0 : ℝ) ≤ i := by positivity
      have hr : ((p - (3 + i) : ℕ) : ℝ) * u ≤ 1 := by
        rw [← hup, mul_comm u]
        gcongr
        rcases Nat.lt_or_ge p (3 + i) with h | h
        · rw [Nat.sub_eq_zero_of_le h.le]; simpa using hq.le
        · rw [Nat.cast_sub h]; push_cast; linarith
      have h0 : (0 : ℝ) ≤ (p.choose (3 + i) : ℝ) * u ^ (3 + i) := by positivity
      have h1 : (p.choose (3 + i + 1) : ℝ) * u ^ (3 + i + 1) * (i + 4) ≤
          (p.choose (3 + i) : ℝ) * u ^ (3 + i) := by
        calc _ = ((p.choose (3 + i + 1) : ℝ) * (i + 4)) * u ^ (3 + i) * u := by ring
          _ = ((p.choose (3 + i) : ℝ) * u ^ (3 + i)) * (((p - (3 + i) : ℕ) : ℝ) * u) := by
              rw [e']; ring
          _ ≤ _ := mul_le_of_le_one_right h0 hr
      have h2 : (0 : ℝ) ≤ (p.choose (3 + i + 1) : ℝ) * u ^ (3 + i + 1) := by positivity
      rw [← add_assoc, pow_succ (1 / 4 : ℝ)]
      nlinarith
  rw [sum_Ico_eq_sum_range]
  refine (sum_le_sum fun i _ => key i).trans ?_
  rw [← mul_sum]
  have : ∀ k, ∑ i ∈ range k, (1 / 4 : ℝ) ^ i = 4 / 3 * (1 - (1 / 4) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [this]
  have : (0 : ℝ) ≤ (1 / 4) ^ (p + 1 - 3) := by positivity
  linarith

/-- The two binomial sums of the written proof, in the combination that is used. -/
lemma weighted_change {p : ℕ} (hp : 3 ≤ p) (a : ℝ) :
    ∑ j ∈ range (p + 1), (p.choose j : ℝ) * (1 / ((p : ℝ) - 1)) ^ j *
      ∑ v ∈ Ico 1 j, ∑ i ∈ Ico 1 v, ((i : ℝ) * (1 + 1 / ((p : ℝ) - 1)) - a) =
    (1 - 1 / ((p : ℝ) - 1)) * (1 + 1 / ((p : ℝ) - 1)) ^ (p - 1) / 6 -
      a * ((1 + 1 / ((p : ℝ) - 1)) ^ (p - 1) / 2 - 1) := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  set u : ℝ := 1 / ((p : ℝ) - 1) with hu
  have hq : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hup : u * ((p : ℝ) - 1) = 1 := by rw [hu]; field_simp
  have inner : ∀ v : ℕ, ∑ i ∈ Ico 1 v, ((i : ℝ) * (1 + u) - a) =
      (1 + u) * v.choose 2 - a * ((v : ℝ) - 1 + if v = 0 then 1 else 0) := by
    intro v
    rcases v with _ | v
    · simp
    induction v with
    | zero => simp
    | succ v ih =>
      rw [sum_Ico_succ_top (by omega), ih, Nat.choose_succ_succ (v + 1) 1]
      simp only [Nat.choose_one_right]
      push_cast; simp; ring
  have outer : ∀ j : ℕ, ∑ v ∈ Ico 1 j, ∑ i ∈ Ico 1 v, ((i : ℝ) * (1 + u) - a) =
      (1 + u) * j.choose 3 - a * ((j.choose 2 : ℝ) - j.choose 1 + j.choose 0 -
        if j = 0 then 1 else 0) := by
    intro j
    rcases j with _ | j
    · simp
    induction j with
    | zero => simp [show Nat.choose 1 3 = 0 from rfl]
    | succ j ih =>
      rw [sum_Ico_succ_top (by omega), ih, inner, Nat.choose_succ_succ (j + 1) 2,
        Nat.choose_succ_succ (j + 1) 1]
      simp only [Nat.choose_one_right, Nat.choose_zero_right]
      push_cast; simp; ring
  have e : ∀ j ∈ range (p + 1), (p.choose j : ℝ) * u ^ j *
      ∑ v ∈ Ico 1 j, ∑ i ∈ Ico 1 v, ((i : ℝ) * (1 + u) - a) =
      (1 + u) * ((p.choose j : ℝ) * u ^ j * j.choose 3) -
      a * ((p.choose j : ℝ) * u ^ j * j.choose 2) + a * ((p.choose j : ℝ) * u ^ j * j.choose 1) -
      a * ((p.choose j : ℝ) * u ^ j * j.choose 0) + if j = 0 then a else 0 := by
    intro j _
    rw [outer]
    split_ifs with h
    · subst h; simp
    · ring
  rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, binom_moment p 3 hp, binom_moment p 2 (by omega),
    binom_moment p 1 (by omega), binom_moment p 0 (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
  have a1 := Nat.choose_succ_right_eq (k + 3) 2
  have a2 := Nat.choose_succ_right_eq (k + 3) 1
  have a1' : ((k + 3).choose 3 : ℝ) * 3 = (k + 3).choose 2 * (k + 1) := by exact_mod_cast a1
  have a2' : ((k + 3).choose 2 : ℝ) * 2 = (k + 3) * (k + 2) := by
    rw [Nat.choose_one_right] at a2; exact_mod_cast a2
  have hk : (k : ℝ) * u = 1 - 2 * u := by push_cast at hup; linarith
  have b2 : ((k + 3).choose 2 : ℝ) * u ^ 2 = (1 + u) / 2 := by
    calc _ = ((k + 3).choose 2 * 2 : ℝ) * u ^ 2 / 2 := by ring
      _ = ((k * u + 3 * u) * (k * u + 2 * u)) / 2 := by rw [a2']; ring
      _ = _ := by rw [hk]; ring
  have b3 : ((k + 3).choose 3 : ℝ) * u ^ 3 = (1 + u) * (1 - u) / 6 := by
    calc _ = ((k + 3).choose 3 * 3 : ℝ) * u ^ 3 / 3 := by ring
      _ = ((k + 3).choose 2 * u ^ 2) * (k * u + u) / 3 := by rw [a1']; ring
      _ = _ := by rw [b2, hk]; ring
  have b1 : ((k + 3).choose 1 : ℝ) * u ^ 1 = 1 + u := by
    rw [Nat.choose_one_right]; push_cast; linarith
  rw [b2, b3, b1, sum_ite_eq' (range (k + 3 + 1)) 0 (fun _ => a), ite_eq_left (by simp),
    show k + 3 - 3 = k by omega, show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero]
  ring

/-- `V = (1 + 1 / (p - 1)) ^ (p - 1)` exceeds `2 + (1 - u) / 2`. -/
lemma V_lower {p : ℕ} (hp : 3 ≤ p) :
    2 + (1 - 1 / ((p : ℝ) - 1)) / 2 ≤ (1 + 1 / ((p : ℝ) - 1)) ^ (p - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
  push_cast
  rw [show (k : ℝ) + 3 - 1 = k + 2 by ring]
  set u : ℝ := 1 / ((k : ℝ) + 2) with hu
  have hup : (k : ℝ) * u = 1 - 2 * u := by rw [hu]; field_simp; ring
  have hu0 : 0 < u := by rw [hu]; positivity
  rw [add_comm (1 : ℝ) u, add_pow]
  have hsub : range 3 ⊆ range (k + 2 + 1) := range_subset_range.2 (by omega)
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by positivity)
  have a2 := Nat.choose_succ_right_eq (k + 2) 1
  have a2' : ((k + 2).choose 2 : ℝ) * 2 = (k + 2) * (k + 1) := by
    rw [Nat.choose_one_right] at a2; exact_mod_cast a2
  have b2 : u ^ 2 * ((k + 2).choose 2 : ℝ) = (1 - u) / 2 := by
    calc _ = ((k + 2).choose 2 * 2 : ℝ) * u ^ 2 / 2 := by ring
      _ = ((k * u + 2 * u) * (k * u + u)) / 2 := by rw [a2']; ring
      _ = _ := by rw [hup]; ring
  simp only [sum_range_succ, range_zero, sum_empty, one_pow, mul_one, pow_zero, pow_one,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, zero_add, b2]
  push_cast
  linarith

/-- The written inequality (2). -/
lemma inequality_two {u a V : ℝ} (hu : 0 < u) (hau : u ≤ a) (ha2 : 1 / 2 - u ≤ a) (ha1 : a ≤ 1)
    (hV : 2 + (1 - u) / 2 ≤ V) : a * (a - u) * (5 - a + u) ≤ (3 * a - 1 + u) * V := by
  have hc : 0 ≤ 3 * a - 1 + u := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hV hc)
  rcases le_total (1 / 4) u with h | h
  · have hz : 0 ≤ a - u := by linarith
    have h1 : a * (a - u) * (5 - a + u) ≤ 1 * (a - u) * 5 := by
      have : (a - u) * (5 - a + u) ≤ (a - u) * 5 := by gcongr; linarith
      nlinarith [mul_nonneg hz (by linarith : (0 : ℝ) ≤ 5 - a + u)]
    nlinarith
  · obtain ⟨y, rfl⟩ : ∃ y, a = 1 / 2 - u + y := ⟨a - 1 / 2 + u, by ring⟩
    have hy : 0 ≤ y := by linarith
    have hz : 0 ≤ 1 / 2 - 2 * u + y := by linarith
    have h1 : (1 / 2 - u + y) * (9 / 2 + 2 * u - y) ≤ 9 / 4 + 19 / 4 * y := by nlinarith
    have h2 : (1 / 2 - 2 * u + y) * (9 / 4 + 19 / 4 * y) ≤
        9 / 4 * (1 / 2 - 2 * u + y) + 19 / 4 * y := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h1 hz
    have h4 : (1 / 2 - 2 * u + y + 2 * y) * (19 / 8) ≤
        (3 * (1 / 2 - u + y) - 1 + u) * (2 + (1 - u) / 2) := by
      have : (1 / 2 - 2 * u + y + 2 * y) = 3 * (1 / 2 - u + y) - 1 + u := by ring
      rw [this]; gcongr; linarith
    nlinarith

end Weights

end MatroidBasisMatching
