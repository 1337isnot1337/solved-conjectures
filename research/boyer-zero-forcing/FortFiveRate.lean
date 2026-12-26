import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A cubic loss bound for the five-neighbour alteration

We use the correction for sampling without replacement in Cinna Davis's
`minimum-degree.md`. For a sample of size `⌈6k/5⌉`, we bound the expected
number of removals by the excess sample size times `(5k/(2n))³`.
-/

namespace Boyer

/-- Count samples containing a marked vertex and all but at most one of five
designated neighbours, clearing the falling-factorial denominator. -/
private theorem sample_count {n l : ℕ} (hl : 6 ≤ l) (hln : l ≤ n) :
    ((n - 6).choose (l - 6) + 5 * (n - 6).choose (l - 5)) *
      ((n - 5) * n.descFactorial 5) =
    n.choose l * l.descFactorial 5 * (l - 5 + 5 * (n - l)) := by
  have h₀ := Nat.add_one_mul_choose_eq (n - 6) (l - 6)
  rw [show n - 6 + 1 = n - 5 by omega, show l - 6 + 1 = l - 5 by omega] at h₀
  have h₁ := Nat.choose_mul_succ_eq (n - 6) (l - 5)
  rw [show n - 6 + 1 = n - 5 by omega, show n - 5 - (l - 5) = n - l by omega] at h₁
  have he : n.choose l * l.descFactorial 5 =
      n.descFactorial 5 * (n - 5).choose (l - 5) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
      mul_left_comm, Nat.choose_mul (show 5 ≤ l by omega), mul_assoc]
  calc
    _ = ((n - 5) * (n - 6).choose (l - 6) +
          5 * ((n - 6).choose (l - 5) * (n - 5))) * n.descFactorial 5 := by ring
    _ = _ := by rw [h₀, h₁, he]; ring

/-- The correction accumulates one new summand at each draw. -/
private theorem correction_step {n l i a : ℝ} (hl : 0 < l) (hln : l ≤ n)
    (hi : 0 ≤ i) (ha : 0 ≤ a) :
    (l - i) * (1 + (a + i) * ((n - l) / (n * l))) ≤
      (n - i) * (l / n) * (1 + a * ((n - l) / (n * l))) := by
  have hn := hl.trans_le hln
  have hh := sub_nonneg.mpr hln
  have h : 0 ≤ i * (n - l) * (i * n + a * (n - l)) := by positivity
  field_simp
  linarith only [h]

private theorem correction_product {n l : ℕ} (hl : 0 < l) (hln : l ≤ n)
    (i : ℕ) (hi : i ≤ l) :
    (l.descFactorial i : ℝ) * (1 + (i.choose 2 : ℝ) *
      (((n : ℝ) - l) / (n * (l : ℝ)))) ≤
    (n.descFactorial i : ℝ) * ((l : ℝ) / n) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hil : i ≤ l := by omega
    have hin : i ≤ n := hil.trans hln
    have step := correction_step (n := n) (l := l) (i := i) (a := i.choose 2)
      (by exact_mod_cast hl) (by exact_mod_cast hln) (by positivity) (by positivity)
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.choose_succ_succ,
      Nat.choose_one_right, add_comm i, pow_succ]
    push_cast [Nat.cast_sub hil, Nat.cast_sub hin]
    calc
      _ = (l.descFactorial i : ℝ) * (((l : ℝ) - i) *
            (1 + (↑(i.choose 2) + (i : ℝ)) * (((n : ℝ) - l) / (n * (l : ℝ))))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left step (by positivity)
      _ = ((n : ℝ) - i) * ((l : ℝ) / n) * (↑(l.descFactorial i) *
            (1 + (i.choose 2 : ℝ) * (((n : ℝ) - l) / (n * (l : ℝ))))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hil)
        (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hin)) (by positivity))
      _ = _ := by ring

private theorem correction_finish {n l : ℝ} (hn : 10 ≤ n) (hl : 0 < l) (ho : 8 * l ≤ 5 * n) :
    l - 5 + 5 * (n - l) ≤
    (1 + 10 * ((n - l) / (n * l))) * (n - 5) * (5 - 4 * (l / n)) := by
  have hn' : 0 < n := by linarith
  have hh : 0 ≤ n - l := by linarith
  have hcond : 2 * n * l ≤ (n - 5) * (5 * n - 4 * l) := by
    calc
      _ = (n / 2) * (4 * l) := by ring
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have h := mul_nonneg hh (sub_nonneg.mpr hcond)
  field_simp
  linarith only [h]

/-- The without-replacement correction dominates the finite denominator loss. -/
private theorem sample_estimate {n l : ℕ} (hn : 10 ≤ n) (hl : 6 ≤ l) (ho : 8 * l ≤ 5 * n) :
    (((n - 6).choose (l - 6) + 5 * (n - 6).choose (l - 5) : ℕ) : ℝ) ≤
      (n.choose l : ℝ) * ((l : ℝ) / n) ^ 5 * (5 - 4 * ((l : ℝ) / n)) := by
  have hln : l ≤ n := by omega
  have hprod := correction_product (show 0 < l by omega) hln 5 (by omega)
  rw [show Nat.choose 5 2 = 10 by decide] at hprod
  have hfix := correction_finish (n := n) (l := l) (by exact_mod_cast hn)
    (by exact_mod_cast (show 0 < l by omega)) (by exact_mod_cast ho)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx : (l : ℝ) / n ≤ 1 := (div_le_iff₀ hn').mpr (by simpa using
    (show (l : ℝ) ≤ n by exact_mod_cast hln))
  have hm : 0 ≤ ((n : ℝ) - 5) * (5 - 4 * ((l : ℝ) / n)) :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show 5 ≤ n by omega)))
      (by linarith)
  have hd : 0 < (n - 5) * n.descFactorial 5 :=
    Nat.mul_pos (by omega) (Nat.descFactorial_pos.mpr (by omega))
  apply le_of_mul_le_mul_right _ (show 0 < ((↑((n - 5) * n.descFactorial 5)) : ℝ) by
    exact_mod_cast hd)
  rw [← Nat.cast_mul, sample_count hl hln]
  push_cast [Nat.cast_sub (show 5 ≤ l by omega), Nat.cast_sub hln,
    Nat.cast_sub (show 5 ≤ n by omega)] at hprod ⊢
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hfix (by positivity)
    _ = (n.choose l : ℝ) * ((↑(l.descFactorial 5) *
          (1 + 10 * (((n : ℝ) - l) / (n * (l : ℝ))))) *
          (((n : ℝ) - 5) * (5 - 4 * ((l : ℝ) / n)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod hm) (by positivity)
    _ = _ := by ring

/-- For the density endpoint, put `t = a - 6/5`. Subtracting
`(16t + 7t²)(3/35 - t)` from the slack leaves only nonnegative coefficients. -/
private theorem five_endpoint {a : ℝ} (ha : 6 / 5 ≤ a) (hb : a ≤ 9 / 7) :
    a ^ 5 * (2 / 5) * (5 - 4 * (a * (2 / 5))) ≤ (5 / 2) ^ 3 * (a - 1) := by
  let t := a - 6 / 5
  have ht : 0 ≤ t := sub_nonneg.mpr ha
  have hu : 0 ≤ 3 / 35 - t := by unfold t; linarith
  have h := mul_nonneg (show 0 ≤ 16 * t + 7 * t ^ 2 by positivity) hu
  rw [show a = 6 / 5 + t by unfold t; ring]
  ring_nf at h ⊢
  linarith only [h, ht, sq_nonneg t, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5,
    pow_nonneg ht 6]

/-- After extracting four powers of the density, the remaining quadratic
is increasing up to the endpoint `p = 2/5`. -/
private theorem five_density {a p : ℝ} (ha : 6 / 5 ≤ a) (hb : a ≤ 9 / 7)
    (hp : 0 ≤ p) (hp' : p ≤ 2 / 5) :
    (a * p) ^ 5 * (5 - 4 * (a * p)) ≤ p ^ 4 * ((5 / 2) ^ 3 * (a - 1)) := by
  have ha' : 0 ≤ a := by linarith
  have h₁ : 0 ≤ 5 - 4 * a * (p + 2 / 5) := by
    linarith only [mul_le_mul hb (show p + 2 / 5 ≤ 4 / 5 by linarith)
      (by positivity) (by norm_num)]
  have h₂ : p * (5 - 4 * (a * p)) ≤ 2 / 5 * (5 - 4 * (a * (2 / 5))) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hp') h₁]
  calc
    _ = p ^ 4 * (a ^ 5 * (p * (5 - 4 * (a * p)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity))
      (by positivity)
    _ = p ^ 4 * (a ^ 5 * (2 / 5) * (5 - 4 * (a * (2 / 5)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (five_endpoint ha hb) (by positivity)

private theorem five_round {n k l : ℝ} (hk : 0 < k) (hp : 5 * k ≤ 2 * n)
    (hl₁ : 6 * k ≤ 5 * l) (hl₂ : 7 * l ≤ 9 * k) :
    n * ((l / n) ^ 5 * (5 - 4 * (l / n))) ≤ (5 * k / (2 * n)) ^ 3 * (l - k) := by
  have hn : 0 < n := by linarith
  have h := five_density (a := l / k) (p := k / n)
    (by field_simp; linarith) (by field_simp; linarith) (by positivity) (by field_simp; linarith)
  rw [show l / k * (k / n) = l / n by field_simp] at h
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left h hn.le
    _ = _ := by field_simp

/-- The expected number of removals is at most a cubic fraction of the
excess sample size. Here we multiply through by the number of samples. -/
theorem five_rate {n k l : ℕ} (hk : 7 ≤ k) (hp : 5 * k ≤ 2 * n) (hl : l = (6 * k + 4) / 5) :
    6 ≤ l ∧ k < l ∧ l < n ∧ 7 * l ≤ 9 * k ∧
    ((n * ((n - 6).choose (l - 6) + 5 * (n - 6).choose (l - 5)) : ℕ) : ℝ) ≤
      (n.choose l : ℝ) * (5 * (k : ℝ) / (2 * n)) ^ 3 * ((l : ℝ) - k) := by
  have hl₂ : 7 * l ≤ 9 * k := by
    by_cases h : 10 ≤ k
    · omega
    rcases (show k = 7 ∨ k = 8 ∨ k = 9 by omega) with rfl | rfl | rfl <;> omega
  refine ⟨by omega, by omega, by omega, hl₂, ?_⟩
  have h := sample_estimate (n := n) (l := l) (by omega) (by omega) (by omega)
  have r := five_round (n := n) (k := k) (l := l)
    (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast hp)
    (by exact_mod_cast (show 6 * k ≤ 5 * l by omega)) (by exact_mod_cast hl₂)
  rw [Nat.cast_mul]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (n.choose l : ℝ) * ((n : ℝ) * (((l : ℝ) / n) ^ 5 *
          (5 - 4 * ((l : ℝ) / n)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left r (by positivity)
    _ = _ := by ring

end Boyer
