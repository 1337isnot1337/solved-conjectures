import Conjectures.BscReliability.Pair
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Central binomial estimates and the binomial tail above one half

`cb j = C(2j, j) / 4^j` satisfies `1/(2√j) ≤ cb j` (for `j ≥ 1`) and `cb j ≤ 1/√(2j+1)`.
The upper tail `Pr(Bin(l,p) ≥ l/2)` is at most `(1-p)/(1-2p) · z^l / √l` for `0 < p < 1/2`.
-/

namespace BscReliability

open Finset

/-- The normalized central binomial coefficient `C(2j,j)/4^j`. -/
noncomputable def cb (j : ℕ) : ℝ := ((2 * j).choose j : ℝ) / 4 ^ j

lemma cb_nonneg (j : ℕ) : 0 ≤ cb j := by unfold cb; positivity

lemma cb_succ (j : ℕ) : cb (j + 1) = cb j * (2 * j + 1) / (2 * j + 2) := by
  have h := Nat.succ_mul_centralBinom_succ j
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  have hr : ((j : ℝ) + 1) * ((2 * (j + 1)).choose (j + 1) : ℝ) =
      2 * (2 * j + 1) * ((2 * j).choose j : ℝ) := by exact_mod_cast h
  unfold cb
  have hj : (0 : ℝ) < j + 1 := by positivity
  rw [show ((2 * (j + 1)).choose (j + 1) : ℝ) = 2 * (2 * j + 1) * ((2 * j).choose j : ℝ) / (j + 1)
    by rw [← hr]; field_simp]
  field_simp
  ring

/-- `cb j ^ 2 ≥ 1/(4j)` for `j ≥ 1`. -/
lemma cb_sq_lower {j : ℕ} (hj : 1 ≤ j) : 1 / (4 * j) ≤ cb j ^ 2 := by
  induction j, hj using Nat.le_induction with
  | base => simp [cb]; norm_num
  | succ k hk ih =>
    rw [cb_succ, div_pow, mul_pow]
    have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right ih (by positivity : (0 : ℝ) ≤ (2 * k + 1) ^ 2)
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at this
    push_cast
    nlinarith

/-- `cb j ^ 2 ≤ 1/(2j+1)`. -/
lemma cb_sq_upper (j : ℕ) : cb j ^ 2 ≤ 1 / (2 * j + 1) := by
  induction j with
  | zero => simp [cb]
  | succ k ih =>
    rw [cb_succ, div_pow, mul_pow]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right ih (by positivity : (0 : ℝ) ≤ (2 * k + 1) ^ 2)
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at this
    push_cast
    nlinarith

/-- The lower estimate `C(2j,j)/4^j ≥ 1/(2√j)` for `j ≥ 1`. -/
theorem cb_lower {j : ℕ} (hj : 1 ≤ j) : 1 / (2 * Real.sqrt j) ≤ cb j := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hs : 0 < Real.sqrt j := Real.sqrt_pos.2 hj0
  rw [div_le_iff₀ (by positivity)]
  have h := cb_sq_lower hj
  have hsq : Real.sqrt j ^ 2 = j := Real.sq_sqrt hj0.le
  rw [div_le_iff₀ (by positivity)] at h
  have hx : (cb j * (2 * Real.sqrt j)) ^ 2 = 4 * j * cb j ^ 2 := by
    rw [mul_pow, mul_pow, hsq]; ring
  have hx0 : 0 ≤ cb j * (2 * Real.sqrt j) := mul_nonneg (cb_nonneg j) (by positivity)
  nlinarith [hx, h, hx0]

/-- The upper estimate `C(2j,j)/4^j ≤ 1/√(2j+1)`. -/
theorem cb_upper (j : ℕ) : cb j ≤ 1 / Real.sqrt (2 * j + 1) := by
  have hs : 0 < Real.sqrt (2 * j + 1) := Real.sqrt_pos.2 (by positivity)
  rw [le_div_iff₀ hs]
  have h := cb_sq_upper j
  have hsq : Real.sqrt (2 * j + 1) ^ 2 = 2 * j + 1 := Real.sq_sqrt (by positivity)
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith [cb_nonneg j, Real.sqrt_nonneg (2 * j + 1)]

lemma z_sq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : z p ^ 2 = 4 * (p * (1 - p)) := by
  unfold z
  rw [mul_pow, Real.sq_sqrt (by nlinarith)]
  norm_num

/-- Binomial probability `C(l,j) p^j (1-p)^(l-j)`. -/
noncomputable def bterm (l : ℕ) (p : ℝ) (j : ℕ) : ℝ := l.choose j * p ^ j * (1 - p) ^ (l - j)

lemma bterm_nonneg {l : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) : 0 ≤ bterm l p j := by
  unfold bterm; have : 0 ≤ 1 - p := by linarith
  positivity

lemma choose_succ_le {l j : ℕ} (h : l ≤ 2 * j + 1) : l.choose (j + 1) ≤ l.choose j := by
  have e := Nat.choose_succ_right_eq l j
  have : l.choose j * (l - j) ≤ l.choose j * (j + 1) := Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right (e ▸ this) (Nat.succ_pos j)

lemma bterm_succ_le {l : ℕ} {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) {j : ℕ} (hj : l ≤ 2 * j) :
    bterm l p (j + 1) ≤ p / (1 - p) * bterm l p j := by
  have h1 : 0 < 1 - p := by linarith
  rcases lt_or_ge l (j + 1) with hl | hl
  · unfold bterm; rw [Nat.choose_eq_zero_of_lt hl]; simp only [Nat.cast_zero, zero_mul]
    exact mul_nonneg (div_nonneg hp0.le h1.le) (bterm_nonneg hp0.le (by linarith) j)
  · unfold bterm
    have hc : (l.choose (j + 1) : ℝ) ≤ l.choose j := by exact_mod_cast choose_succ_le (by omega)
    have he : l - j = (l - (j + 1)) + 1 := by omega
    rw [he, pow_succ, pow_succ]
    have : 0 ≤ p ^ j * (1 - p) ^ (l - (j + 1)) := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ h1]
    have key : (l.choose (j + 1) : ℝ) * (p ^ j * (1 - p) ^ (l - (j + 1))) ≤
        l.choose j * (p ^ j * (1 - p) ^ (l - (j + 1))) := mul_le_mul_of_nonneg_right hc this
    have k2 := mul_le_mul_of_nonneg_right key (mul_nonneg hp0.le h1.le)
    nlinarith [k2]

lemma bterm_geom {l : ℕ} {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) {j0 : ℕ} (hj0 : l ≤ 2 * j0)
    (k : ℕ) : bterm l p (j0 + k) ≤ bterm l p j0 * (p / (1 - p)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hρ : 0 ≤ p / (1 - p) := div_nonneg hp0.le (by linarith)
    calc bterm l p (j0 + (k + 1)) = bterm l p ((j0 + k) + 1) := by rw [add_assoc]
      _ ≤ p / (1 - p) * bterm l p (j0 + k) := bterm_succ_le hp0 hp (by omega)
      _ ≤ p / (1 - p) * (bterm l p j0 * (p / (1 - p)) ^ k) := mul_le_mul_of_nonneg_left ih hρ
      _ = bterm l p j0 * (p / (1 - p)) ^ (k + 1) := by ring

/-- The first term of the upper tail is at most `z^l/√l`. -/
lemma bterm_first_le {l : ℕ} {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (hl : 1 ≤ l) :
    bterm l p ((l + 1) / 2) ≤ z p ^ l / Real.sqrt l := by
  have h1p : 0 ≤ 1 - p := by linarith
  have hz2 := z_sq p hp0.le (by linarith)
  have hzn := z_nonneg p
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' l
  · -- l = 2m
    have hm : 1 ≤ m := by omega
    have hj : (2 * m + 1) / 2 = m := by omega
    rw [hj]
    unfold bterm
    have e : 2 * m - m = m := by omega
    rw [e]
    have hcb : ((2 * m).choose m : ℝ) = cb m * 4 ^ m := by unfold cb; field_simp
    rw [hcb, pow_mul, hz2]
    have hsq : Real.sqrt ((2 * m : ℕ) : ℝ) ≤ Real.sqrt (2 * m + 1) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    have hspos : 0 < Real.sqrt ((2 * m : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    have hub := cb_upper m
    have hcb' : cb m ≤ 1 / Real.sqrt ((2 * m : ℕ) : ℝ) :=
      hub.trans (one_div_le_one_div_of_le hspos hsq)
    rw [show cb m * 4 ^ m * p ^ m * (1 - p) ^ m = cb m * (4 * (p * (1 - p))) ^ m by
      rw [mul_pow, mul_pow]; ring]
    rw [div_eq_mul_one_div, mul_comm ((4 * (p * (1 - p))) ^ m)]
    exact mul_le_mul_of_nonneg_right hcb' (by positivity)
  · -- l = 2m+1
    have hj : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hj]
    unfold bterm
    have e : 2 * m + 1 - (m + 1) = m := by omega
    rw [e]
    -- C(2m+1, m+1) = C(2m+2, m+1)/2
    have hch : ((2 * m + 1).choose (m + 1) : ℝ) * 2 = (2 * (m + 1)).choose (m + 1) := by
      have h : (2 * m + 1 + 1).choose (m + 1) = (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) :=
        Nat.choose_succ_succ _ _
      have : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
      rw [this, h, Nat.choose_symm_half]; push_cast; ring
    have hcb : ((2 * m + 1).choose (m + 1) : ℝ) = cb (m + 1) * 4 ^ (m + 1) / 2 := by
      unfold cb; rw [← hch]; field_simp
    rw [hcb]
    have hsq : Real.sqrt ((2 * m + 1 : ℕ) : ℝ) ≤ Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    have hspos : 0 < Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    have hcb' : cb (m + 1) ≤ 1 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) :=
      (cb_upper (m + 1)).trans (one_div_le_one_div_of_le hspos hsq)
    have h2p : 2 * p ≤ z p := by
      have : (2 * p) ^ 2 ≤ z p ^ 2 := by rw [hz2]; nlinarith
      nlinarith [this, hzn, hp0]
    rw [show cb (m + 1) * 4 ^ (m + 1) / 2 * p ^ (m + 1) * (1 - p) ^ m =
      cb (m + 1) * ((4 * (p * (1 - p))) ^ m * (2 * p)) by rw [mul_pow, mul_pow]; ring]
    rw [pow_succ, pow_mul, hz2, div_eq_mul_one_div, mul_comm _ (1 / _)]
    have hA : 0 ≤ (4 * (p * (1 - p))) ^ m := by positivity
    calc cb (m + 1) * ((4 * (p * (1 - p))) ^ m * (2 * p))
        ≤ 1 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) * ((4 * (p * (1 - p))) ^ m * (2 * p)) :=
          mul_le_mul_of_nonneg_right hcb' (by positivity)
      _ ≤ 1 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) * ((4 * (p * (1 - p))) ^ m * z p) := by
          gcongr

/-- Upper tail of the binomial law: `Pr(Bin(l,p) ≥ l/2) ≤ (1-p)/(1-2p) · z^l/√l`. -/
theorem binom_tail_le {l : ℕ} {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (hl : 1 ≤ l) :
    ∑ j ∈ range (l + 1), (if l ≤ 2 * j then bterm l p j else 0) ≤
      (1 - p) / (1 - 2 * p) * (z p ^ l / Real.sqrt l) := by
  set j0 := (l + 1) / 2
  have hfilter : (range (l + 1)).filter (fun j => l ≤ 2 * j) = Ico j0 (l + 1) := by
    ext j; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [← sum_filter, hfilter, sum_Ico_eq_sum_range]
  have hρ0 : 0 ≤ p / (1 - p) := div_nonneg hp0.le (by linarith)
  have hρ1 : p / (1 - p) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hj0 : l ≤ 2 * j0 := by omega
  calc ∑ k ∈ range (l + 1 - j0), bterm l p (j0 + k)
      ≤ ∑ k ∈ range (l + 1 - j0), bterm l p j0 * (p / (1 - p)) ^ k :=
        sum_le_sum fun k _ => bterm_geom hp0 hp hj0 k
    _ = bterm l p j0 * ∑ k ∈ range (l + 1 - j0), (p / (1 - p)) ^ k := by rw [mul_sum]
    _ ≤ bterm l p j0 * (1 / (1 - p / (1 - p))) := by
        apply mul_le_mul_of_nonneg_left _ (bterm_nonneg hp0.le (by linarith) j0)
        rw [le_div_iff₀ (by linarith), mul_comm, mul_neg_geom_sum]
        linarith [pow_nonneg hρ0 (l + 1 - j0)]
    _ = bterm l p j0 * ((1 - p) / (1 - 2 * p)) := by
        have h1p' : 1 - p ≠ 0 := by linarith
        rw [one_sub_div h1p', one_div_div]; congr 1; ring
    _ ≤ z p ^ l / Real.sqrt l * ((1 - p) / (1 - 2 * p)) :=
        mul_le_mul_of_nonneg_right (bterm_first_le hp0 hp hl)
          (div_nonneg (by linarith) (by linarith))
    _ = _ := by ring

end BscReliability
