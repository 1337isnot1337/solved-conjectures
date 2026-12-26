import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A logarithmic bound for the path coefficient

For `2n ≤ 5k` and `n/2 ≤ b < n-k`, compare the binomial coefficients at
`n-k` and `b` by bounding each logarithmic increment by the increment of
`F(k,x) = x log x - (x-k) log(x-k)`. The resulting difference is largest
at `k = 2n/5`, where increasing `b` costs at least `log 3` per unit.
-/

namespace Boyer

open Real Set

private noncomputable def F (k x : ℝ) := x * log x - (x - k) * log (x - k)

/-- The mean value formula including a degenerate interval. -/
private theorem mean_increment (f d : ℝ → ℝ) {x y : ℝ} (h : x ≤ y)
    (hd : ∀ z ∈ Icc x y, HasDerivAt f (d z) z) :
    ∃ z ∈ Icc x y, f y - f x = d z * (y - x) := by
  rcases h.eq_or_lt with rfl | hlt
  · exact ⟨x, left_mem_Icc.mpr le_rfl, by simp⟩
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope f d hlt
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (Ioo_subset_Icc_self hz))
  exact ⟨z, Ioo_subset_Icc_self hz, ((eq_div_iff (sub_pos.mpr hlt).ne').mp he).symm⟩

/-- Since `log(x/(x-k))` decreases in `x`, its value at the right endpoint
is a lower bound on the mean slope. -/
private theorem lower_slope {k x y : ℝ} (hk : 0 < k) (hx : k < x) (hxy : x ≤ y) :
    (log y - log (y - k)) * (y - x) ≤ F k y - F k x := by
  have hd (z : ℝ) (hz : z ∈ Icc x y) :
      HasDerivAt (F k) (log z - log (z - k)) z := by
    have h₁ := hasDerivAt_mul_log (show z ≠ 0 by linarith [hz.1])
    have h₂ := (hasDerivAt_mul_log (show z - k ≠ 0 by linarith [hz.1])).comp z
      ((hasDerivAt_id' z).sub_const k)
    convert h₁.sub h₂ using 1
    · rfl
    · ring
  obtain ⟨z, hz, he⟩ := mean_increment (F k) (fun z => log z - log (z - k)) hxy hd
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hxy)
  have hz' : 0 < z - k := by linarith [hz.1]
  have hy : 0 < y := by linarith
  have hmul : y * (z - k) ≤ z * (y - k) := by
    linarith only [mul_le_mul_of_nonneg_left hz.2 hk.le]
  have hlog := log_le_log (mul_pos hy hz') hmul
  rw [log_mul hy.ne' hz'.ne', log_mul (by linarith) (by linarith [hz.2])] at hlog
  linarith

/-- Consecutive binomial coefficients give an exact difference of logarithms. -/
private theorem log_step {k m : ℕ} (hm : k ≤ m) :
    log ((m + 1).choose k : ℝ) - log (m.choose k : ℝ) =
      log ((m : ℝ) + 1) - log ((m : ℝ) + 1 - k) := by
  have h₁ : 0 < (m.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have h₂ : 0 < ((m + 1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (show k ≤ m + 1 by omega)
  have hk : (k : ℝ) ≤ m := by exact_mod_cast hm
  have he : (m.choose k : ℝ) * (m + 1) = ((m + 1).choose k : ℝ) * (m + 1 - k) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub (show k ≤ m + 1 by omega)] using
      congrArg (fun i : ℕ => (i : ℝ)) (Nat.choose_mul_succ_eq m k)
  have hl := congrArg log he
  rw [log_mul h₁.ne' (by positivity), log_mul h₂.ne' (by linarith)] at hl
  linarith

/-- Sum the increment bound by induction, starting from the smaller index. -/
private theorem choose_increment {k b m : ℕ} (hk : 0 < k) (hb : k < b) (hm : b ≤ m) :
    log (m.choose k : ℝ) - log (b.choose k : ℝ) ≤ F k m - F k b := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hkm := hb.trans_le hm
    have hs := lower_slope (k := (k : ℝ)) (x := (m : ℝ)) (y := m + 1)
      (by exact_mod_cast hk) (by exact_mod_cast hkm) (by linarith)
    rw [add_sub_cancel_left, mul_one] at hs
    rw [Nat.cast_succ]
    linarith only [hs, log_step hkm.le, ih]

/-- For fixed `n,b`, the derivative of `F(k,n-k)-F(k,b)` is
`log((n-2k)²/((n-k)(b-k)))`, which is nonpositive on the required interval. -/
private theorem reduce_k {n k b : ℝ} (hp : 2 * n ≤ 5 * k)
    (hb : n ≤ 2 * b) (hb' : b + k < n) :
    F k (n - k) - F k b ≤ F (2 * n / 5) (n - 2 * n / 5) - F (2 * n / 5) b := by
  let f := fun x => F x (n - x) - F x b
  let d := fun x => 2 * log (n - x - x) - log (n - x) - log (b - x)
  have hd (x : ℝ) (hx : x ∈ Icc (2 * n / 5) k) : HasDerivAt f (d x) x := by
    have id' := hasDerivAt_id' x
    have h₁ := (hasDerivAt_mul_log (show n - x ≠ 0 by linarith [hx.2])).comp x
      (id'.const_sub n)
    have h₂ := (hasDerivAt_mul_log (show n - x - x ≠ 0 by linarith [hx.2])).comp x
      (h := fun y => n - y - y)
      ((id'.const_sub n).sub id')
    have h₃ := (hasDerivAt_mul_log (show b - x ≠ 0 by linarith [hx.2])).comp x
      (id'.const_sub b)
    convert (h₁.sub h₂).sub (h₃.const_sub (b * log b)) using 1
    · rfl
    · dsimp [d]
      ring
  have h₀ : 2 * n / 5 ≤ k := by linarith
  obtain ⟨x, hx, he⟩ := mean_increment f d h₀ hd
  have h₁ : 0 < n - x - x := by linarith [hx.2]
  have h₂ : 0 < n - x := by linarith [hx.2]
  have h₃ : 0 < b - x := by linarith [hx.2]
  have hm : (n - x - x) * (n - x - x) ≤ (n - x) * (b - x) := by
    have ha : 2 * (n - x - x) ≤ n - x := by linarith [hx.1]
    have hc : n - x - x ≤ 2 * (b - x) := by linarith
    linarith only [mul_le_mul ha hc h₁.le h₂.le]
  have hl := log_le_log (mul_pos h₁ h₁) hm
  rw [log_mul h₁.ne' h₁.ne', log_mul h₂.ne' h₃.ne'] at hl
  have hn : d x ≤ 0 := by dsimp [d]; linarith only [hl]
  change f k ≤ f (2 * n / 5)
  rw [← sub_nonpos, he]
  exact mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr h₀)

/-- With `a = n/10`, the terms containing `log a` cancel at the endpoint. -/
private theorem endpoint {a : ℝ} (ha : 0 < a) :
    F (4 * a) (6 * a) - F (4 * a) (5 * a) = a * log (46656 / 12500) := by
  unfold F
  rw [show 6 * a - 4 * a = 2 * a by ring, show 5 * a - 4 * a = a by ring,
    log_mul (by norm_num : (6 : ℝ) ≠ 0) ha.ne', log_mul (by norm_num : (2 : ℝ) ≠ 0) ha.ne',
    log_mul (by norm_num : (5 : ℝ) ≠ 0) ha.ne',
    show (46656 : ℝ) / 12500 = 6 ^ 6 / (5 ^ 5 * 2 ^ 2) by norm_num,
    log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
    log_pow, log_pow, log_pow]
  push_cast
  ring

/-- At `k = 2n/5`, the slope up to `b ≤ 3n/5` is at least `log 3`. -/
private theorem reduce_b {n b : ℝ} (hn : 0 < n) (hb : n ≤ 2 * b) (hb' : 5 * b ≤ 3 * n) :
    F (2 * n / 5) (n - 2 * n / 5) - F (2 * n / 5) b ≤
      n / 10 * log (46656 / 12500) - (b - n / 2) * log 3 := by
  have hs := lower_slope (k := 2 * n / 5) (x := n / 2) (y := b)
    (by linarith) (by linarith) (by linarith)
  have hpos : 0 < b - 2 * n / 5 := by linarith
  have hlog := log_le_log (mul_pos (by norm_num : (0 : ℝ) < 3) hpos)
    (show 3 * (b - 2 * n / 5) ≤ b by linarith)
  rw [log_mul (by norm_num) hpos.ne'] at hlog
  have hl : log 3 ≤ log b - log (b - 2 * n / 5) := by linarith
  have he : F (2 * n / 5) (n - 2 * n / 5) - F (2 * n / 5) (n / 2) =
      n / 10 * log (46656 / 12500) := by
    rw [show n - 2 * n / 5 = 6 * (n / 10) by ring,
      show 2 * n / 5 = 4 * (n / 10) by ring, show n / 2 = 5 * (n / 10) by ring]
    exact endpoint (by linarith)
  linarith only [hs, he, mul_le_mul_of_nonneg_right hl (show 0 ≤ b - n / 2 by linarith)]

/-- Upper bound for the log ratio of the larger path count `choose (n-k) k`
to the count `choose b k` in the larger side of the cut. -/
theorem path_log {n k b : ℕ} (hk : 0 < k) (hp : 2 * n ≤ 5 * k) (hb : n ≤ 2 * b)
    (hb' : b + k < n) :
    Real.log ((n - k).choose k : ℝ) - Real.log (b.choose k : ℝ) ≤
      (n : ℝ) / 10 * Real.log ((46656 : ℝ) / 12500) -
        ((b : ℝ) - (n : ℝ) / 2) * Real.log 3 := by
  have h := choose_increment (b := b) (m := n - k) hk (by omega) (by omega)
  rw [Nat.cast_sub (show k ≤ n by omega)] at h
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hpR : 2 * (n : ℝ) ≤ 5 * k := by exact_mod_cast hp
  have hbR : (n : ℝ) ≤ 2 * b := by exact_mod_cast hb
  have hbR' : (b : ℝ) + k < n := by exact_mod_cast hb'
  exact h.trans ((reduce_k hpR hbR hbR').trans (reduce_b (by linarith) hbR (by linarith)))

end Boyer
