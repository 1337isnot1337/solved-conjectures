import Conjectures.BellSkandera.CertData

/-!
# Bell–Skandera: two one-variable inequalities

* `trace_pointwise`: for every `x ≥ 0`,
  `∏_Q |Q(x)| ^ n_Q ≤ exp (500 (x - 87/50))`, where `Q` runs over the ten integer polynomials
  of `trQs` with the exponents `n_Q` listed there. This is an auxiliary function in the sense of
  Smyth and Flammang, written multiplicatively (weights `n_Q / 500`).
* `f1_pointwise`: for every `t ≥ 0`, `t ^ 6 |t - 1| ^ 5 < ((4 + t) / c²) ^ 40` with
  `c = 1159/500`; this is inequality (3) of the written proof.

Both are proved by the interval checker on `[0, 16]` and a direct estimate for `x ≥ 16`.
-/

namespace BellSkandera

open Real

/-! ### General tail estimate -/

/-- Sum of the absolute values of the coefficients. -/
def absSum : List ℤ → ℕ
  | [] => 0
  | c :: cs => c.natAbs + absSum cs

lemma abs_pval_le_absSum (cs : List ℤ) {x : ℝ} (hx : 1 ≤ x) :
    |pval cs x| ≤ absSum cs * x ^ (cs.length - 1) := by
  have hx0 : 0 ≤ x := by linarith
  induction cs with
  | nil => simp [pval, absSum]
  | cons c cs ih =>
    have hc : |(c : ℝ)| = (c.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rcases cs with _ | ⟨c', cs⟩
    · simp [pval, absSum, Nat.cast_natAbs]
    · have e1 : (c :: c' :: cs).length - 1 = cs.length + 1 := by simp
      have e2 : (c' :: cs).length - 1 = cs.length := by simp
      rw [e1]
      rw [e2] at ih
      have h1 : |pval (c :: c' :: cs) x| ≤ (c.natAbs : ℝ) + x * |pval (c' :: cs) x| := by
        simp only [pval]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hx0, hc]
      have h2 : x * |pval (c' :: cs) x| ≤ x * ((absSum (c' :: cs) : ℝ) * x ^ cs.length) :=
        mul_le_mul_of_nonneg_left ih hx0
      have h3 : (1 : ℝ) ≤ x ^ (cs.length + 1) := one_le_pow₀ hx
      have h4 : (c.natAbs : ℝ) ≤ c.natAbs * x ^ (cs.length + 1) := by
        nlinarith [(Nat.cast_nonneg c.natAbs : (0 : ℝ) ≤ c.natAbs)]
      have h5 : x * ((absSum (c' :: cs) : ℝ) * x ^ cs.length) =
          absSum (c' :: cs) * x ^ (cs.length + 1) := by rw [pow_succ]; ring
      have h6 : ((absSum (c :: c' :: cs) : ℕ) : ℝ) = c.natAbs + absSum (c' :: cs) := by
        simp only [absSum]; push_cast; ring
      rw [h6]
      nlinarith

/-- `∑ (length - 1) · n`. -/
def sumDeg : List (List ℤ × ℕ) → ℕ
  | [] => 0
  | q :: qs => (q.1.length - 1) * q.2 + sumDeg qs

/-- `∏ absSum ^ n`. -/
def absProd : List (List ℤ × ℕ) → ℕ
  | [] => 1
  | q :: qs => absSum q.1 ^ q.2 * absProd qs

lemma lhsVal_le_tail (qs : List (List ℤ × ℕ)) {x : ℝ} (hx : 1 ≤ x) :
    lhsVal qs x ≤ absProd qs * x ^ sumDeg qs := by
  induction qs with
  | nil => simp [lhsVal, absProd, sumDeg]
  | cons q qs ih =>
    simp only [lhsVal, absProd, sumDeg]
    push_cast
    have h1 : |pval q.1 x| ^ q.2 ≤ ((absSum q.1 : ℝ) * x ^ (q.1.length - 1)) ^ q.2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_pval_le_absSum q.1 hx) _
    calc |pval q.1 x| ^ q.2 * lhsVal qs x
        ≤ ((absSum q.1 : ℝ) * x ^ (q.1.length - 1)) ^ q.2 * (absProd qs * x ^ sumDeg qs) :=
          mul_le_mul h1 ih (lhsVal_nonneg _ _) (by positivity)
      _ = _ := by rw [pow_add, mul_pow, ← pow_mul]; ring

/-! ### Lower bounds for the exponential -/

/-- Repeated squaring with truncation, in fixed point with `PB` binary digits. -/
def sqIter (PB : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z
  | k + 1, z => sqIter PB k (z * z / 2 ^ PB)

lemma sqIter_le (PB : ℕ) : ∀ (k z : ℕ) (y : ℝ), (z : ℝ) / 2 ^ PB ≤ exp y →
    (sqIter PB k z : ℝ) / 2 ^ PB ≤ exp (2 ^ k * y) := by
  intro k
  induction k with
  | zero => intro z y h; simpa [sqIter] using h
  | succ k ih =>
    intro z y h
    simp only [sqIter]
    have h2 : ((z * z / 2 ^ PB : ℕ) : ℝ) / 2 ^ PB ≤ exp (2 * y) := by
      have e1 : ((z * z / 2 ^ PB : ℕ) : ℝ) ≤ (z * z : ℕ) / ((2 ^ PB : ℕ) : ℝ) := Nat.cast_div_le
      push_cast at e1
      have hz : (0 : ℝ) ≤ (z : ℝ) / 2 ^ PB := by positivity
      have e2 : ((z : ℝ) / 2 ^ PB) ^ 2 ≤ exp y ^ 2 := pow_le_pow_left₀ hz h 2
      rw [← exp_nat_mul] at e2
      have e3 : ((z * z / 2 ^ PB : ℕ) : ℝ) / 2 ^ PB ≤ ((z : ℝ) / 2 ^ PB) ^ 2 := by
        rw [div_pow, sq, sq]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_right e1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ PB * 2 ^ PB)
        calc ((z * z / 2 ^ PB : ℕ) : ℝ) * ((2 : ℝ) ^ PB * 2 ^ PB)
            ≤ (z : ℝ) * z / 2 ^ PB * (2 ^ PB * 2 ^ PB) := this
          _ = (z : ℝ) * z * 2 ^ PB := by field_simp
      push_cast at e2
      linarith
    have := ih _ _ h2
    rw [pow_succ, mul_assoc] at *
    simpa [mul_comm, mul_left_comm, mul_assoc] using this

/-- Fixed-point lower bound for `exp (L / D - Rn / Rd)`: `K` squarings of `1 + y / 2^K` with
`PB` binary digits. -/
def expLow (PB K D Rn Rd L : ℕ) : ℕ :=
  sqIter PB K ((2 ^ K * D * Rd + L * Rd - Rn * D) * 2 ^ PB / (2 ^ K * D * Rd))

lemma expLow_le (PB K D Rn Rd L : ℕ) (hD : 0 < D) (hRd : 0 < Rd)
    (hsub : Rn * D ≤ 2 ^ K * D * Rd + L * Rd) :
    (expLow PB K D Rn Rd L : ℝ) / 2 ^ PB ≤ exp ((L : ℝ) / D - (Rn : ℝ) / Rd) := by
  unfold expLow
  have hnumR : ((2 ^ K * D * Rd + L * Rd - Rn * D : ℕ) : ℝ) =
      (2 : ℝ) ^ K * D * Rd + L * Rd - Rn * D := by
    rw [Nat.cast_sub hsub]; push_cast; ring
  set num := 2 ^ K * D * Rd + L * Rd - Rn * D with hnum
  set den := 2 ^ K * D * Rd with hden
  have hdenR : (den : ℝ) = (2 : ℝ) ^ K * D * Rd := by rw [hden]; push_cast; ring
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hRd' : (0 : ℝ) < Rd := by exact_mod_cast hRd
  have hden0 : (0 : ℝ) < den := by rw [hdenR]; positivity
  set y : ℝ := (L : ℝ) / D - (Rn : ℝ) / Rd with hy
  apply le_of_le_of_eq (sqIter_le PB K _ (y / 2 ^ K) ?_)
  · congr 1; field_simp
  · have e1 : (((num * 2 ^ PB / den : ℕ)) : ℝ) ≤ ((num * 2 ^ PB : ℕ) : ℝ) / (den : ℝ) :=
      Nat.cast_div_le
    have e2 := add_one_le_exp (y / 2 ^ K)
    have e3 : ((num * 2 ^ PB : ℕ) : ℝ) / (den : ℝ) = (y / 2 ^ K + 1) * 2 ^ PB := by
      push_cast
      rw [hnumR, hdenR, hy]
      field_simp
      ring
    rw [div_le_iff₀ (by positivity)]
    refine e1.trans ?_
    rw [e3]
    exact mul_le_mul_of_nonneg_right e2 (by positivity)

lemma expLow_pow_le (PB K D Rn Rd N L : ℕ) (hD : 0 < D) (hRd : 0 < Rd)
    (hsub : Rn * D ≤ 2 ^ K * D * Rd + L * Rd) (x : ℝ) (hx : (L : ℝ) / D ≤ x) :
    ((expLow PB K D Rn Rd L ^ N : ℕ) : ℝ) / ((2 ^ (PB * N) : ℕ) : ℝ) ≤
      exp (N * (x - (Rn : ℝ) / Rd)) := by
  have h1 := expLow_le PB K D Rn Rd L hD hRd hsub
  have h2 : exp ((L : ℝ) / D - (Rn : ℝ) / Rd) ≤ exp (x - (Rn : ℝ) / Rd) :=
    exp_le_exp.2 (by linarith)
  have h3 : ((expLow PB K D Rn Rd L : ℝ) / 2 ^ PB) ^ N ≤ exp (x - (Rn : ℝ) / Rd) ^ N :=
    pow_le_pow_left₀ (by positivity) (h1.trans h2) _
  rw [← exp_nat_mul] at h3
  refine le_of_eq_of_le ?_ h3
  rw [div_pow, ← pow_mul]
  push_cast
  rfl

/-! ### The trace inequality -/

/-- The ten auxiliary polynomials (coefficient lists, constant term first) with their
exponents. The weights of the auxiliary function are the exponents divided by `500`. -/
def trQs : List (List ℤ × ℕ) :=
  [([0, 1], 323), ([-1, 1], 309), ([-2, 1], 63), ([1, -3, 1], 138), ([1, -4, 1], 16),
   ([2, -4, 1], 19), ([-1, 6, -5, 1], 27), ([-1, 7, -6, 1], 2), ([-1, 8, -6, 1], 20),
   ([-3, 9, -6, 1], 3)]

/-- Numerator of the lower bound for `exp (500 (x - 87/50))` on a piece starting at `L / 2^16`. -/
def trNum (L : ℕ) : ℕ := expLow 80 12 (2 ^ 16) 87 50 L ^ 500

lemma trNum_le (L : ℕ) (x : ℝ) (hx : (L : ℝ) / ((2 ^ 16 : ℕ) : ℝ) ≤ x) :
    (trNum L : ℝ) / ((2 ^ (80 * 500) : ℕ) : ℝ) ≤ exp (500 * (x - 87 / 50)) := by
  have := expLow_pow_le 80 12 (2 ^ 16) 87 50 500 L (by positivity) (by norm_num)
    (by omega) x hx
  unfold trNum
  convert this using 3

set_option maxRecDepth 100000 in
theorem trCheck : checkChain trQs (2 ^ 16) trNum (2 ^ (80 * 500)) 0 trBreaks = true := by
  decide +kernel

theorem trTailCheck :
    absProd trQs * 16 ^ sumDeg trQs * 2 ^ (80 * 500) ≤ trNum (16 * 2 ^ 16) ∧
      sumDeg trQs ≤ 500 * 16 := by
  decide +kernel

/-- **The auxiliary-function inequality.** For every `x ≥ 0`,
`∏_Q |Q(x)| ^ n_Q ≤ exp (500 (x - 87/50))`. -/
theorem trace_pointwise (x : ℝ) (hx : 0 ≤ x) : lhsVal trQs x ≤ exp (500 * (x - 87 / 50)) := by
  by_cases h16 : x ≤ 16
  · have hlen : 2 ≤ trBreaks.length := by decide +kernel
    have ha : trBreaks.head? = some 0 := by decide +kernel
    have hb : trBreaks.getLast? = some (16 * 2 ^ 16) := by decide +kernel
    have := chain_bound_list (qs := trQs) (D := 2 ^ 16) (by positivity) (rhsNum := trNum)
      (rhsDen := 2 ^ (80 * 500)) (s := 0) (by positivity)
      (F := fun x => exp (500 * (x - 87 / 50))) (fun L x hL => trNum_le L x hL) trCheck
      hlen ha hb (x := x) (by simpa using hx) (by push_cast; field_simp; linarith)
    exact this.1
  · push Not at h16
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hT := lhsVal_le_tail trQs hx1
    obtain ⟨hA, hB⟩ := trTailCheck
    have hSv : sumDeg trQs = 1197 := by decide +kernel
    set S := sumDeg trQs
    set C := absProd trQs
    -- exp (500 (x - R)) ≥ exp (500 (16 - R)) * (x / 16) ^ S
    have hS0 : (0 : ℝ) < S := by
      rw [hSv]; norm_num
    have e1 : (x / 16) ^ S ≤ exp (500 * (x - 16)) := by
      have h1 : x / 16 ≤ 1 + 500 * (x - 16) / S := by
        have hSle : (S : ℝ) ≤ 500 * 16 := by exact_mod_cast hB
        have : (x - 16) / 16 ≤ 500 * (x - 16) / S := by
          rw [div_le_div_iff₀ (by norm_num) hS0]
          have h16' : (0 : ℝ) ≤ x - 16 := by linarith only [h16]
          nlinarith only [mul_le_mul_of_nonneg_left hSle h16']
        linarith only [this]
      have h2 : 1 + 500 * (x - 16) / S ≤ exp (500 * (x - 16) / S) := by
        have := add_one_le_exp (500 * (x - 16) / S); linarith only [this]
      have h3 := pow_le_pow_left₀ (by positivity) (h1.trans h2) S
      rw [← exp_nat_mul] at h3
      rwa [mul_div_cancel₀ _ hS0.ne'] at h3
    have e2 := trNum_le (16 * 2 ^ 16) 16 (by push_cast; norm_num)
    have hA' : (C : ℝ) * 16 ^ S * ((2 ^ (80 * 500) : ℕ) : ℝ) ≤ trNum (16 * 2 ^ 16) := by
      exact_mod_cast hA
    have hden : (0 : ℝ) < ((2 ^ (80 * 500) : ℕ) : ℝ) := by positivity
    have e3 : (C : ℝ) * 16 ^ S ≤ exp (500 * (16 - 87 / 50)) := by
      refine le_trans ?_ e2
      rw [le_div_iff₀ hden]; exact hA'
    have e4 : exp (500 * (x - 87 / 50)) = exp (500 * (16 - 87 / 50)) * exp (500 * (x - 16)) := by
      rw [← exp_add]; ring_nf
    rw [e4]
    calc lhsVal trQs x ≤ C * x ^ S := hT
      _ = (C * 16 ^ S) * (x / 16) ^ S := by rw [div_pow]; field_simp
      _ ≤ exp (500 * (16 - 87 / 50)) * exp (500 * (x - 16)) :=
          mul_le_mul e3 e1 (by positivity) (by positivity)

/-! ### Inequality (3) -/

/-- `t` and `t - 1`, with exponents `6` and `5`. -/
def f1Qs : List (List ℤ × ℕ) := [([0, 1], 6), ([-1, 1], 5)]

lemma f1Num_le_gen (D L : ℕ) (hD : 0 < D) (t : ℝ) (ht : (L : ℝ) / D ≤ t) :
    ((((4 * D + L) * 250000) ^ 40 : ℕ) : ℝ) / (((1343281 * D) ^ 40 : ℕ) : ℝ) ≤
      ((4 + t) * 250000 / 1343281) ^ 40 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  push_cast
  rw [← div_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (L : ℝ) ≤ t * D := by rwa [div_le_iff₀ hD'] at ht
  nlinarith

/-- Numerator of the lower bound for `((4 + t) / c²) ^ 40` at `t = L / 2^16`. -/
def f1Num (L : ℕ) : ℕ := ((4 * 2 ^ 16 + L) * 250000) ^ 40

lemma f1Num_le (L : ℕ) (t : ℝ) (ht : (L : ℝ) / ((2 ^ 16 : ℕ) : ℝ) ≤ t) :
    (f1Num L : ℝ) / (((1343281 * 2 ^ 16) ^ 40 : ℕ) : ℝ) ≤ ((4 + t) * 250000 / 1343281) ^ 40 :=
  f1Num_le_gen (2 ^ 16) L (by positivity) t ht

set_option maxRecDepth 100000 in
theorem f1Check : checkChain f1Qs (2 ^ 16) f1Num ((1343281 * 2 ^ 16) ^ 40) 1 f1Breaks = true := by
  decide +kernel

/-- **Inequality (3).** For every `t ≥ 0`, `t ^ 6 |t - 1| ^ 5 < ((4 + t) / c²) ^ 40` with
`c = 1159/500` (so `c² = 1343281/250000`). -/
theorem f1_pointwise (t : ℝ) (ht : 0 ≤ t) :
    t ^ 6 * |t - 1| ^ 5 < ((4 + t) * 250000 / 1343281) ^ 40 := by
  have hl : lhsVal f1Qs t = t ^ 6 * |t - 1| ^ 5 := by
    have e1 : pval [0, 1] t = t := by simp [pval]
    have e2 : pval [-1, 1] t = t - 1 := by simp [pval]; ring
    simp only [lhsVal, f1Qs, e1, e2, abs_of_nonneg ht, mul_one]
  rw [← hl]
  by_cases h16 : t ≤ 16
  · have hlen : 2 ≤ f1Breaks.length := by decide +kernel
    have ha : f1Breaks.head? = some 0 := by decide +kernel
    have hb : f1Breaks.getLast? = some (16 * 2 ^ 16) := by decide +kernel
    have := chain_bound_list (qs := f1Qs) (D := 2 ^ 16) (by positivity) (rhsNum := f1Num)
      (rhsDen := (1343281 * 2 ^ 16) ^ 40) (s := 1) (by positivity)
      (F := fun t => ((4 + t) * 250000 / 1343281) ^ 40) (fun L x hL => f1Num_le L x hL) f1Check
      hlen ha hb (x := t) (by simpa using ht) (by push_cast; field_simp; linarith)
    exact this.2 one_pos
  · push Not at h16
    have hT := lhsVal_le_tail f1Qs (x := t) (by linarith)
    have hC : absProd f1Qs = 32 := by decide
    have hS : sumDeg f1Qs = 11 := by decide
    rw [hC, hS] at hT
    push_cast at hT
    refine lt_of_le_of_lt hT ?_
    have h1 : (t * 250000 / 1343281) ^ 40 ≤ ((4 + t) * 250000 / 1343281) ^ 40 :=
      pow_le_pow_left₀ (by positivity) (by gcongr; linarith) _
    refine lt_of_lt_of_le ?_ h1
    rw [div_pow, mul_pow]
    rw [lt_div_iff₀ (by positivity)]
    have ht29 : (16 : ℝ) ^ 29 ≤ t ^ 29 := pow_le_pow_left₀ (by norm_num) h16.le _
    have key : (32 : ℝ) * 1343281 ^ 40 < 16 ^ 29 * 250000 ^ 40 := by norm_num
    have e : t ^ 40 = t ^ 11 * t ^ 29 := by rw [← pow_add]
    rw [e]
    have ht11 : (0 : ℝ) < t ^ 11 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left ht29 (le_of_lt ht11)]

end BellSkandera
