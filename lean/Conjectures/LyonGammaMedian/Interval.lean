import Conjectures.LyonGammaMedian.Series
import Conjectures.LyonGammaMedian.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Fixed-point interval arithmetic for the certificate

All numbers are integers with the common denominator `Sc = 2^80`. Every function below is
evaluated by the kernel; the lemmas state which real inequalities the integers certify.
-/

namespace LyonGammaMedian

open Real Finset

def Sc : ℕ := 2 ^ 80

/-- Ceiling division. -/
def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

lemma Sc_pos : 0 < Sc := by unfold Sc; positivity
lemma ScR_pos : (0:ℝ) < Sc := by exact_mod_cast Sc_pos

lemma cast_floor_le (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ a / b := Nat.cast_div_le

lemma le_cast_cdiv (a : ℕ) {b : ℕ} (hb : 0 < b) : (a:ℝ) / b ≤ (cdiv a b : ℝ) := by
  have h : a ≤ cdiv a b * b := by
    unfold cdiv
    have h1 := Nat.div_add_mod (a + b - 1) b
    have h2 := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm] at h1
    omega
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast h

/-- `lo ≤ x·Sc ≤ hi`. -/
def Enc (lo hi : ℤ) (x : ℝ) : Prop := (lo:ℝ) ≤ x * Sc ∧ x * Sc ≤ (hi:ℝ)

/-! ### Logarithms -/

def oddLo (sq : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, p, _ => (0, p)
  | n + 1, p, d =>
    let r := oddLo sq n (p * sq / Sc) (d + 2)
    (p / d + r.1, r.2)

def oddHi (sq : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, p, _ => (0, p)
  | n + 1, p, d =>
    let r := oddHi sq n (cdiv (p * sq) Sc) (d + 2)
    (cdiv p d + r.1, r.2)

lemma sum_shift (P Q : ℝ) (d n : ℕ) :
    ∑ j ∈ range (n + 1), P * Q ^ j / (d + 2 * j : ℕ)
      = P / d + ∑ j ∈ range n, (P * Q) * Q ^ j / ((d + 2) + 2 * j : ℕ) := by
  rw [sum_range_succ', add_comm]
  congr 1
  · simp
  · refine sum_congr rfl (fun j _ => ?_)
    rw [pow_succ, show d + 2 * (j + 1) = d + 2 + 2 * j by ring]; ring

lemma mul_floor_le {p sq : ℕ} {P Q : ℝ} (hP : 0 ≤ P) (hp : (p:ℝ) ≤ P * Sc)
    (hs : (sq:ℝ) ≤ Q * Sc) : ((p * sq / Sc : ℕ) : ℝ) ≤ P * Q * Sc := by
  refine (cast_floor_le _ _).trans ?_
  rw [div_le_iff₀ ScR_pos, Nat.cast_mul]
  have := mul_le_mul hp hs (Nat.cast_nonneg _) (mul_nonneg hP ScR_pos.le)
  linarith

lemma le_mul_ceil {p sq : ℕ} {P Q : ℝ} (hQ : 0 ≤ Q) (hp : P * Sc ≤ (p:ℝ))
    (hs : Q * Sc ≤ (sq:ℝ)) : P * Q * Sc ≤ (cdiv (p * sq) Sc : ℝ) := by
  refine le_trans ?_ (le_cast_cdiv _ Sc_pos)
  rw [le_div_iff₀ ScR_pos, Nat.cast_mul]
  have := mul_le_mul hp hs (mul_nonneg hQ ScR_pos.le) (Nat.cast_nonneg _)
  linarith

lemma oddLo_spec (sq : ℕ) (Q : ℝ) (hQ : 0 ≤ Q) (hs : (sq:ℝ) ≤ Q * Sc) :
    ∀ (n p d : ℕ) (P : ℝ), 0 ≤ P → 0 < d → (p:ℝ) ≤ P * Sc →
      ((oddLo sq n p d).1 : ℝ) ≤ (∑ j ∈ range n, P * Q ^ j / (d + 2 * j : ℕ)) * Sc
  | 0, _, _, _, _, _, _ => by simp [oddLo]
  | n + 1, p, d, P, hP, hd, hp => by
    have ih := oddLo_spec sq Q hQ hs n (p * sq / Sc) (d + 2) (P * Q) (mul_nonneg hP hQ)
      (by omega) (mul_floor_le hP hp hs)
    have h1 : ((p / d : ℕ) : ℝ) ≤ P / d * Sc := by
      refine (cast_floor_le _ _).trans ?_
      rw [div_mul_eq_mul_div]; gcongr
    rw [sum_shift, add_mul]
    simp only [oddLo, Nat.cast_add]
    exact add_le_add h1 (by simpa using ih)

lemma oddHi_spec (sq : ℕ) (Q : ℝ) (hQ : 0 ≤ Q) (hs : Q * Sc ≤ (sq:ℝ)) :
    ∀ (n p d : ℕ) (P : ℝ), 0 ≤ P → 0 < d → P * Sc ≤ (p:ℝ) →
      (∑ j ∈ range n, P * Q ^ j / (d + 2 * j : ℕ)) * Sc ≤ ((oddHi sq n p d).1 : ℝ) ∧
      P * Q ^ n * Sc ≤ ((oddHi sq n p d).2 : ℝ)
  | 0, _, _, _, _, _, hp => by simp [oddHi, hp]
  | n + 1, p, d, P, hP, hd, hp => by
    have ih := oddHi_spec sq Q hQ hs n (cdiv (p * sq) Sc) (d + 2) (P * Q) (mul_nonneg hP hQ)
      (by omega) (le_mul_ceil hQ hp hs)
    have h1 : P / d * Sc ≤ (cdiv p d : ℝ) := by
      refine le_trans ?_ (le_cast_cdiv _ hd)
      rw [div_mul_eq_mul_div]; gcongr
    rw [sum_shift, add_mul]
    simp only [oddHi, Nat.cast_add]
    refine ⟨add_le_add h1 (by simpa using ih.1), ?_⟩
    rw [pow_succ', ← mul_assoc]; exact ih.2

/-- Lower bound for `log (n/d)`, `d ≤ n ≤ 3d`. -/
def atanhLo (n d : ℕ) : ℕ :=
  let u := (n - d) * Sc / (n + d)
  2 * (oddLo (u * u / Sc) 26 u 1).1

def atanhHi (n d : ℕ) : ℕ :=
  let u := cdiv ((n - d) * Sc) (n + d)
  let r := oddHi (cdiv (u * u) Sc) 26 u 1
  2 * r.1 + 4 * r.2

lemma atanh_spec {n d : ℕ} (hd : 0 < d) (h1 : d ≤ n) (h2 : n ≤ 3 * d) :
    Enc (atanhLo n d) (atanhHi n d) (log (n / d)) := by
  set u : ℝ := ((n:ℝ) - d) / (n + d) with hu
  have dR : (0:ℝ) < d := by exact_mod_cast hd
  have h1R : (d:ℝ) ≤ n := by exact_mod_cast h1
  have h2R : (n:ℝ) ≤ 3 * d := by exact_mod_cast h2
  have nd : (0:ℝ) < n + d := by linarith
  have u0 : 0 ≤ u := div_nonneg (by linarith) nd.le
  have u2 : u ≤ 1 / 2 := by rw [hu, div_le_iff₀ nd]; linarith
  have u1 : u < 1 := by linarith
  have e : (1 + u) / (1 - u) = n / d := by
    have e1 : 1 + u = 2 * n / (n + d) := by rw [hu]; have := nd.ne'; field_simp; ring
    have e2 : 1 - u = 2 * d / (n + d) := by rw [hu]; have := nd.ne'; field_simp; ring
    rw [e1, e2, div_div_div_cancel_right₀ nd.ne', mul_div_mul_left _ _ two_ne_zero]
  have lo := sum_range_le_log_div u0 u1 26
  have hi := log_div_le_sum_range_add u0 u1 26
  rw [e] at lo hi
  have sumeq : ∑ i ∈ range 26, u ^ (2 * i + 1) / (2 * i + 1)
      = ∑ j ∈ range 26, u * (u * u) ^ j / (1 + 2 * j : ℕ) := by
    refine sum_congr rfl (fun j _ => ?_)
    rw [pow_succ', pow_mul, sq]; push_cast; ring
  rw [sumeq] at lo hi
  have cn : (((n - d) * Sc : ℕ) : ℝ) = ((n:ℝ) - d) * Sc := by
    rw [Nat.cast_mul, Nat.cast_sub h1]
  have cd : ((n + d : ℕ) : ℝ) = (n:ℝ) + d := Nat.cast_add _ _
  have ulo : (((n - d) * Sc / (n + d) : ℕ) : ℝ) ≤ u * Sc := by
    refine (cast_floor_le _ _).trans (le_of_eq ?_)
    rw [cn, cd, hu]; ring
  have uhi : u * Sc ≤ (cdiv ((n - d) * Sc) (n + d) : ℝ) := by
    refine le_trans (le_of_eq ?_) (le_cast_cdiv _ (by omega))
    rw [cn, cd, hu]; ring
  have qq : 0 ≤ u * u := mul_nonneg u0 u0
  constructor
  · have := oddLo_spec _ (u * u) qq (mul_floor_le u0 ulo ulo) 26 _ 1 u u0 one_pos ulo
    have := mul_le_mul_of_nonneg_right lo ScR_pos.le
    unfold atanhLo
    push_cast at this ⊢
    nlinarith
  · have sp := oddHi_spec _ (u * u) qq (le_mul_ceil u0 uhi uhi) 26 _ 1 u u0 one_pos uhi
    have tail : u ^ (2 * 26 + 1) / (1 - u ^ 2) ≤ 2 * (u * (u * u) ^ 26) := by
      have e2 : u ^ (2 * 26 + 1) = u * (u * u) ^ 26 := by rw [pow_succ', pow_mul, sq]
      have h3 : u ^ 2 ≤ (1 / 2) ^ 2 := by gcongr
      rw [e2, div_le_iff₀ (by nlinarith)]
      have : 0 ≤ u * (u * u) ^ 26 := mul_nonneg u0 (pow_nonneg qq _)
      nlinarith
    have := mul_le_mul_of_nonneg_right (hi.trans (add_le_add le_rfl tail)) ScR_pos.le
    unfold atanhHi
    push_cast at sp this ⊢
    nlinarith [sp.1, sp.2]

def LN2lo : ℤ := 837963523372001241319884
def LN2hi : ℤ := 837963523372001241319940

lemma LN2_enc : Enc LN2lo LN2hi (log 2) := by
  have h := atanh_spec (n := 2) (d := 1) one_pos (by norm_num) (by norm_num)
  have a : (atanhLo 2 1 : ℤ) = LN2lo := by decide +kernel
  have b : (atanhHi 2 1 : ℤ) = LN2hi := by decide +kernel
  rw [a, b] at h
  simpa using h

/-- Binary exponent `k` and reduced fraction with `n/d = 2^k · N/D`, `D ≤ N ≤ 2D`. -/
def reduce (n d : ℕ) : ℤ × ℕ × ℕ :=
  let a := n.log2
  let b := d.log2
  let N := n * 2 ^ b
  let D := d * 2 ^ a
  if N < D then ((a:ℤ) - b - 1, 2 * N, D) else ((a:ℤ) - b, N, D)

def logLo (n d : ℕ) : ℤ :=
  let r := reduce n d
  (if 0 ≤ r.1 then r.1 * LN2lo else r.1 * LN2hi) + atanhLo r.2.1 r.2.2

def logHi (n d : ℕ) : ℤ :=
  let r := reduce n d
  (if 0 ≤ r.1 then r.1 * LN2hi else r.1 * LN2lo) + atanhHi r.2.1 r.2.2

lemma reduce_spec {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    0 < (reduce n d).2.2 ∧ (reduce n d).2.2 ≤ (reduce n d).2.1 ∧
      (reduce n d).2.1 ≤ 3 * (reduce n d).2.2 ∧
      log (n / d) = (reduce n d).1 * log 2 + log ((reduce n d).2.1 / (reduce n d).2.2) := by
  have a1 := Nat.log2_self_le hn.ne'
  have a2 := Nat.lt_log2_self (n := n)
  have b1 := Nat.log2_self_le hd.ne'
  have b2 := Nat.lt_log2_self (n := d)
  set a := n.log2 with ha
  set b := d.log2 with hb
  have N1 : 2 ^ (a + b) ≤ n * 2 ^ b := by rw [pow_add]; exact Nat.mul_le_mul_right _ a1
  have N2 : n * 2 ^ b < 2 * 2 ^ (a + b) := by
    have := Nat.mul_lt_mul_of_pos_right a2 (show 0 < 2 ^ b by positivity)
    rwa [← pow_add, show a + 1 + b = (a + b) + 1 by omega, pow_succ'] at this
  have D1 : 2 ^ (a + b) ≤ d * 2 ^ a := by
    rw [add_comm, pow_add]; exact Nat.mul_le_mul_right _ b1
  have D2 : d * 2 ^ a < 2 * 2 ^ (a + b) := by
    have := Nat.mul_lt_mul_of_pos_right b2 (show 0 < 2 ^ a by positivity)
    rwa [← pow_add, show b + 1 + a = (a + b) + 1 by omega, pow_succ'] at this
  have nR : (0:ℝ) < n := by exact_mod_cast hn
  have dR : (0:ℝ) < d := by exact_mod_cast hd
  have D0 : 0 < d * 2 ^ a := Nat.mul_pos hd (by positivity)
  have DR : (0:ℝ) < ((d * 2 ^ a : ℕ) : ℝ) := by exact_mod_cast D0
  have NR : (0:ℝ) < ((n * 2 ^ b : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hn (show 0 < 2 ^ b by positivity)
  have base : log (n / d) = ((a:ℝ) - b) * log 2
      + log (((n * 2 ^ b : ℕ) : ℝ) / ((d * 2 ^ a : ℕ) : ℝ)) := by
    rw [log_div nR.ne' dR.ne', log_div NR.ne' DR.ne']
    push_cast
    rw [log_mul nR.ne' (by positivity), log_mul dR.ne' (by positivity), log_pow, log_pow]
    ring
  unfold reduce
  simp only [← ha, ← hb]
  by_cases h : n * 2 ^ b < d * 2 ^ a
  · rw [ite_eq_left h]
    refine ⟨D0, by dsimp only; omega, by dsimp only; omega, ?_⟩
    dsimp only
    have e : (((2 * (n * 2 ^ b) : ℕ)) : ℝ) / ((d * 2 ^ a : ℕ) : ℝ)
        = 2 * (((n * 2 ^ b : ℕ) : ℝ) / ((d * 2 ^ a : ℕ) : ℝ)) := by
      rw [Nat.cast_mul 2, Nat.cast_ofNat]; ring
    rw [e, log_mul two_ne_zero (div_pos NR DR).ne', base]
    push_cast; ring
  · rw [ite_eq_right h]
    refine ⟨D0, by dsimp only; omega, by dsimp only; omega, ?_⟩
    dsimp only
    rw [base]; push_cast; ring

lemma log_spec {n d : ℕ} (hn : 0 < n) (hd : 0 < d) : Enc (logLo n d) (logHi n d) (log (n / d)) := by
  obtain ⟨h1, h2, h3, h4⟩ := reduce_spec hn hd
  have A := atanh_spec h1 h2 h3
  have L := LN2_enc
  unfold Enc at A L ⊢
  rw [h4]
  unfold logLo logHi
  dsimp only
  set k := (reduce n d).1 with hk
  have kl : ((if 0 ≤ k then k * LN2lo else k * LN2hi : ℤ) : ℝ) ≤ k * log 2 * Sc ∧
      k * log 2 * Sc ≤ ((if 0 ≤ k then k * LN2hi else k * LN2lo : ℤ) : ℝ) := by
    rw [mul_assoc]
    by_cases h : 0 ≤ k
    · have : (0:ℝ) ≤ k := by exact_mod_cast h
      rw [ite_eq_left h, ite_eq_left h]
      push_cast
      exact ⟨mul_le_mul_of_nonneg_left L.1 this, mul_le_mul_of_nonneg_left L.2 this⟩
    · have : (k:ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h).le
      rw [ite_eq_right h, ite_eq_right h]
      push_cast
      exact ⟨mul_le_mul_of_nonpos_left L.2 this, mul_le_mul_of_nonpos_left L.1 this⟩
  push_cast at A kl ⊢
  constructor <;> nlinarith [A.1, A.2, kl.1, kl.2]

/-! ### Stirling's sum -/

/-- `(sign, numerator, denominator)` of `B_{2k}/(2k(2k-1))`, `k = 1, …, 8`. -/
def stirList : List (Bool × ℕ × ℕ) :=
  [(true, 1, 12), (false, 1, 360), (true, 1, 1260), (false, 1, 1680), (true, 1, 1188),
    (false, 691, 360360), (true, 1, 156), (false, 3617, 122400)]

def stirSum (ql qh : ℕ) : List (Bool × ℕ × ℕ) → ℕ → ℕ → ℤ × ℤ
  | [], _, _ => (0, 0)
  | (s, a, b) :: l, pl, ph =>
    let r := stirSum ql qh l (pl * ql / Sc) (cdiv (ph * qh) Sc)
    let lo := a * pl / b
    let hi := cdiv (a * ph) b
    if s then (lo + r.1, hi + r.2) else (r.1 - hi, r.2 - lo)

noncomputable def stirVal (q : ℝ) : List (Bool × ℕ × ℕ) → ℝ → ℝ
  | [], _ => 0
  | (s, a, b) :: l, p => (if s then (a:ℝ) / b * p else -((a:ℝ) / b * p)) + stirVal q l (p * q)

lemma stirSum_spec {ql qh : ℕ} {Q : ℝ} (hQ : 0 ≤ Q) (h1 : (ql:ℝ) ≤ Q * Sc)
    (h2 : Q * Sc ≤ (qh:ℝ)) : ∀ (l : List (Bool × ℕ × ℕ)) (pl ph : ℕ) (P : ℝ),
      (∀ c ∈ l, 0 < c.2.2) → 0 ≤ P → (pl:ℝ) ≤ P * Sc → P * Sc ≤ (ph:ℝ) →
      Enc (stirSum ql qh l pl ph).1 (stirSum ql qh l pl ph).2 (stirVal Q l P)
  | [], _, _, _, _, _, _, _ => by simp [stirSum, stirVal, Enc]
  | (s, a, b) :: l, pl, ph, P, hl, hP, k1, k2 => by
    have hb : 0 < b := hl (s, a, b) List.mem_cons_self
    have ih := stirSum_spec hQ h1 h2 l (pl * ql / Sc) (cdiv (ph * qh) Sc) (P * Q)
      (fun c hc => hl c (List.mem_cons_of_mem _ hc)) (mul_nonneg hP hQ)
      (mul_floor_le hP k1 h1) (le_mul_ceil hQ k2 h2)
    have lo : ((a * pl / b : ℕ) : ℝ) ≤ (a:ℝ) / b * P * Sc := by
      refine (cast_floor_le _ _).trans ?_
      rw [Nat.cast_mul, mul_assoc, div_mul_eq_mul_div]; gcongr
    have hi : (a:ℝ) / b * P * Sc ≤ (cdiv (a * ph) b : ℝ) := by
      refine le_trans ?_ (le_cast_cdiv _ hb)
      rw [Nat.cast_mul, mul_assoc, div_mul_eq_mul_div]; gcongr
    unfold Enc at ih ⊢
    simp only [stirSum, stirVal]
    cases s
    · simp only [Bool.false_eq_true, ite_false]
      rw [add_mul, neg_mul]
      simp only [Int.cast_sub, Int.cast_natCast]
      constructor <;> linarith [ih.1, ih.2]
    · simp only [ite_true]
      rw [add_mul]
      simp only [Int.cast_add, Int.cast_natCast]
      constructor <;> linarith [ih.1, ih.2]

lemma stirVal_eq (w : ℝ) : stirVal (w * w) stirList w = ∑ k ∈ range 8, stirlingCoeff k * w ^ (2 * k + 1) := by
  simp only [stirList, stirVal, sum_range_succ, sum_range_zero, stirlingCoeff,
    Bool.false_eq_true, ite_false, ite_true]
  push_cast
  ring

/-! ### `log Γ(1 + a)` for `a = A/10⁶` -/

/-- Bounds for `log(2π)/2`. -/
def halfLo : ℤ := logLo 628318530717958647692 (10 ^ 20) / 2
def halfHi : ℤ := (logHi 628318530717958647694 (10 ^ 20) + 1) / 2

lemma half_spec : Enc halfLo halfHi (log (2 * π) / 2) := by
  have l := (log_spec (n := 628318530717958647692) (d := 10 ^ 20) (by norm_num) (by norm_num)).1
  have h := (log_spec (n := 628318530717958647694) (d := 10 ^ 20) (by norm_num) (by norm_num)).2
  have p1 := pi_gt_d20
  have p2 := pi_lt_d20
  have m1 : log (((628318530717958647692 : ℕ) : ℝ) / ((10 ^ 20 : ℕ) : ℝ)) ≤ log (2 * π) := by
    refine log_le_log (by positivity) ?_
    push_cast; linarith
  have m2 : log (2 * π) ≤ log (((628318530717958647694 : ℕ) : ℝ) / ((10 ^ 20 : ℕ) : ℝ)) := by
    refine log_le_log (by positivity) ?_
    push_cast; linarith
  have z1 : halfLo * 2 ≤ logLo 628318530717958647692 (10 ^ 20) := by unfold halfLo; omega
  have z2 : logHi 628318530717958647694 (10 ^ 20) ≤ halfHi * 2 := by unfold halfHi; omega
  have r1 : (halfLo:ℝ) * 2 ≤ logLo 628318530717958647692 (10 ^ 20) := by exact_mod_cast z1
  have r2 : (logHi 628318530717958647694 (10 ^ 20) : ℝ) ≤ halfHi * 2 := by exact_mod_cast z2
  have s := ScR_pos.le
  have a := mul_le_mul_of_nonneg_right m1 s
  have b := mul_le_mul_of_nonneg_right m2 s
  have e : log (2 * π) / 2 * Sc = log (2 * π) * Sc / 2 := by ring
  unfold Enc
  rw [e]
  refine ⟨?_, ?_⟩
  · have := (r1.trans l).trans a
    linarith only [this]
  · have := (b.trans h).trans r2
    linarith only [this]

lemma e_million : ((1000000 : ℕ) : ℝ) = 1000000 := by norm_num

def prodQ (A : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => prodQ A n * (A + (n + 1) * 1000000)

lemma prodQ_pos (A : ℕ) : ∀ n, 0 < prodQ A n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (prodQ_pos A n) (by omega)

lemma Gamma_shift {a : ℝ} (ha : 0 ≤ a) (A : ℕ) (hA : a = (A:ℝ) / 1000000) :
    ∀ n : ℕ, Gamma (a + 1 + n) = Gamma (1 + a) * ((prodQ A n : ℝ) / 1000000 ^ n)
  | 0 => by simp [prodQ, add_comm]
  | n + 1 => by
    have h : a + 1 + n ≠ 0 := by positivity
    rw [Nat.cast_succ, ← add_assoc, Gamma_add_one h, Gamma_shift ha A hA n, prodQ, hA]
    push_cast; ring

/-- Bounds for `log Γ(1+a)` from `Z = 10⁶ (a+17)`, bounds `wl, wh` for `1/z` and
`Q = ∏ (A + j 10⁶)`. -/
def lgCore (Z wl wh Q : ℕ) : ℤ × ℤ :=
  let r := stirSum (wl * wl / Sc) (cdiv (wh * wh) Sc) stirList wl wh
  let rem := cdiv (43867 * Sc * 1000000 ^ 17) (244188 * Z ^ 17)
  (1000000 * r.1 + (Z - 500000 : ℕ) * logLo Z 1000000 - Z * Sc + 1000000 * halfLo
      - 1000000 * logHi Q (1000000 ^ 16),
   1000000 * (r.2 + rem) + (Z - 500000 : ℕ) * logHi Z 1000000 - Z * Sc + 1000000 * halfHi
      - 1000000 * logLo Q (1000000 ^ 16))

/-- Bounds for `log Γ(1+a)` with denominator `Sc · 10⁶`. -/
def lgPair (A : ℕ) : ℤ × ℤ :=
  lgCore (A + 17000000) (1000000 * Sc / (A + 17000000)) (cdiv (1000000 * Sc) (A + 17000000))
    (prodQ A 16)

lemma lgCore_spec {Z wl wh Q : ℕ} {z L : ℝ} (hz : z = (Z:ℝ) / 1000000) (hZ : 500000 ≤ Z)
    (w1 : (wl:ℝ) ≤ z⁻¹ * Sc) (w2 : z⁻¹ * Sc ≤ (wh:ℝ)) (Q0 : 0 < Q)
    (G : L = mu z + (z - 1 / 2) * log z - z + log (2 * π) / 2 - log ((Q:ℝ) / 1000000 ^ 16)) :
    ((lgCore Z wl wh Q).1 : ℝ) ≤ L * (Sc * 1000000) ∧
    L * (Sc * 1000000) ≤ ((lgCore Z wl wh Q).2 : ℝ) := by
  have Z0 : 0 < Z := by omega
  have ZR : (0:ℝ) < Z := by exact_mod_cast Z0
  have z0 : 0 < z := by rw [hz]; positivity
  have wi : 0 ≤ z⁻¹ := (inv_pos.2 z0).le
  have st := stirSum_spec (mul_nonneg wi wi) (mul_floor_le wi w1 w1) (le_mul_ceil wi w2 w2)
    stirList wl wh z⁻¹ (by decide) wi w1 w2
  rw [stirVal_eq] at st
  have rm := stirling_remainder z0
  have S8 : S 8 z = ∑ k ∈ range 8, stirlingCoeff k * z⁻¹ ^ (2 * k + 1) := rfl
  rw [← S8] at st
  have remb : 43867 / 244188 * z⁻¹ ^ 17 * Sc
      ≤ (cdiv (43867 * Sc * 1000000 ^ 17) (244188 * Z ^ 17) : ℝ) := by
    refine le_trans (le_of_eq ?_) (le_cast_cdiv _ (Nat.mul_pos (by norm_num) (pow_pos Z0 _)))
    rw [hz, inv_div, div_pow]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have lz := log_spec (n := Z) (d := 1000000) Z0 (by norm_num)
  have e1000 : ((1000000 : ℕ) : ℝ) = 1000000 := by norm_num
  rw [e1000, ← hz] at lz
  have lq := log_spec (n := Q) (d := 1000000 ^ 16) Q0 (pow_pos (by norm_num) _)
  have e96 : ((1000000 ^ 16 : ℕ) : ℝ) = 1000000 ^ 16 := by rw [Nat.cast_pow, e1000]
  rw [e96] at lq
  have half := half_spec
  have zsub : ((Z - 500000 : ℕ) : ℝ) = (z - 1 / 2) * 1000000 := by
    rw [Nat.cast_sub hZ, hz]; push_cast; ring
  have zr : (Z:ℝ) = z * 1000000 := by rw [hz]; ring
  have zs0 : (0:ℝ) ≤ ((Z - 500000 : ℕ) : ℝ) := Nat.cast_nonneg _
  have c1 := mul_le_mul_of_nonneg_left lz.1 zs0
  have c2 := mul_le_mul_of_nonneg_left lz.2 zs0
  have r1 := mul_le_mul_of_nonneg_right (show S 8 z ≤ mu z by linarith [rm.1]) ScR_pos.le
  have r2 := mul_le_mul_of_nonneg_right
    (show mu z ≤ S 8 z + 43867 / 244188 * z⁻¹ ^ 17 by linarith [rm.2]) ScR_pos.le
  unfold Enc at st lz lq half
  have E : L * (Sc * 1000000)
      = 1000000 * (mu z * Sc) + ((Z - 500000 : ℕ) : ℝ) * (log z * Sc) - (Z:ℝ) * Sc
        + 1000000 * (log (2 * π) / 2 * Sc)
        - 1000000 * (log ((Q:ℝ) / 1000000 ^ 16) * Sc) := by
    rw [G, zsub, zr]; ring
  rw [E]
  unfold lgCore
  dsimp only
  push_cast only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  constructor <;> nlinarith only [st.1, st.2, lq.1, lq.2, half.1, half.2, c1, c2, r1, r2, remb]

lemma lg_spec (A : ℕ) :
    ((lgPair A).1 : ℝ) ≤ log (Gamma (1 + (A:ℝ) / 1000000)) * (Sc * 1000000) ∧
    log (Gamma (1 + (A:ℝ) / 1000000)) * (Sc * 1000000) ≤ ((lgPair A).2 : ℝ) := by
  set a : ℝ := (A:ℝ) / 1000000 with ha
  have a0 : 0 ≤ a := by positivity
  have Z0 : 0 < A + 17000000 := by omega
  have ZR : (0:ℝ) < ((A + 17000000 : ℕ) : ℝ) := by exact_mod_cast Z0
  set z : ℝ := ((A + 17000000 : ℕ) : ℝ) / 1000000 with hz
  have z0 : 0 < z := by positivity
  have za : z = a + 1 + 16 := by rw [hz, ha]; push_cast; ring
  have Q0 := prodQ_pos A 16
  refine lgCore_spec hz (by omega) ?_ ?_ Q0 ?_
  · refine (cast_floor_le _ _).trans (le_of_eq ?_)
    rw [hz, inv_div, Nat.cast_mul, e_million]; ring
  · refine le_trans (le_of_eq ?_) (le_cast_cdiv _ Z0)
    rw [hz, inv_div, Nat.cast_mul, e_million]; ring
  · have gs := Gamma_shift a0 A ha 16
    rw [Nat.cast_ofNat, ← za] at gs
    have Qp : (0:ℝ) < (prodQ A 16 : ℝ) / 1000000 ^ 16 := by
      have : (0:ℝ) < prodQ A 16 := by exact_mod_cast Q0
      positivity
    have G0 : 0 < Gamma (1 + a) := Gamma_pos_of_pos (by linarith)
    unfold mu
    rw [gs, log_mul G0.ne' Qp.ne']
    ring

/-! ### The series for `P(a,x)` -/

def serLo (X A : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, t, _ => (0, t)
  | n + 1, t, m =>
    let r := serLo X A n (t * X / (1000000 * (A + m * 1000000))) (m + 1)
    (t + r.1, r.2)

def serHi (X A : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, t, _ => (0, t)
  | n + 1, t, m =>
    let r := serHi X A n (cdiv (t * X) (1000000 * (A + m * 1000000))) (m + 1)
    (t + r.1, r.2)

lemma ratio_eq {a x : ℝ} {A X : ℕ} (ha : a = (A:ℝ) / 1000000) (hx : x = (X:ℝ) / 1000000000000)
    (k : ℕ) (t : ℝ) :
    t * (X:ℝ) / ((1000000 * (A + (k + 1) * 1000000) : ℕ) : ℝ) = t * (x / (a + k + 1)) := by
  have h1 : (0:ℝ) < A + (k + 1) * 1000000 := by positivity
  have h2 : (0:ℝ) < a + k + 1 := by rw [ha]; positivity
  have e : a + k + 1 = (A + (k + 1) * 1000000) / 1000000 := by rw [ha]; ring
  rw [hx, e]; push_cast
  have := h1.ne'
  field_simp
  ring

lemma sum_term_shift (a x : ℝ) (k n : ℕ) :
    ∑ j ∈ range (n + 1), term a x (k + j) = term a x k + ∑ j ∈ range n, term a x (k + 1 + j) := by
  rw [sum_range_succ', add_comm, add_zero]
  exact congrArg _ (sum_congr rfl (fun j _ => by rw [add_assoc, add_comm 1]))

lemma serLo_spec {a x : ℝ} {A X : ℕ} (ha : a = (A:ℝ) / 1000000)
    (hx : x = (X:ℝ) / 1000000000000) : ∀ (n t k : ℕ), (t:ℝ) ≤ term a x k * Sc →
      ((serLo X A n t (k + 1)).1 : ℝ) ≤ (∑ j ∈ range n, term a x (k + j)) * Sc
  | 0, _, _, _ => by simp [serLo]
  | n + 1, t, k, h => by
    have x0 : 0 ≤ x := by rw [hx]; positivity
    have a0 : 0 ≤ a := by rw [ha]; positivity
    have nxt : ((t * X / (1000000 * (A + (k + 1) * 1000000)) : ℕ) : ℝ)
        ≤ term a x (k + 1) * Sc := by
      refine (cast_floor_le _ _).trans ?_
      rw [Nat.cast_mul t X, ratio_eq ha hx, term, mul_right_comm]
      exact mul_le_mul_of_nonneg_right h (div_nonneg x0 (by positivity))
    have ih := serLo_spec ha hx n _ (k + 1) nxt
    rw [sum_term_shift, add_mul]
    simp only [serLo, Nat.cast_add]
    exact add_le_add h ih

lemma serHi_spec {a x : ℝ} {A X : ℕ} (ha : a = (A:ℝ) / 1000000)
    (hx : x = (X:ℝ) / 1000000000000) : ∀ (n t k : ℕ), term a x k * Sc ≤ (t:ℝ) →
      (∑ j ∈ range n, term a x (k + j)) * Sc ≤ ((serHi X A n t (k + 1)).1 : ℝ) ∧
      term a x (k + n) * Sc ≤ ((serHi X A n t (k + 1)).2 : ℝ)
  | 0, _, _, h => by simp [serHi, h]
  | n + 1, t, k, h => by
    have x0 : 0 ≤ x := by rw [hx]; positivity
    have a0 : 0 ≤ a := by rw [ha]; positivity
    have nxt : term a x (k + 1) * Sc
        ≤ (cdiv (t * X) (1000000 * (A + (k + 1) * 1000000)) : ℝ) := by
      refine le_trans ?_ (le_cast_cdiv _ (Nat.mul_pos (by norm_num) (by omega)))
      rw [Nat.cast_mul t X, ratio_eq ha hx, term, mul_right_comm]
      exact mul_le_mul_of_nonneg_right h (div_nonneg x0 (by positivity))
    have ih := serHi_spec ha hx n _ (k + 1) nxt
    rw [sum_term_shift, add_mul]
    simp only [serHi, Nat.cast_add]
    refine ⟨add_le_add h ih.1, ?_⟩
    rw [show k + (n + 1) = k + 1 + n by omega]; exact ih.2

/-! ### `log (2 P(a,x))` -/

def sLo (A X : ℕ) : ℕ := (serLo X A 41 Sc 1).1
def sHi (A X : ℕ) : ℕ := let r := serHi X A 41 Sc 1; r.1 + 2 * r.2

/-- Bounds for `log(2 P(a,x))` with denominator `Sc · 10¹²`. -/
def cdfLo (A X : ℕ) (lg : ℤ) : ℤ :=
  A * 1000000 * logLo X 1000000000000 - X * Sc - 1000000 * lg
    + 1000000000000 * (logLo (sLo A X) Sc + LN2lo)

def cdfHi (A X : ℕ) (lg : ℤ) : ℤ :=
  A * 1000000 * logHi X 1000000000000 - X * Sc - 1000000 * lg
    + 1000000000000 * (logHi (sHi A X) Sc + LN2hi)

lemma cdf_spec {A X : ℕ} (hA : 0 < A) (hX : 0 < X)
    (hr : 2 * X ≤ 1000000 * (A + 42 * 1000000)) (hs : 0 < sLo A X) :
    let a : ℝ := (A:ℝ) / 1000000
    let x : ℝ := (X:ℝ) / 1000000000000
    (cdfLo A X (lgPair A).2 : ℝ) ≤ log (2 * P a x) * (Sc * 1000000000000) ∧
    log (2 * P a x) * (Sc * 1000000000000) ≤ (cdfHi A X (lgPair A).1 : ℝ) := by
  intro a x
  have AR : (0:ℝ) < A := by exact_mod_cast hA
  have XR : (0:ℝ) < X := by exact_mod_cast hX
  have a0 : 0 < a := by positivity
  have x0 : 0 < x := by positivity
  have hxa : x / (a + 41 + 1) ≤ 1 / 2 := by
    have h : (2:ℝ) * X ≤ 1000000 * (A + 42 * 1000000) := by exact_mod_cast hr
    rw [div_le_iff₀ (by positivity)]
    simp only [a, x]
    linarith
  have r1 : x < a + (41:ℕ) + 1 := by
    rw [div_le_iff₀ (by positivity)] at hxa
    push_cast; linarith
  have tb := tsum_term_bounds a0.le x0.le 41 r1
  have t0 : (Sc:ℝ) = term a x 0 * Sc := by simp [term]
  have L := serLo_spec (a := a) (x := x) (A := A) (X := X) rfl rfl 41 Sc 0 t0.le
  have H := serHi_spec (a := a) (x := x) (A := A) (X := X) rfl rfl 41 Sc 0 t0.ge
  simp only [zero_add] at L H
  have Llo : (sLo A X : ℝ) ≤ (∑' n, term a x n) * Sc :=
    L.trans (mul_le_mul_of_nonneg_right tb.1 ScR_pos.le)
  have Hhi : (∑' n, term a x n) * Sc ≤ (sHi A X : ℝ) := by
    have tail : term a x 41 / (1 - x / (a + (41:ℕ) + 1)) ≤ 2 * term a x 41 := by
      have : 1 / 2 ≤ 1 - x / (a + (41:ℕ) + 1) := by push_cast; linarith
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left this
        (mul_nonneg zero_le_two (term_nonneg a0.le x0.le 41))
      linarith
    have := mul_le_mul_of_nonneg_right (tb.2.trans (add_le_add le_rfl tail)) ScR_pos.le
    unfold sHi
    push_cast
    linarith [H.1, H.2]
  set T := ∑' n, term a x n with hT
  have lpos : (0:ℝ) < sLo A X := by exact_mod_cast hs
  have T0 : 0 < T := by
    have h := lpos.trans_le Llo
    exact (pos_iff_pos_of_mul_pos h).2 ScR_pos
  have hpos : 0 < sHi A X := by
    have : (0:ℝ) < sHi A X := (mul_pos T0 ScR_pos).trans_le Hhi
    exact_mod_cast this
  have l1 := (log_spec hs Sc_pos).1
  have l2 := (log_spec hpos Sc_pos).2
  have m1 : log ((sLo A X : ℝ) / Sc) ≤ log T :=
    log_le_log (div_pos lpos ScR_pos) ((div_le_iff₀ ScR_pos).2 Llo)
  have m2 : log T ≤ log ((sHi A X : ℝ) / Sc) :=
    log_le_log T0 ((le_div_iff₀ ScR_pos).2 Hhi)
  have lx := log_spec (n := X) (d := 1000000000000) hX (by norm_num)
  have e12 : ((1000000000000 : ℕ) : ℝ) = 1000000000000 := by norm_num
  rw [e12] at lx
  change Enc _ _ (log x) at lx
  have G0 : 0 < Gamma (1 + a) := Gamma_pos_of_pos (by linarith)
  have E : log (2 * P a x) = log 2 + a * log x - x - log (Gamma (1 + a)) + log T := by
    rw [P_series a0 x0, ← hT]
    have h1 := rpow_pos_of_pos x0 a
    rw [log_mul two_ne_zero (mul_pos (div_pos (mul_pos h1 (exp_pos _)) G0) T0).ne',
      log_mul (div_pos (mul_pos h1 (exp_pos _)) G0).ne' T0.ne',
      log_div (mul_pos h1 (exp_pos _)).ne' G0.ne', log_mul h1.ne' (exp_pos _).ne',
      log_rpow x0, log_exp]
    ring
  have lg := lg_spec A
  change _ ∧ _ at lg
  have E' : log (2 * P a x) * (Sc * 1000000000000)
      = (A:ℝ) * 1000000 * (log x * Sc) - (X:ℝ) * Sc
        - 1000000 * (log (Gamma (1 + a)) * (Sc * 1000000))
        + 1000000000000 * (log T * Sc + log 2 * Sc) := by
    rw [E]; simp only [a, x]; ring
  have k : (0:ℝ) ≤ A * 1000000 := by positivity
  have c1 := mul_le_mul_of_nonneg_left lx.1 k
  have c2 := mul_le_mul_of_nonneg_left lx.2 k
  have L2 := LN2_enc
  unfold Enc at L2
  have s1 := mul_le_mul_of_nonneg_right m1 ScR_pos.le
  have s2 := mul_le_mul_of_nonneg_right m2 ScR_pos.le
  have lg1 : ((lgPair A).1 : ℝ) ≤ log (Gamma (1 + a)) * (Sc * 1000000) := lg.1
  have lg2 : log (Gamma (1 + a)) * (Sc * 1000000) ≤ ((lgPair A).2 : ℝ) := lg.2
  rw [E']
  unfold cdfLo cdfHi
  push_cast only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  constructor <;> linarith [L2.1, L2.2]

end LyonGammaMedian
