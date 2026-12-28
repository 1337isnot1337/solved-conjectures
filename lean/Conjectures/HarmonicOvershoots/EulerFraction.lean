import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The convergents of `e`

Euler's expansion `e = [2; 1, 2, 1, 1, 4, 1, 1, 6, 1, …]` is used here in the form of three
sequences of convergents together with integral formulas for their errors, as in Cohn's proof. We
prove Legendre's criterion directly for these sequences.
-/

namespace HarmonicOvershoots

open intervalIntegral

/-- The error integral of the convergents of the first kind. -/
noncomputable def ea (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n / n.factorial * Real.exp x

/-- The error integral of the convergents of the second kind. -/
noncomputable def eb (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ (n + 1) * (1 - x) ^ n / n.factorial * Real.exp x

/-- The error integral of the convergents of the third kind. -/
noncomputable def ec (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ (n + 1) / n.factorial * Real.exp x

lemma integral_poly_exp_pos (i j n : ℕ) :
    0 < ∫ x in (0 : ℝ)..1, x ^ i * (1 - x) ^ j / n.factorial * Real.exp x := by
  refine intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable (by fun_prop) _ _) ?_ one_pos
  intro x hx
  have h1 : 0 < x := hx.1
  have h2 : 0 < 1 - x := by linarith [hx.2]
  positivity

lemma ea_pos (n : ℕ) : 0 < ea n := integral_poly_exp_pos _ _ _
lemma eb_pos (n : ℕ) : 0 < eb n := integral_poly_exp_pos _ _ _
lemma ec_pos (n : ℕ) : 0 < ec n := integral_poly_exp_pos _ _ _

lemma ea_eq (n : ℕ) : ea n = eb n + ec n := by
  unfold ea eb ec
  rw [← integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  congr 1; funext x; ring

lemma ea_succ (n : ℕ) : ea (n + 1) = eb n - ec n := by
  have h := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun x => x ^ (n + 1) * (1 - x) ^ (n + 1) / (n + 1).factorial * Real.exp x)
    (f' := fun x => x ^ n * (1 - x) ^ (n + 1) / n.factorial * Real.exp x -
      x ^ (n + 1) * (1 - x) ^ n / n.factorial * Real.exp x +
      x ^ (n + 1) * (1 - x) ^ (n + 1) / (n + 1).factorial * Real.exp x)
    (fun x _ => by
      have h1 := ((((hasDerivAt_id' x).pow (n + 1)).mul
        (((hasDerivAt_id' x).const_sub 1).pow (n + 1))).div_const
          ((n + 1).factorial : ℝ)).mul (Real.hasDerivAt_exp x)
      refine h1.congr_deriv ?_
      have h2 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      have h3 : (n : ℝ) + 1 ≠ 0 := by positivity
      simp only [Nat.factorial_succ, Nat.add_sub_cancel, Pi.pow_apply, Pi.mul_apply]
      push_cast
      field_simp
      ring)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at h
  simp only [sub_self, ne_eq, Nat.succ_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    mul_zero, zero_div] at h
  unfold ea eb ec
  linarith

lemma eb_succ (n : ℕ) : eb (n + 1) = ec n - 2 * (n + 1) * ea (n + 1) := by
  have h := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun x => x ^ (n + 1) * (1 - x) ^ (n + 2) / (n + 1).factorial * Real.exp x)
    (f' := fun x => x ^ n * (1 - x) ^ (n + 1) / n.factorial * Real.exp x -
      (2 * (n + 1) + 1) * (x ^ (n + 1) * (1 - x) ^ (n + 1) / (n + 1).factorial * Real.exp x) +
      x ^ (n + 1) * (1 - x) ^ (n + 1 + 1) / (n + 1).factorial * Real.exp x)
    (fun x _ => by
      have h1 := ((((hasDerivAt_id' x).pow (n + 1)).mul
        (((hasDerivAt_id' x).const_sub 1).pow (n + 2))).div_const
          ((n + 1).factorial : ℝ)).mul (Real.hasDerivAt_exp x)
      refine h1.congr_deriv ?_
      have h2 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      have h3 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h4 : n + 2 - 1 = n + 1 := rfl
      simp only [Nat.factorial_succ, Nat.add_sub_cancel, Pi.pow_apply, Pi.mul_apply, h4]
      push_cast
      field_simp
      ring)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_const_mul] at h
  simp only [sub_self, ne_eq, Nat.succ_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    mul_zero, zero_div] at h
  have h5 := ea_eq (n + 1)
  change ec n - (2 * (n + 1) + 1) * ea (n + 1) + ec (n + 1) = 0 at h
  linarith

lemma ea_zero : ea 0 = Real.exp 1 - 1 := by
  unfold ea; simp

lemma eb_zero : eb 0 = 1 := by
  have h := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun x => (x - 1) * Real.exp x) (f' := fun x => x * Real.exp x)
    (fun x _ => (((hasDerivAt_id' x).sub_const 1).mul
      (Real.hasDerivAt_exp x)).congr_deriv (by ring))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  unfold eb
  simpa using h

/-- The three convergents with index `n`, as pairs of a denominator and a numerator. -/
def conv : ℕ → (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((1, 1), (0, 1), (1, 2))
  | n + 1 =>
    let A := (conv n).2.1 + (conv n).2.2
    let B := (2 * ((n : ℤ) + 1)) • A + (conv n).2.2
    (A, B, B + A)

/-- Denominators of the first kind. -/
def QA (n : ℕ) : ℤ := (conv n).1.1
/-- Numerators of the first kind. -/
def PA (n : ℕ) : ℤ := (conv n).1.2
/-- Denominators of the second kind. -/
def QB (n : ℕ) : ℤ := (conv n).2.1.1
/-- Numerators of the second kind. -/
def PB (n : ℕ) : ℤ := (conv n).2.1.2
/-- Denominators of the third kind. -/
def QC (n : ℕ) : ℤ := (conv n).2.2.1
/-- Numerators of the third kind. -/
def PC (n : ℕ) : ℤ := (conv n).2.2.2

lemma QA_succ (n : ℕ) : QA (n + 1) = QB n + QC n := rfl
lemma PA_succ (n : ℕ) : PA (n + 1) = PB n + PC n := rfl
lemma QB_succ (n : ℕ) : QB (n + 1) = 2 * ((n : ℤ) + 1) * QA (n + 1) + QC n := rfl
lemma PB_succ (n : ℕ) : PB (n + 1) = 2 * ((n : ℤ) + 1) * PA (n + 1) + PC n := rfl
lemma QC_eq (n : ℕ) : QC n = QB n + QA n := by cases n <;> rfl
lemma PC_eq (n : ℕ) : PC n = PB n + PA n := by cases n <;> rfl

/-- The error formulas. -/
lemma errors (n : ℕ) : (QA n : ℝ) * Real.exp 1 - PA n = (-1) ^ n * ea n ∧
    (PB n : ℝ) - QB n * Real.exp 1 = (-1) ^ n * eb n ∧
    (QC n : ℝ) * Real.exp 1 - PC n = (-1) ^ n * ec n := by
  induction n with
  | zero =>
    have h1 := ea_eq 0
    rw [ea_zero, eb_zero] at h1
    refine ⟨?_, ?_, ?_⟩
    · rw [ea_zero]; simp [QA, PA, conv]
    · rw [eb_zero]; simp [QB, PB, conv]
    · simp [QC, PC, conv]; linarith
  | succ n ih =>
    obtain ⟨-, h2, h3⟩ := ih
    have a : (QA (n + 1) : ℝ) * Real.exp 1 - PA (n + 1) = (-1) ^ (n + 1) * ea (n + 1) := by
      rw [QA_succ, PA_succ, ea_succ, pow_succ]; push_cast; linear_combination h3 - h2
    have b : (PB (n + 1) : ℝ) - QB (n + 1) * Real.exp 1 = (-1) ^ (n + 1) * eb (n + 1) := by
      rw [QB_succ, PB_succ, eb_succ]; push_cast
      rw [pow_succ] at a ⊢
      linear_combination -h3 - 2 * ((n : ℝ) + 1) * a
    refine ⟨a, b, ?_⟩
    rw [QC_eq, PC_eq]; push_cast
    linear_combination a - b + (-1) ^ (n + 1) * ea_eq (n + 1)

lemma Q_nonneg (n : ℕ) : 1 ≤ QA n ∧ 0 ≤ QB n ∧ 1 ≤ QC n := by
  induction n with
  | zero => simp [QA, QB, QC, conv]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have a : 1 ≤ QA (n + 1) := by rw [QA_succ]; omega
    have b : 0 ≤ QB (n + 1) := by rw [QB_succ]; positivity
    exact ⟨a, b, by rw [QC_eq]; omega⟩

lemma QB_ge (n : ℕ) : 2 * ((n : ℤ) + 1) * QA (n + 1) + 1 ≤ QB (n + 1) := by
  rw [QB_succ]; have := (Q_nonneg n).2.2; omega

lemma QA_le_QB (n : ℕ) : QA (n + 1) < QB (n + 1) := by
  have h1 := QB_ge n
  have h2 := (Q_nonneg (n + 1)).1
  nlinarith [(Nat.cast_nonneg n : (0 : ℤ) ≤ n)]

/-- Neighbouring convergents have determinant one, written with the errors. -/
lemma unimodular (n : ℕ) : (QA n : ℝ) * eb n + QB n * ea n = 1 := by
  induction n with
  | zero => rw [eb_zero]; simp [QA, QB, conv]
  | succ n ih =>
    rw [QB_succ, eb_succ]
    push_cast
    have h1 : (QC n : ℝ) = QB n + QA n := by exact_mod_cast QC_eq n
    have h2 : (QA (n + 1) : ℝ) = QB n + QC n := by exact_mod_cast QA_succ n
    rw [h2, ea_succ, h1]
    linear_combination ih - (QB n : ℝ) * ea_eq n

lemma dets (n : ℕ) : PA n * QB n - PB n * QA n = -(-1) ^ n ∧
    PB n * QC n - PC n * QB n = (-1) ^ n ∧
    PC n * QA (n + 1) - PA (n + 1) * QC n = -(-1) ^ n := by
  have key : ∀ n, PA n * QB n - PB n * QA n = -(-1) ^ n := by
    intro n
    induction n with
    | zero => simp [PA, PB, QA, QB, conv]
    | succ n ih =>
      rw [QB_succ, PB_succ, QA_succ, PA_succ, QC_eq, PC_eq, pow_succ]
      linear_combination -ih
  refine ⟨key n, ?_, ?_⟩
  · rw [QC_eq, PC_eq]; linear_combination -(key n)
  · rw [QA_succ, PA_succ, QC_eq, PC_eq]; linear_combination key n

/-- Legendre's criterion for one pair of neighbouring convergents. -/
lemma legendre_step {p q p' q' P Q : ℤ} {t : ℝ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hq : 0 < q) (hqQ : q ≤ Q) (hQq' : Q < q')
    (hdet : p * q' - p' * q = 1 ∨ p * q' - p' * q = -1)
    (h1 : 0 < σ * (q * t - p)) (h2 : 0 < σ * (p' - q' * t))
    (h : (Q : ℝ) * |Q * t - P| < 1 / 2) : ∃ g : ℤ, P = g * p ∧ Q = g * q := by
  obtain ⟨x, y, hP, hQ, hy⟩ : ∃ x y : ℤ, P = x * p + y * p' ∧ Q = x * q + y * q' ∧
      |y| = |P * q - Q * p| := by
    rcases hdet with hd | hd
    · refine ⟨P * q' - Q * p', Q * p - P * q, ?_, ?_, abs_sub_comm _ _⟩
      · linear_combination -P * hd
      · linear_combination -Q * hd
    · refine ⟨Q * p' - P * q', P * q - Q * p, ?_, ?_, rfl⟩
      · linear_combination P * hd
      · linear_combination Q * hd
  by_cases hy0 : y = 0
  · exact ⟨x, by rw [hP, hy0]; ring, by rw [hQ, hy0]; ring⟩
  exfalso
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqQr : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hPr : (P : ℝ) = x * p + y * p' := by exact_mod_cast hP
  have hQr : (Q : ℝ) = x * q + y * q' := by exact_mod_cast hQ
  have hform : σ * (Q * t - P) = x * (σ * (q * t - p)) - y * (σ * (p' - q' * t)) := by
    rw [hPr, hQr]; ring
  have habs : |(Q : ℝ) * t - P| = |σ * (Q * t - P)| := by rw [abs_mul, hσa, one_mul]
  have hle : |(q : ℝ) * t - p| ≤ |(Q : ℝ) * t - P| := by
    have e1 : |(q : ℝ) * t - p| = σ * (q * t - p) := by
      rw [← abs_of_pos h1, abs_mul, hσa, one_mul]
    rw [e1, habs, hform]
    rcases lt_or_gt_of_ne hy0 with hy1 | hy1
    · have hx : 1 ≤ x := by
        by_contra hx
        have : x * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) hq.le
        have : y * q' ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
      have hxr : (1 : ℝ) ≤ x := by exact_mod_cast hx
      have hyr : (y : ℝ) < 0 := by exact_mod_cast hy1
      refine le_trans ?_ (le_abs_self _)
      nlinarith
    · have hx : x ≤ -1 := by
        by_contra hx
        have h3 : 0 ≤ x * q := mul_nonneg (by omega) hq.le
        have h4 : q' ≤ y * q' := le_mul_of_one_le_left (by omega) hy1
        omega
      have hxr : (x : ℝ) ≤ -1 := by exact_mod_cast hx
      have hyr : (0 : ℝ) < y := by exact_mod_cast hy1
      refine le_trans ?_ (neg_le_abs _)
      nlinarith
  have hyr : (1 : ℝ) ≤ |(P : ℝ) * q - Q * p| := by
    have : (1 : ℤ) ≤ |P * q - Q * p| := hy ▸ Int.one_le_abs hy0
    exact_mod_cast this
  have h3 : |(P : ℝ) * q - Q * p| ≤ q * |(Q : ℝ) * t - P| + Q * |(q : ℝ) * t - p| := by
    have : (P : ℝ) * q - Q * p = Q * (q * t - p) - q * (Q * t - P) := by ring
    rw [this]
    refine (abs_sub _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_pos hqr, abs_of_pos (hqr.trans_le hqQr)]; ring
  have h4 : (q : ℝ) * |(Q : ℝ) * t - P| ≤ Q * |(Q : ℝ) * t - P| :=
    mul_le_mul_of_nonneg_right hqQr (abs_nonneg _)
  have h5 : (Q : ℝ) * |(q : ℝ) * t - p| ≤ Q * |(Q : ℝ) * t - P| :=
    mul_le_mul_of_nonneg_left hle (by linarith)
  linarith

lemma QA_growth (n : ℕ) : (n.factorial : ℤ) ≤ QA (n + 1) := by
  induction n with
  | zero => simp [QA, conv]
  | succ n ih =>
    have h1 := QB_ge n
    have h2 : QA (n + 1 + 1) = QB (n + 1) + QC (n + 1) := QA_succ _
    have h3 := (Q_nonneg (n + 1)).2.2
    rw [Nat.factorial_succ]
    push_cast
    nlinarith [(Nat.cast_nonneg n : (0 : ℤ) ≤ n), (Q_nonneg (n + 1)).1]

/-- **Legendre's criterion for `e`.** An approximation with `Q |Q e - P| < 1/2` is a multiple of one
of the listed convergents. Coprimality is not assumed. -/
theorem classify {P Q : ℤ} (hQ : 1 ≤ Q) (h : (Q : ℝ) * |Q * Real.exp 1 - P| < 1 / 2) :
    ∃ (n : ℕ) (g : ℤ), 1 ≤ n ∧ ((P = g * PA n ∧ Q = g * QA n) ∨ (P = g * PB n ∧ Q = g * QB n) ∨
      (P = g * PC n ∧ Q = g * QC n)) := by
  classical
  have hex : ∃ n, Q < QA (n + 1) := by
    refine ⟨Q.toNat + 1, ?_⟩
    have h1 := QA_growth (Q.toNat + 1)
    have h2 : ((Q.toNat + 1 : ℕ) : ℤ) ≤ ((Q.toNat + 1).factorial : ℤ) := by
      exact_mod_cast Nat.self_le_factorial _
    push_cast at h2
    omega
  have h1 := Nat.find_spec hex
  have h2 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at h1
    have : QA (0 + 1) = 1 := by simp [QA, conv]
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h2
  have h3 : QA (n + 1) ≤ Q := not_lt.1 (Nat.find_min hex (by omega))
  rw [hn] at h1
  set N := n + 1 with hN
  have hsgn : ((-1 : ℝ)) ^ N = 1 ∨ ((-1 : ℝ)) ^ N = -1 := neg_one_pow_eq_or ℝ N
  have hsgn' : -((-1 : ℝ)) ^ N = 1 ∨ -((-1 : ℝ)) ^ N = -1 := by
    rcases hsgn with h | h <;> rw [h] <;> simp
  have hsq : ((-1 : ℝ)) ^ N * (-1) ^ N = 1 := by rw [← mul_pow]; simp
  have hsgnZ : ((-1 : ℤ)) ^ N = 1 ∨ ((-1 : ℤ)) ^ N = -1 := neg_one_pow_eq_or ℤ N
  obtain ⟨e1, e2, e3⟩ := errors N
  obtain ⟨e4, -, -⟩ := errors (N + 1)
  obtain ⟨d1, d2, d3⟩ := dets N
  have hAB : QA N < QB N := QA_le_QB n
  have hA := (Q_nonneg N).1
  have pa := ea_pos N
  have pb := eb_pos N
  have pc := ec_pos N
  have pa' := ea_pos (N + 1)
  by_cases c1 : Q < QB N
  · obtain ⟨g, hg⟩ := legendre_step (p := PA N) (q := QA N) (p' := PB N) (q' := QB N) hsgn
      (by omega) h3 c1 (by rw [d1]; rcases hsgnZ with h | h <;> rw [h] <;> simp)
      (by rw [e1, ← mul_assoc, hsq, one_mul]; exact pa)
      (by rw [e2, ← mul_assoc, hsq, one_mul]; exact pb) h
    exact ⟨N, g, by omega, Or.inl hg⟩
  by_cases c2 : Q < QC N
  · obtain ⟨g, hg⟩ := legendre_step (p := PB N) (q := QB N) (p' := PC N) (q' := QC N) hsgn'
      (by omega) (not_lt.1 c1) c2 (by rw [d2]; exact hsgnZ)
      (by
        have : -(-1 : ℝ) ^ N * (QB N * Real.exp 1 - PB N) = eb N := by
          linear_combination (-1) ^ N * e2 + eb N * hsq
        rw [this]; exact pb)
      (by
        have : -(-1 : ℝ) ^ N * (PC N - QC N * Real.exp 1) = ec N := by
          linear_combination (-1) ^ N * e3 + ec N * hsq
        rw [this]; exact pc) h
    exact ⟨N, g, by omega, Or.inr (Or.inl hg)⟩
  · obtain ⟨g, hg⟩ := legendre_step (p := PC N) (q := QC N) (p' := PA (N + 1)) (q' := QA (N + 1))
      hsgn (by have := (Q_nonneg N).2.2; omega) (not_lt.1 c2) h1
      (by rw [d3]; rcases hsgnZ with h | h <;> rw [h] <;> simp)
      (by rw [e3, ← mul_assoc, hsq, one_mul]; exact pc)
      (by
        have : (-1 : ℝ) ^ N * (PA (N + 1) - QA (N + 1) * Real.exp 1) = ea (N + 1) := by
          rw [pow_succ] at e4
          linear_combination -(-1) ^ N * e4 + ea (N + 1) * hsq
        rw [this]; exact pa') h
    exact ⟨N, g, by omega, Or.inr (Or.inr hg)⟩

end HarmonicOvershoots
