import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continued fractions with positive digits

`conv a n` is the finite continued fraction `[0; a 0, …, a (n-1)]`, `val a` its limit.
`digitSet N` is the set of limits with all digits in `{1, …, N}`, and `badlyApproximable`
is the usual set of badly approximable reals.
-/

open Filter Topology

namespace SimmonsWeissHausdorff

/-- The recursion `u (n+2) = a n * u (n+1) + u n`. -/
def contin (a : ℕ → ℕ) (u0 u1 : ℕ) : ℕ → ℕ
  | 0 => u0
  | 1 => u1
  | n + 2 => a n * contin a u0 u1 (n + 1) + contin a u0 u1 n

/-- `pp a (n+1)` is the numerator `p_n` of the `n`-th convergent; `pp a 0 = p_{-1} = 1`. -/
def pp (a : ℕ → ℕ) : ℕ → ℕ := contin a 1 0

/-- `qq a (n+1)` is the denominator `q_n` of the `n`-th convergent; `qq a 0 = q_{-1} = 0`. -/
def qq (a : ℕ → ℕ) : ℕ → ℕ := contin a 0 1

@[simp] lemma pp_zero (a) : pp a 0 = 1 := rfl
@[simp] lemma pp_one (a) : pp a 1 = 0 := rfl
lemma pp_add_two (a n) : pp a (n + 2) = a n * pp a (n + 1) + pp a n := rfl
@[simp] lemma qq_zero (a) : qq a 0 = 0 := rfl
@[simp] lemma qq_one (a) : qq a 1 = 1 := rfl
lemma qq_add_two (a n) : qq a (n + 2) = a n * qq a (n + 1) + qq a n := rfl

/-- The matrix `!![0, 1; 1, d]` of one digit. -/
def digitMatrix (d : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, (d : ℤ)]

/-- The product of the first `n` digit matrices. -/
def mat (a : ℕ → ℕ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(pp a n : ℤ), pp a (n + 1); (qq a n : ℤ), qq a (n + 1)]

lemma mat_zero (a) : mat a 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat]

lemma mat_succ (a n) : mat a (n + 1) = mat a n * digitMatrix (a n) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat, digitMatrix, Matrix.mul_apply, Fin.sum_univ_two, pp_add_two, qq_add_two] <;> ring

lemma det_mat (a n) : (mat a n).det = (-1) ^ n := by
  induction n with
  | zero => simp [mat_zero]
  | succ n ih =>
    rw [mat_succ, Matrix.det_mul, ih, pow_succ]
    simp [digitMatrix, Matrix.det_fin_two]

lemma det_pq (a n) :
    (pp a n : ℝ) * qq a (n + 1) - pp a (n + 1) * qq a n = (-1) ^ n := by
  have h := det_mat a n
  rw [Matrix.det_fin_two] at h
  simp only [mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at h
  exact_mod_cast h

/-- All digits are positive. -/
def Pos (a : ℕ → ℕ) : Prop := ∀ i, 1 ≤ a i

/-- The shifted digit sequence. -/
def shift (n : ℕ) (a : ℕ → ℕ) : ℕ → ℕ := fun i => a (n + i)

lemma Pos.shift {a} (ha : Pos a) (n) : Pos (shift n a) := fun i => ha (n + i)

lemma qq_pos {a} (ha : Pos a) (n : ℕ) : 1 ≤ qq a (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qq_add_two]
    have := Nat.mul_le_mul (ha n) ih
    omega

lemma qq_mono {a} (ha : Pos a) (n : ℕ) : qq a n ≤ qq a (n + 1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [qq_add_two]
    have := Nat.mul_le_mul_right (qq a (n + 1)) (ha n)
    omega

lemma le_qq {a} (ha : Pos a) (n : ℕ) : n ≤ qq a (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => exact qq_pos ha 1
    | succ n =>
      rw [qq_add_two]
      have h1 := Nat.mul_le_mul_right (qq a (n + 1 + 1)) (ha (n + 1))
      have h2 := qq_pos ha n
      omega

lemma pp_le_qq {a} (ha : Pos a) (n : ℕ) : pp a (n + 1) ≤ qq a (n + 1) := by
  have key : ∀ n, pp a (n + 1) ≤ qq a (n + 1) ∧ pp a (n + 2) ≤ qq a (n + 2) := by
    intro n
    induction n with
    | zero => exact ⟨by simp, by simpa [pp_add_two, qq_add_two] using ha 0⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [pp_add_two a (n + 1), qq_add_two a (n + 1)]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ ih.2) ih.1
  exact (key n).1

/-- `[0; a 0, …, a (n-1) + t]`, written with the continuants. -/
noncomputable def frac (a : ℕ → ℕ) (n : ℕ) (t : ℝ) : ℝ :=
  ((pp a n : ℝ) * t + pp a (n + 1)) / ((qq a n : ℝ) * t + qq a (n + 1))

/-- The denominator of `frac`. -/
noncomputable def den (a : ℕ → ℕ) (n : ℕ) (t : ℝ) : ℝ := (qq a n : ℝ) * t + qq a (n + 1)

lemma qq_le_den {a} {n} {t : ℝ} (ht : 0 ≤ t) : (qq a (n + 1) : ℝ) ≤ den a n t := by
  unfold den
  have : (0 : ℝ) ≤ (qq a n : ℝ) * t := by positivity
  linarith

lemma den_pos {a} (ha : Pos a) (n) {t : ℝ} (ht : 0 ≤ t) : 0 < den a n t := by
  have h1 : (1 : ℝ) ≤ qq a (n + 1) := by exact_mod_cast qq_pos ha n
  linarith [qq_le_den (a := a) (n := n) ht]

lemma den_le {a} (ha : Pos a) (n) {t : ℝ} (ht : t ≤ 1) : den a n t ≤ 2 * qq a (n + 1) := by
  have h1 : (qq a n : ℝ) ≤ qq a (n + 1) := by exact_mod_cast qq_mono ha n
  have h2 : (qq a n : ℝ) * t ≤ qq a n := by
    have : (0 : ℝ) ≤ qq a n := by positivity
    nlinarith
  unfold den
  linarith

@[simp] lemma frac_zero (a) (t : ℝ) : frac a 0 t = t := by simp [frac]

lemma frac_one (a) (t : ℝ) : frac a 1 t = 1 / (a 0 + t) := by
  simp [frac, pp_add_two, qq_add_two, add_comm]

lemma frac_succ {a} (ha : Pos a) (n) {t : ℝ} (ht : 0 ≤ t) :
    frac a (n + 1) t = frac a n (1 / (a n + t)) := by
  have h0 : (0 : ℝ) < a n + t := by
    have : (1 : ℝ) ≤ a n := by exact_mod_cast ha n
    linarith
  have h1 := (den_pos ha (n + 1) ht).ne'
  have h2 := (den_pos ha n (t := 1 / (a n + t)) (by positivity)).ne'
  unfold den at h1 h2
  unfold frac
  rw [div_eq_div_iff h1 h2, pp_add_two, qq_add_two]
  push_cast
  field_simp
  ring

lemma frac_add {a} (ha : Pos a) (n m) {t : ℝ} (ht : 0 ≤ t) :
    frac a (n + m) t = frac a n (frac (shift n a) m t) ∧ 0 ≤ frac (shift n a) m t := by
  induction m generalizing t with
  | zero => simpa using ht
  | succ m ih =>
    have h0 : (0 : ℝ) ≤ 1 / (a (n + m) + t) := by positivity
    have h1 : frac (shift n a) (m + 1) t = frac (shift n a) m (1 / (a (n + m) + t)) :=
      frac_succ (ha.shift n) m ht
    rw [h1, ← Nat.add_assoc, frac_succ ha (n + m) ht]
    exact ih h0

lemma frac_mem {a} (ha : Pos a) (n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    frac a n t ∈ Set.Icc (0 : ℝ) 1 := by
  induction n generalizing t with
  | zero => simpa using ht
  | succ n ih =>
    rw [frac_succ ha n ht.1]
    have h1 : (1 : ℝ) ≤ a n := by exact_mod_cast ha n
    have h0 : (0 : ℝ) < a n + t := by linarith [ht.1]
    exact ih ⟨by positivity, by rw [div_le_one h0]; linarith [ht.1]⟩

lemma abs_frac_sub {a} (ha : Pos a) (n) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |frac a n s - frac a n t| = |s - t| / (den a n s * den a n t) := by
  have h1 := den_pos ha n hs
  have h2 := den_pos ha n ht
  have key : frac a n s - frac a n t = (-1) ^ n * (s - t) / (den a n s * den a n t) := by
    rw [← det_pq a n]
    have e1 : frac a n s = ((pp a n : ℝ) * s + pp a (n + 1)) / den a n s := rfl
    have e2 : frac a n t = ((pp a n : ℝ) * t + pp a (n + 1)) / den a n t := rfl
    rw [e1, e2, div_sub_div _ _ h1.ne' h2.ne']
    unfold den
    ring
  rw [key, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (mul_pos h1 h2)]

/-- The `n`-th convergent `[0; a 0, …, a (n-1)]`. -/
noncomputable def conv (a : ℕ → ℕ) (n : ℕ) : ℝ := frac a n 0

@[simp] lemma conv_zero (a) : conv a 0 = 0 := by simp [conv]

lemma abs_conv_sub_conv {a} (ha : Pos a) (n m) :
    |conv a (n + m) - conv a n| ≤ 1 / (qq a (n + 1) : ℝ) ^ 2 := by
  have h := frac_add ha n m (t := 0) le_rfl
  have ht : frac (shift n a) m 0 ∈ Set.Icc (0 : ℝ) 1 := frac_mem (ha.shift n) m (by simp)
  unfold conv
  rw [h.1, abs_frac_sub ha n ht.1 le_rfl, sub_zero, abs_of_nonneg ht.1]
  have hq : (0 : ℝ) < qq a (n + 1) := by exact_mod_cast qq_pos ha n
  rw [sq]
  exact div_le_div₀ zero_le_one ht.2 (mul_pos hq hq)
    (mul_le_mul (qq_le_den ht.1) (qq_le_den le_rfl) hq.le (le_trans hq.le (qq_le_den ht.1)))

/-- The infinite continued fraction `[0; a 0, a 1, …]`. -/
noncomputable def val (a : ℕ → ℕ) : ℝ := limUnder atTop (conv a)

lemma tendsto_conv {a} (ha : Pos a) : Tendsto (conv a) atTop (𝓝 (val a)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨k + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_conv_sub_conv ha (k + 1) m) (lt_of_le_of_lt ?_ hk)
  have h1 : ((k : ℝ) + 1) ≤ qq a (k + 1 + 1) := by exact_mod_cast le_qq ha (k + 1)
  have h0 : (0 : ℝ) ≤ k := by positivity
  apply one_div_le_one_div_of_le (by linarith)
  nlinarith

lemma val_mem_Icc {a} (ha : Pos a) : val a ∈ Set.Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (tendsto_conv ha)
    (Eventually.of_forall fun n => frac_mem ha n (by simp))

lemma val_eq_frac {a} (ha : Pos a) (n) : val a = frac a n (val (shift n a)) := by
  have hv := val_mem_Icc (ha.shift n)
  have h1 : Tendsto (fun m => conv a (n + m)) atTop (𝓝 (val a)) := by
    simp_rw [Nat.add_comm n]
    exact (tendsto_conv ha).comp (tendsto_add_atTop_nat n)
  have hc : ContinuousAt (frac a n) (val (shift n a)) := by
    unfold frac
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (den_pos ha n hv.1).ne'
  have h2 : Tendsto (fun m => conv a (n + m)) atTop (𝓝 (frac a n (val (shift n a)))) := by
    refine (hc.tendsto.comp (tendsto_conv (ha.shift n))).congr fun m => ?_
    exact ((frac_add ha n m (t := 0) le_rfl).1).symm
  exact tendsto_nhds_unique h1 h2

lemma val_eq_one_div {a} (ha : Pos a) : val a = 1 / (a 0 + val (shift 1 a)) := by
  rw [val_eq_frac ha 1, frac_one]

lemma val_pos {a} (ha : Pos a) : 0 < val a := by
  rw [val_eq_one_div ha]
  have h1 : (1 : ℝ) ≤ a 0 := by exact_mod_cast ha 0
  have := (val_mem_Icc (ha.shift 1)).1
  exact one_div_pos.mpr (by linarith)

lemma val_lt_one {a} (ha : Pos a) : val a < 1 := by
  rw [val_eq_one_div ha]
  have h1 : (1 : ℝ) ≤ a 0 := by exact_mod_cast ha 0
  have := val_pos (ha.shift 1)
  rw [div_lt_one (by linarith)]
  linarith

/-- Both entries of `q x - p` along consecutive convergents are at most `1 / q_n`. -/
lemma abs_qq_mul_val {a} (ha : Pos a) (n) :
    |(qq a n : ℝ) * val a - pp a n| ≤ 1 / qq a (n + 1) ∧
      |(qq a (n + 1) : ℝ) * val a - pp a (n + 1)| ≤ 1 / qq a (n + 1) ∧
      (qq a (n + 1) : ℝ) * val a - pp a (n + 1) ≠ 0 := by
  have ht0 := val_pos (ha.shift n)
  have ht1 := val_lt_one (ha.shift n)
  set t := val (shift n a) with ht
  have hD := den_pos ha n ht0.le
  have hq : (0 : ℝ) < qq a (n + 1) := by exact_mod_cast qq_pos ha n
  have hx : val a * den a n t = (pp a n : ℝ) * t + pp a (n + 1) := by
    rw [val_eq_frac ha n, ← ht]
    exact div_mul_cancel₀ _ hD.ne'
  have hdet := det_pq a n
  have e1 : (qq a n : ℝ) * val a - pp a n = (-(-1) ^ n) / den a n t := by
    rw [eq_div_iff hD.ne', ← hdet]
    unfold den at hx ⊢
    linear_combination (qq a n : ℝ) * hx
  have e2 : (qq a (n + 1) : ℝ) * val a - pp a (n + 1) = (-1) ^ n * t / den a n t := by
    rw [eq_div_iff hD.ne', ← hdet]
    unfold den at hx ⊢
    linear_combination (qq a (n + 1) : ℝ) * hx
  have hle : 1 / den a n t ≤ 1 / qq a (n + 1) :=
    one_div_le_one_div_of_le hq (qq_le_den ht0.le)
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, abs_div, abs_neg, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hD]
    exact hle
  · rw [e2, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hD,
      abs_of_pos ht0]
    exact le_trans (by gcongr) hle
  · rw [e2]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ht0.ne') hD.ne'

lemma val_injective {a b} (ha : Pos a) (hb : Pos b) (h : val a = val b) : a = b := by
  have head : ∀ a b : ℕ → ℕ, Pos a → Pos b → val a = val b →
      a 0 = b 0 ∧ val (shift 1 a) = val (shift 1 b) := by
    intro a b ha hb h
    rw [val_eq_one_div ha, val_eq_one_div hb, one_div, one_div, inv_inj] at h
    have a0 := val_pos (ha.shift 1)
    have a1 := val_lt_one (ha.shift 1)
    have b0 := val_pos (hb.shift 1)
    have b1 := val_lt_one (hb.shift 1)
    have h1 : (a 0 : ℝ) < b 0 + 1 := by linarith
    have h2 : (b 0 : ℝ) < a 0 + 1 := by linarith
    have h3 : a 0 < b 0 + 1 := by exact_mod_cast h1
    have h4 : b 0 < a 0 + 1 := by exact_mod_cast h2
    have h5 : a 0 = b 0 := by omega
    exact ⟨h5, by rw [h5] at h; linarith⟩
  have key : ∀ n, val (shift n a) = val (shift n b) ∧ a n = b n := by
    intro n
    have hv : ∀ n, val (shift n a) = val (shift n b) := by
      intro n
      induction n with
      | zero =>
        have z : ∀ c : ℕ → ℕ, shift 0 c = c := fun c => by funext i; simp [shift]
        rwa [z, z]
      | succ n ih =>
        have := (head _ _ (ha.shift n) (hb.shift n) ih).2
        have s : ∀ (c : ℕ → ℕ), shift 1 (shift n c) = shift (n + 1) c := fun c => by
          funext i; simp [shift, Nat.add_assoc]
        rwa [s, s] at this
    exact ⟨hv n, by simpa [shift] using (head _ _ (ha.shift n) (hb.shift n) (hv n)).1⟩
  exact funext fun n => (key n).2

/-- The set `F_N` of continued fractions `[0; d₁, d₂, …]` with `1 ≤ dᵢ ≤ N`. -/
def digitSet (N : ℕ) : Set ℝ :=
  {x | ∃ a : ℕ → ℕ, (∀ i, 1 ≤ a i ∧ a i ≤ N) ∧ Tendsto (conv a) atTop (𝓝 x)}

/-- The badly approximable reals. -/
def badlyApproximable : Set ℝ :=
  {x | ∃ ε : ℝ, 0 < ε ∧ ∀ (p : ℤ) (q : ℕ), 0 < q → ε ≤ (q : ℝ) ^ 2 * |x - p / q|}

end SimmonsWeissHausdorff
