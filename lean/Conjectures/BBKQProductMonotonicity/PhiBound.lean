import Conjectures.BBKQProductMonotonicity.SineProduct

/-!
# Lemma 8.1: the sum of the absolute values of the residues

`lemma_8_1` bounds `Φ / c` for `a ≥ 13` and `b ≥ a`, and `phi_le` proves `Φ ≤ 0.39 c` for `a ≥ 16`
and `b ≥ a`. For `16 ≤ a ≤ 24` the latter is a rational computation with the bounds `lamQ d`.
-/

namespace BBKQProductMonotonicity

open Finset Real
open BbkNonnegativeNumerators

/-! ### The multiples of `d` among the denominator exponents -/

/-- The number of multiples of `d` among `3, 5, …, 2a+1`, for odd `d ≥ 3`. -/
def multCount (a d : ℕ) : ℕ := (2 * a + 1 + d) / (2 * d)

theorem filter_eq_image {a d : ℕ} (hd : Odd d) (h3 : 3 ≤ d) :
    (Icc 1 a).filter (fun j => d ∣ 2 * j + 1) =
      (range (multCount a d)).image fun i => (2 * i + 1) * (d / 2) + i := by
  obtain ⟨h, rfl⟩ := hd
  have hh : (2 * h + 1) / 2 = h := by omega
  have key : ∀ i, 2 * ((2 * i + 1) * h + i) + 1 = (2 * i + 1) * (2 * h + 1) := fun i => by ring
  have hlt : ∀ i, i < multCount a (2 * h + 1) ↔ (2 * i + 1) * (2 * h + 1) ≤ 2 * a + 1 := by
    intro i
    rw [multCount, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega)]
    have : (i + 1) * (2 * (2 * h + 1)) = (2 * i + 1) * (2 * h + 1) + (2 * h + 1) := by ring
    omega
  ext j
  rw [mem_filter, mem_Icc, mem_image, hh]
  constructor
  · rintro ⟨⟨h1, h2⟩, k, hk⟩
    have hko : Odd k := by
      have : Odd (2 * j + 1) := ⟨j, rfl⟩
      rw [hk] at this
      exact (Nat.odd_mul.1 this).2
    obtain ⟨i, rfl⟩ := hko
    refine ⟨i, ?_, ?_⟩
    · rw [mem_range, hlt, mul_comm]
      omega
    · have := key i
      rw [mul_comm (2 * h + 1)] at hk
      omega
  · rintro ⟨i, hi, rfl⟩
    rw [mem_range, hlt] at hi
    have h1 := key i
    have h2 : 1 * h ≤ (2 * i + 1) * h := Nat.mul_le_mul_right _ (by omega)
    exact ⟨⟨by omega, by omega⟩, by rw [h1]; exact dvd_mul_left _ _⟩

theorem multIndex_injective {h : ℕ} : Function.Injective fun i => (2 * i + 1) * h + i := by
  intro i j hij
  simp only at hij
  have : (2 * h + 1) * i = (2 * h + 1) * j := by linarith
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

theorem countX_eq {a d : ℕ} (hd : Odd d) (h3 : 3 ≤ d) : countX a d = multCount a d := by
  rw [countX, filter_eq_image hd h3, card_image_of_injective _ multIndex_injective, card_range]

theorem multX_eq {a d : ℕ} (hd : Odd d) (h3 : 3 ≤ d) :
    multX a d = ∏ i ∈ range (multCount a d), ((2 * i + 1) * d) := by
  rw [multX, filter_eq_image hd h3, prod_image multIndex_injective.injOn]
  refine prod_congr rfl fun i _ => ?_
  obtain ⟨h, rfl⟩ := hd
  rw [show (2 * h + 1) / 2 = h by omega]
  ring

theorem multCount_pos {a d : ℕ} (hd : 0 < d) (hda : d ≤ 2 * a + 1) : 0 < multCount a d :=
  Nat.div_pos (by omega) (by omega)

/-! ### The bound for one order -/

/-- The bound for the first factor times `d`. -/
noncomputable def firstBound (a d : ℕ) : ℝ := if d ≤ a then lam d ^ 4 else 2 * lam d ^ 3

theorem Phi_le {a b0 b d : ℕ} (ha : 1 ≤ a) (hab : b0 ≤ b) (hd : d ∈ Delta a) :
    Phi a b d ≤ cQ a b * (firstBound a d * (2 * b0 + 2 * a) ^ (multCount a d - 1) /
      (cQ a b0 * ∏ i ∈ range (multCount a d), ((2 * i + 1) * d : ℕ))) := by
  obtain ⟨hodd, h3, hda⟩ := mem_Delta.1 hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hlam := lam_pos d
  have hF : 0 ≤ firstBound a d := by rw [firstBound]; split_ifs <;> positivity
  have h1 : ∀ ζ ∈ primitiveRoots d ℂ, ‖residue a b ζ‖ ≤ cQ a b * (firstBound a d / d *
      (2 * b0 + 2 * a) ^ (countX a d - 1) / (cQ a b0 * multX a d)) := by
    intro ζ hζ
    have hp := isPrimitiveRoot_of_mem_primitiveRoots hζ
    refine norm_residue_le hab hp hF ?_ (by omega)
    rw [firstBound]
    split_ifs with h
    · rw [← lamRoot_eq_lam hodd hp]
      exact first_factor hp hodd ha b
    · rw [← lamRoot_eq_lam hodd hp]
      exact first_factor' hp hodd ha (by omega) hda b
  rw [Phi]
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [Complex.card_primitiveRoots, nsmul_eq_mul, countX_eq hodd h3, multX_eq hodd h3]
  have hc : (0 : ℝ) < cQ a b := by exact_mod_cast cQ_pos a b
  have hc0 : (0 : ℝ) < cQ a b0 := by exact_mod_cast cQ_pos a b0
  have hX : (0 : ℝ) < (∏ i ∈ range (multCount a d), ((2 * i + 1) * d) : ℕ) := by
    exact_mod_cast prod_pos fun i _ => Nat.mul_pos (by omega) (by omega)
  have hphi : (d.totient : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  calc _ ≤ (d : ℝ) * (cQ a b * (firstBound a d / d * (2 * b0 + 2 * a) ^ (multCount a d - 1) /
        (cQ a b0 * (∏ i ∈ range (multCount a d), ((2 * i + 1) * d) : ℕ)))) :=
        mul_le_mul_of_nonneg_right hphi (by positivity)
    _ = _ := by field_simp

/-! ### The rational computations -/

/-- A rational upper bound for `Φ / c` for all `b ≥ b0`. -/
def phiQ (a b0 : ℕ) : ℚ :=
  (∑ j ∈ Icc 1 a, (if 2 * j + 1 ≤ a then lamQ (2 * j + 1) ^ 4 else 2 * lamQ (2 * j + 1) ^ 3) *
    (2 * b0 + 2 * a) ^ (multCount a (2 * j + 1) - 1) /
      (∏ i ∈ range (multCount a (2 * j + 1)), ((2 * i + 1) * (2 * j + 1) : ℕ) : ℕ)) / cQ a b0

theorem PhiSum_le_phiQ {a b0 b : ℕ} (ha : 1 ≤ a) (hab : b0 ≤ b) :
    PhiSum a b ≤ cQ a b * phiQ a b0 := by
  have hc : (0 : ℝ) < cQ a b := by exact_mod_cast cQ_pos a b
  have hc0 : (0 : ℝ) < cQ a b0 := by exact_mod_cast cQ_pos a b0
  rw [PhiSum]
  refine (sum_le_sum fun d hd => Phi_le ha hab hd).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  rw [phiQ, Delta, sum_image double_injective.injOn]
  push_cast
  rw [sum_div]
  refine sum_le_sum fun j _ => ?_
  rw [mul_comm (cQ a b0 : ℝ), ← div_div]
  refine div_le_div_of_nonneg_right ?_ hc0.le
  refine div_le_div_of_nonneg_right ?_ (prod_nonneg fun i _ => by positivity)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h1 := lam_le_lamQ (d := 2 * j + 1) ⟨j, rfl⟩
  have h2 := (lam_pos (2 * j + 1)).le
  rw [firstBound]
  split_ifs
  · push_cast
    exact pow_le_pow_left₀ h2 h1 4
  · push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 h1 3) two_pos.le

theorem phiQ_check : ∀ a ∈ Icc 16 24, phiQ a a ≤ 39 / 100 := by decide +kernel

/-! ### Lemma 8.1 -/

theorem cQ_diag_succ {a : ℕ} (ha : 1 ≤ a) :
    cQ (a + 1) (a + 1) * (2 * a + 3) ^ 2 = cQ a a * ((4 * a + 1) * (4 * a + 3)) := by
  have hD : ∏ j ∈ Icc 1 (a + 1), (2 * j + 1) = (∏ j ∈ Icc 1 a, (2 * j + 1)) * (2 * a + 3) := by
    rw [← insert_Icc_right_eq_Icc_add_one (by omega), prod_insert (by simp), mul_comm]
    ring
  have hN : (∏ j ∈ Ico 1 (a + 1), (2 * (a + 1) + 1 + 2 * j)) * (2 * a + 3) =
      (∏ j ∈ Ico 1 a, (2 * a + 1 + 2 * j)) * ((4 * a + 1) * (4 * a + 3)) := by
    have h1 : ∏ j ∈ Ico 1 (a + 1), (2 * (a + 1) + 1 + 2 * j) =
        ∏ j ∈ Ico 2 (a + 2), (2 * a + 1 + 2 * j) := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, show a + (1 + 1) = a + 1 + 1 by ring, ← prod_Ico_add']
      exact prod_congr rfl fun j _ => by ring
    have h2 : ∏ j ∈ Ico 1 (a + 2), (2 * a + 1 + 2 * j) =
        (2 * a + 3) * ∏ j ∈ Ico 2 (a + 2), (2 * a + 1 + 2 * j) := by
      rw [prod_eq_prod_Ico_succ_bot (by omega)]
    rw [h1, mul_comm, ← h2, prod_Ico_succ_top (by omega), prod_Ico_succ_top ha]
    ring
  have hD0 : ((∏ j ∈ Icc 1 a, (2 * j + 1) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (prod_pos fun j _ => by omega : 0 < ∏ j ∈ Icc 1 a, (2 * j + 1)).ne'
  have hN' := congrArg (Nat.cast : ℕ → ℚ) hN
  have hD' := congrArg (Nat.cast : ℕ → ℚ) hD
  rw [cQ, cQ, hD']
  rw [Nat.cast_mul, Nat.cast_mul] at hN'
  have h3 : ((2 * a + 3 : ℕ) : ℚ) = 2 * a + 3 := by push_cast; ring
  have h4 : (((4 * a + 1) * (4 * a + 3) : ℕ) : ℚ) = (4 * a + 1) * (4 * a + 3) := by push_cast; ring
  rw [h3, h4] at hN'
  rw [Nat.cast_mul, h3]
  have h5 : (2 * a + 3 : ℚ) ≠ 0 := by positivity
  field_simp
  linear_combination hN'

theorem cQ_diag_sq {a : ℕ} (ha : 13 ≤ a) :
    0.49 * (1 + 0.13 / a) * 16 ^ a ≤ (cQ a a * (2 * a + 1) ^ 2) ^ 2 := by
  induction a, ha using Nat.le_induction with
  | base => decide +kernel
  | succ a ha ih =>
    have ha' : (13 : ℚ) ≤ a := by exact_mod_cast ha
    have h1 := cQ_diag_succ (show 1 ≤ a by omega)
    have h2 : (cQ (a + 1) (a + 1) * (2 * (a + 1 : ℕ) + 1) ^ 2) ^ 2 * (2 * a + 1) ^ 4 =
        (cQ a a * (2 * a + 1) ^ 2) ^ 2 * ((4 * a + 1) * (4 * a + 3)) ^ 2 := by
      push_cast
      rw [show (2 * ((a : ℚ) + 1) + 1) = 2 * a + 3 by ring, h1]
      ring
    have h3 : (0 : ℚ) < (2 * a + 1) ^ 4 := by positivity
    refine le_of_mul_le_mul_right ?_ h3
    rw [h2]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
    rw [pow_succ]
    have h4 : (1 + 0.13 / ((a + 1 : ℕ) : ℚ)) * (16 * (2 * a + 1) ^ 4) ≤
        (1 + 0.13 / a) * ((4 * a + 1) * (4 * a + 3)) ^ 2 := by
      push_cast
      rw [one_add_div (by positivity), one_add_div (by positivity), div_mul_eq_mul_div,
        div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      obtain ⟨t, hat⟩ : ∃ t : ℚ, (a : ℚ) = 13 + t := ⟨a - 13, by ring⟩
      rw [hat] at ha' ⊢
      have ht : 0 ≤ t := by linarith
      rw [← sub_nonneg]
      ring_nf
      positivity
    nlinarith [show (0 : ℚ) < 16 ^ a by positivity]

theorem cQ_diag_ge {a : ℕ} (ha : 13 ≤ a) : (0.7 * 4 ^ a / (2 * a + 1) ^ 2 : ℝ) ≤ cQ a a := by
  have h1 := cQ_diag_sq ha
  have hc := cQ_pos a a
  have h2 : (0.7 * 4 ^ a : ℚ) ≤ cQ a a * (2 * a + 1) ^ 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    refine le_trans ?_ h1
    have h3 : (4 ^ a : ℚ) ^ 2 = 16 ^ a := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [mul_pow, h3]
    have h4 : (0 : ℚ) < 16 ^ a := by positivity
    have h5 : (0 : ℚ) ≤ 0.13 / a := by positivity
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  have h3 := (Rat.cast_le (K := ℝ)).2 h2
  push_cast at h3
  norm_num at h3 ⊢
  linarith

theorem factorial_le_prod (n : ℕ) : 2 ^ n * n.factorial ≤ ∏ i ∈ range (n + 1), (2 * i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, Nat.factorial_succ, pow_succ]
    calc 2 ^ n * 2 * ((n + 1) * n.factorial) = 2 ^ n * n.factorial * (2 * (n + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul ih (by omega)

theorem small_order_bound {a d : ℕ} (hodd : Odd d) (h3 : 3 ≤ d) (hda : d ≤ a) :
    firstBound a d * (4 * a) ^ (multCount a d - 1) /
      (∏ i ∈ range (multCount a d), ((2 * i + 1) * d) : ℕ) ≤ 4 / 3 * exp (2 * a / 3 + 2) := by
  have h3' : (3 : ℝ) ≤ d := by exact_mod_cast h3
  have hda' : (d : ℝ) ≤ a := by exact_mod_cast hda
  have hd0 : (0 : ℝ) < d := by linarith
  have ha0 : (0 : ℝ) < a := by linarith
  obtain ⟨n, hn⟩ : ∃ n, multCount a d = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (multCount_pos (a := a) (by omega) (by omega))).symm⟩
  rw [hn, Nat.add_sub_cancel, firstBound, ite_eq_left hda]
  have h1 : lam d ^ 4 ≤ 4 * exp (0.64624 * d) := by
    refine (pow_le_pow_left₀ (lam_pos d).le (lam_le hodd h3) 4).trans (le_of_eq ?_)
    rw [mul_pow, ← exp_nat_mul, show √2 ^ 4 = (√2 ^ 2) ^ 2 by ring, sq_sqrt two_pos.le]
    norm_num
    ring_nf
  have h2 : (2 ^ n * n.factorial * d ^ (n + 1) : ℝ) ≤
      (∏ i ∈ range (n + 1), ((2 * i + 1) * d) : ℕ) := by
    rw [prod_mul_distrib, prod_const, card_range]
    exact_mod_cast Nat.mul_le_mul_right _ (factorial_le_prod n)
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h4 : (2 * a / d : ℝ) ^ n / n.factorial ≤ exp (2 * a / d) :=
    pow_div_factorial_le_exp _ (by positivity) n
  have h5 : 0.64624 * (d : ℝ) + 2 * a / d ≤ 2 * a / 3 + 2 := by
    rw [← sub_nonneg]
    have : 2 * (a : ℝ) / 3 + 2 - (0.64624 * d + 2 * a / d) =
        ((2 * a / 3 + 2) * d - 0.64624 * d ^ 2 - 2 * a) / (d : ℝ) := by
      field_simp
      ring
    rw [this]
    refine div_nonneg ?_ hd0.le
    nlinarith [mul_nonneg (sub_nonneg.2 h3') (sub_nonneg.2 hda'),
      mul_nonneg (sub_nonneg.2 h3') ha0.le]
  calc _ ≤ 4 * exp (0.64624 * d) * (4 * a) ^ n / (2 ^ n * n.factorial * d ^ (n + 1)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1 (by positivity))
          (by positivity) h2
    _ = 4 / d * (exp (0.64624 * d) * ((2 * a / d) ^ n / n.factorial)) := by
        rw [show (4 * a : ℝ) = 2 * (2 * a) by ring, mul_pow, div_pow, pow_succ]
        field_simp
    _ ≤ 4 / 3 * (exp (0.64624 * d) * exp (2 * a / d)) := by gcongr
    _ ≤ _ := by
        rw [← exp_add]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.2 h5) (by norm_num)

theorem large_order_bound {a d : ℕ} (hodd : Odd d) (h3 : 3 ≤ d) (ha : 1 ≤ a) (had : a < d)
    (hda : d ≤ 2 * a + 1) : firstBound a d * (4 * a) ^ (multCount a d - 1) /
      (∏ i ∈ range (multCount a d), ((2 * i + 1) * d) : ℕ) ≤ 5.6569 / a * exp (0.4847 * d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hn : multCount a d = 1 := by
    rw [multCount]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hn, firstBound, ite_eq_right (by omega)]
  have h1 : lam d ^ 3 ≤ 2.82845 * exp (0.4847 * d) := by
    refine (pow_le_pow_left₀ (lam_pos d).le (lam_le hodd h3) 3).trans ?_
    rw [mul_pow, ← exp_nat_mul, show √2 ^ 3 = √2 ^ 2 * √2 by ring, sq_sqrt two_pos.le]
    have h2 : √2 ≤ 1.414225 := by
      rw [sqrt_le_left (by norm_num)]
      norm_num
    refine mul_le_mul (by linarith) (exp_le_exp.2 ?_) (exp_pos _).le (by norm_num)
    push_cast
    nlinarith
  have had' : (a : ℝ) ≤ d := by exact_mod_cast had.le
  simp only [Nat.sub_self, pow_zero, mul_one, prod_range_one, mul_zero, zero_add, one_mul]
  calc 2 * lam d ^ 3 / d ≤ 5.6569 * exp (0.4847 * d) / a := by
        refine div_le_div₀ (by positivity) ?_ ha0 had'
        linarith [exp_pos (0.4847 * d)]
    _ = _ := by ring

theorem sum_exp_le (a : ℕ) :
    ∑ j ∈ Icc 1 a, exp (0.4847 * (2 * j + 1 : ℕ)) ≤ 2.6339 * exp (0.9694 * a) := by
  have h1 : (1.62 : ℝ) ≤ exp 0.4847 := by
    have := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.4847 by norm_num) 4
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at this
    norm_num at this ⊢
    linarith
  have h2 : exp 0.4847 ≤ 1.624 := by
    have h3 := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.5153 by norm_num) 6
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h3
    norm_num at h3
    have h4 : exp 0.4847 * exp 0.5153 = exp 1 := by rw [← exp_add]; norm_num
    have h5 := exp_one_lt_d9
    norm_num at h4 h5 ⊢
    nlinarith [exp_pos (4847 / 10000 : ℝ)]
  have h3 : exp 0.4847 ^ 3 ≤ 2.6339 * (exp 0.4847 ^ 2 - 1) := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  induction a with
  | zero => simp; norm_num
  | succ a ih =>
    rw [← insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp)]
    have e1 : exp (0.4847 * (2 * (a + 1) + 1 : ℕ)) = exp 0.4847 ^ 3 * exp (0.9694 * a) := by
      rw [← exp_nat_mul, ← exp_add]
      congr 1
      push_cast
      ring
    have e2 : exp (0.9694 * (a + 1 : ℕ)) = exp 0.4847 ^ 2 * exp (0.9694 * a) := by
      rw [← exp_nat_mul, ← exp_add]
      congr 1
      push_cast
      ring
    rw [e1, e2]
    nlinarith [exp_pos (0.9694 * a)]

/-- The right side of Lemma 8.1. -/
noncomputable def lemmaBound (a : ℕ) : ℝ := (2 * a + 1) ^ 2 / (0.7 * 4 ^ a) *
  (2 * a / 3 * exp (2 * a / 3 + 2) + 14.9 / a * exp (0.9694 * a))

/-- **Lemma 8.1**: for `a ≥ 13` and `b ≥ a`,
`Φ / c ≤ (2a+1)² / (0.7 · 4^a) · (2a/3 · e^(2a/3+2) + 14.9/a · e^(0.9694 a))`. -/
theorem lemma_8_1 {a b : ℕ} (ha : 13 ≤ a) (hab : a ≤ b) :
    PhiSum a b / cQ a b ≤ (2 * a + 1) ^ 2 / (0.7 * 4 ^ a) *
      (2 * a / 3 * exp (2 * a / 3 + 2) + 14.9 / a * exp (0.9694 * a)) := by
  have hc : (0 : ℝ) < cQ a b := by exact_mod_cast cQ_pos a b
  have hc0 : (0 : ℝ) < cQ a a := by exact_mod_cast cQ_pos a a
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  rw [div_le_iff₀' hc, PhiSum]
  refine (sum_le_sum fun d hd => Phi_le (by omega) hab hd).trans ?_
  rw [← mul_sum, show (2 * a + 2 * a : ℝ) = 4 * a by ring]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  set T : ℕ → ℝ := fun d => firstBound a d * (4 * a) ^ (multCount a d - 1) /
    (∏ i ∈ range (multCount a d), ((2 * i + 1) * d) : ℕ) with hT
  have h1 : ∑ d ∈ Delta a, firstBound a d * (4 * a) ^ (multCount a d - 1) /
      (cQ a a * ∏ i ∈ range (multCount a d), ((2 * i + 1) * d : ℕ)) =
        (∑ d ∈ Delta a, T d) / cQ a a := by
    rw [sum_div]
    refine sum_congr rfl fun d _ => ?_
    rw [hT, div_div, mul_comm (cQ a a : ℝ)]
  rw [h1]
  have h2 : ∑ d ∈ Delta a, T d ≤
      2 * a / 3 * exp (2 * a / 3 + 2) + 14.9 / a * exp (0.9694 * a) := by
    rw [← sum_filter_add_sum_filter_not (Delta a) (fun d => d ≤ a)]
    refine add_le_add ?_ ?_
    · have hcard : #((Delta a).filter fun d => d ≤ a) * 2 ≤ a := by
        have : (Delta a).filter (fun d => d ≤ a) ⊆ (Icc 1 (a / 2)).image fun j => 2 * j + 1 := by
          intro d hd
          obtain ⟨hd, h⟩ := mem_filter.1 hd
          obtain ⟨⟨j, rfl⟩, h3, _⟩ := mem_Delta.1 hd
          exact mem_image.2 ⟨j, mem_Icc.2 ⟨by omega, by omega⟩, rfl⟩
        have := (card_le_card this).trans card_image_le
        rw [Nat.card_Icc] at this
        omega
      have hcard' : (#((Delta a).filter fun d => d ≤ a) : ℝ) * 2 ≤ a := by exact_mod_cast hcard
      refine (sum_le_card_nsmul _ _ (4 / 3 * exp (2 * a / 3 + 2)) fun d hd => ?_).trans ?_
      · obtain ⟨hd, h⟩ := mem_filter.1 hd
        obtain ⟨h1, h3, _⟩ := mem_Delta.1 hd
        exact small_order_bound h1 h3 h
      · rw [nsmul_eq_mul]
        nlinarith [exp_pos (2 * (a : ℝ) / 3 + 2)]
    · have h3 : ∀ d ∈ (Delta a).filter (fun d => ¬ d ≤ a), T d ≤ 5.6569 / a * exp (0.4847 * d) := by
        intro d hd
        obtain ⟨hd, h⟩ := mem_filter.1 hd
        obtain ⟨h1, h3, h4⟩ := mem_Delta.1 hd
        exact large_order_bound h1 h3 (by omega) (by omega) h4
      refine (sum_le_sum h3).trans ?_
      rw [← mul_sum]
      have h4 : ∑ d ∈ (Delta a).filter (fun d => ¬ d ≤ a), exp (0.4847 * d) ≤
          2.6339 * exp (0.9694 * a) := by
        refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ => (exp_pos _).le).trans ?_
        rw [Delta, sum_image double_injective.injOn]
        exact sum_exp_le a
      calc _ ≤ 5.6569 / a * (2.6339 * exp (0.9694 * a)) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ ≤ _ := by
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
            refine div_le_div_of_nonneg_right ?_ ha0.le
            linarith [exp_pos (0.9694 * a)]
  have h3 := cQ_diag_ge ha
  have hB : 0 ≤ 2 * a / 3 * exp (2 * a / 3 + 2) + 14.9 / a * exp (0.9694 * a) := by positivity
  refine (div_le_div₀ hB h2 (by positivity) h3).trans (le_of_eq ?_)
  field_simp

theorem lemmaBound_step {a : ℕ} (ha : 13 ≤ a) :
    lemmaBound (a + 1) * (4 * (2 * a + 1) ^ 2) ≤ 2.72 * (2 * a + 3) ^ 2 * lemmaBound a := by
  have ha' : (13 : ℝ) ≤ a := by exact_mod_cast ha
  have e1 : exp (2 / 3) ≤ 2 := by
    have h1 := exp_one_lt_d9
    have h2 : exp (2 / 3) ^ 3 = exp 1 ^ 2 := by rw [← exp_nat_mul, ← exp_nat_mul]; norm_num
    refine le_of_pow_le_pow_left₀ three_ne_zero two_pos.le ?_
    rw [h2]
    nlinarith [exp_pos 1]
  have e2 : exp 0.9694 ≤ 2.72 := by
    have h1 := exp_one_lt_d9
    have h2 : exp 0.9694 ≤ exp 1 := exp_le_exp.2 (by norm_num)
    linarith
  have f1 : exp (2 * (a + 1 : ℕ) / 3 + 2) ≤ 2 * exp (2 * a / 3 + 2) := by
    rw [show 2 * ((a + 1 : ℕ) : ℝ) / 3 + 2 = 2 / 3 + (2 * a / 3 + 2) by push_cast; ring, exp_add]
    exact mul_le_mul_of_nonneg_right e1 (exp_pos _).le
  have f2 : exp (0.9694 * (a + 1 : ℕ)) ≤ 2.72 * exp (0.9694 * a) := by
    rw [show 0.9694 * ((a + 1 : ℕ) : ℝ) = 0.9694 + 0.9694 * a by push_cast; ring, exp_add]
    exact mul_le_mul_of_nonneg_right e2 (exp_pos _).le
  rw [lemmaBound, lemmaBound]
  set E1 := exp (2 * (a : ℝ) / 3 + 2)
  set E2 := exp (0.9694 * (a : ℝ))
  have hE1 : 0 < E1 := exp_pos _
  have hE2 : 0 < E2 := exp_pos _
  have g1 : 2 * ((a + 1 : ℕ) : ℝ) / 3 * exp (2 * (a + 1 : ℕ) / 3 + 2) +
      14.9 / ((a + 1 : ℕ) : ℝ) * exp (0.9694 * (a + 1 : ℕ)) ≤
      2.72 * (2 * a / 3 * E1 + 14.9 / a * E2) := by
    have h1 : 2 * ((a + 1 : ℕ) : ℝ) / 3 * exp (2 * (a + 1 : ℕ) / 3 + 2) ≤
        2.72 * (2 * a / 3 * E1) := by
      refine (mul_le_mul_of_nonneg_left f1 (by positivity)).trans ?_
      push_cast
      nlinarith
    have h2 : 14.9 / ((a + 1 : ℕ) : ℝ) * exp (0.9694 * (a + 1 : ℕ)) ≤
        14.9 / a * (2.72 * E2) := by
      refine mul_le_mul ?_ f2 (exp_pos _).le (by positivity)
      push_cast
      gcongr
      linarith
    linarith
  have hB : 0 ≤ 2 * a / 3 * E1 + 14.9 / a * E2 := by positivity
  have g2 : (2 * ((a + 1 : ℕ) : ℝ) + 1) ^ 2 / (0.7 * 4 ^ (a + 1)) * (4 * (2 * a + 1) ^ 2) =
      (2 * a + 3) ^ 2 * ((2 * a + 1) ^ 2 / (0.7 * 4 ^ a)) := by
    push_cast
    field_simp
    ring
  have hC : 0 ≤ (2 * a + 3) ^ 2 * ((2 * (a : ℝ) + 1) ^ 2 / (0.7 * 4 ^ a)) := by positivity
  rw [mul_right_comm, g2]
  refine (mul_le_mul_of_nonneg_left g1 hC).trans (le_of_eq (by ring))

theorem lemmaBound_nonneg (a : ℕ) : 0 ≤ lemmaBound a := by
  rw [lemmaBound]
  positivity

theorem lemmaBound_succ {a : ℕ} (ha : 13 ≤ a) : lemmaBound (a + 1) ≤ lemmaBound a := by
  have ha' : (13 : ℝ) ≤ a := by exact_mod_cast ha
  refine le_of_mul_le_mul_right ((lemmaBound_step ha).trans ?_)
    (show (0 : ℝ) < 4 * (2 * a + 1) ^ 2 by positivity)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (lemmaBound_nonneg a)

theorem exp_natCast_lt (n : ℕ) : exp n ≤ 2.7182818286 ^ n := by
  rw [← mul_one (n : ℝ), exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le n

/-- Certificate `Phi` of the written proof: the right side of Lemma 8.1 is less than `0.39` for
`a ≥ 25`. -/
theorem lemmaBound_lt {a : ℕ} (ha : 25 ≤ a) : lemmaBound a < 0.39 := by
  induction a, ha using Nat.le_induction with
  | base =>
    have h1 : exp (2 * (25 : ℕ) / 3 + 2) ≤ 2.7182818286 ^ 19 := by
      refine le_trans (exp_le_exp.2 ?_) (exp_natCast_lt 19)
      norm_num
    have h2 : exp (0.9694 * (25 : ℕ)) ≤ 2.7182818286 ^ 25 := by
      refine le_trans (exp_le_exp.2 ?_) (exp_natCast_lt 25)
      norm_num
    rw [lemmaBound]
    calc _ ≤ (2 * ((25 : ℕ) : ℝ) + 1) ^ 2 / (0.7 * 4 ^ 25) * (2 * (25 : ℕ) / 3 * 2.7182818286 ^ 19 +
          14.9 / (25 : ℕ) * 2.7182818286 ^ 25) := by gcongr
      _ < _ := by norm_num
  | succ a ha ih => exact (lemmaBound_succ (by omega)).trans_lt ih

/-- The right side of Lemma 8.1 times `a ^ 3`, for `a ≥ 51`. -/
theorem lemmaBound_cube {a : ℕ} (ha : 51 ≤ a) :
    lemmaBound a * a ^ 3 ≤ 0.83 * 0.9 ^ (a - 51) := by
  induction a, ha using Nat.le_induction with
  | base =>
    have h1 : exp (2 * (51 : ℕ) / 3 + 2) ≤ 2.7182818286 ^ 36 := by
      refine le_trans (exp_le_exp.2 ?_) (exp_natCast_lt 36)
      norm_num
    have h2 : exp (0.9694 * (51 : ℕ)) ≤ 2.7182818286 ^ 50 := by
      refine le_trans (exp_le_exp.2 ?_) (exp_natCast_lt 50)
      norm_num
    rw [lemmaBound]
    calc _ ≤ (2 * ((51 : ℕ) : ℝ) + 1) ^ 2 / (0.7 * 4 ^ 51) * (2 * (51 : ℕ) / 3 * 2.7182818286 ^ 36 +
          14.9 / (51 : ℕ) * 2.7182818286 ^ 50) * (51 : ℕ) ^ 3 := by gcongr
      _ ≤ _ := by norm_num
  | succ a ha ih =>
    have ha' : (51 : ℝ) ≤ a := by exact_mod_cast ha
    have h1 := lemmaBound_step (a := a) (by omega)
    have h0 := lemmaBound_nonneg a
    have h2 : 2.72 * (2 * (a : ℝ) + 3) ^ 2 ≤ 0.72 * (4 * (2 * a + 1) ^ 2) := by nlinarith
    have h3 : lemmaBound (a + 1) ≤ 0.72 * lemmaBound a := by
      refine le_of_mul_le_mul_right (h1.trans ?_)
        (show (0 : ℝ) < 4 * (2 * a + 1) ^ 2 by positivity)
      linarith [mul_le_mul_of_nonneg_right h2 h0]
    have h4 : ((a + 1 : ℕ) : ℝ) ^ 3 ≤ 1.25 * a ^ 3 := by
      have h5 : ((a + 1 : ℕ) : ℝ) ≤ 1.02 * a := by push_cast; linarith
      refine (pow_le_pow_left₀ (by positivity) h5 3).trans ?_
      rw [mul_pow]
      gcongr
      norm_num
    rw [show a + 1 - 51 = a - 51 + 1 by omega, pow_succ (0.9 : ℝ)]
    have h6 := mul_le_mul h3 h4 (by positivity) (by positivity)
    linarith

/-- **`Φ ≤ 0.39 c`** for `a ≥ 16` and all `b ≥ a`. -/
theorem phi_le {a b : ℕ} (ha : 16 ≤ a) (hab : a ≤ b) : PhiSum a b ≤ 0.39 * cQ a b := by
  have hc : (0 : ℝ) < cQ a b := by exact_mod_cast cQ_pos a b
  rcases Nat.lt_or_ge a 25 with h | h
  · refine (PhiSum_le_phiQ (by omega) hab).trans ?_
    have h1 := phiQ_check a (mem_Icc.2 ⟨ha, by omega⟩)
    have h2 := (Rat.cast_le (K := ℝ)).2 h1
    push_cast at h2
    nlinarith
  · exact (div_le_iff₀ hc).1 ((lemma_8_1 (by omega) hab).trans (lemmaBound_lt h).le)

end BBKQProductMonotonicity
