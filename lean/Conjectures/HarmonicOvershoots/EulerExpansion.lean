import Conjectures.HarmonicOvershoots.EulerFraction

/-!
# The size of the errors of the convergents of `e`
-/

namespace HarmonicOvershoots

lemma ec_eq (n : ℕ) : ec n = 2 * (n + 1) * ea (n + 1) + eb (n + 1) := by
  have := eb_succ n; linarith

lemma eb_lt_ea (n : ℕ) : eb n < ea n := by have := ea_eq n; have := ec_pos n; linarith

lemma ea_lt_two_eb (n : ℕ) : ea n < 2 * eb n := by
  have := ea_eq n; have := ea_succ n; have := ea_pos (n + 1); linarith

lemma ec_le_eb (n : ℕ) : ec n ≤ eb n := by
  have := ea_succ n; have := ea_pos (n + 1); linarith

lemma ec_antitone : Antitone ec := by
  refine antitone_nat_of_succ_le fun n => ?_
  have h1 := ec_eq n
  have h2 := ea_pos (n + 1)
  have h3 := eb_pos (n + 1)
  have h4 := ea_eq (n + 1)
  have h5 : 0 ≤ (n : ℝ) * ea (n + 1) := by positivity
  nlinarith

/-- The forward tail. -/
lemma forward_tail (n : ℕ) : eb n / ea n =
    1 / 2 + 1 / (4 * (2 * ((n : ℝ) + 1) + eb (n + 1) / ea (n + 1)) + 2) := by
  have h1 := ec_eq n
  have h2 := ea_pos (n + 1)
  have h3 := eb_pos (n + 1)
  have h4 := ea_eq n
  have h5 := ea_succ n
  have h6 := ea_pos n
  have hV : ec n = ea (n + 1) * (2 * ((n : ℝ) + 1) + eb (n + 1) / ea (n + 1)) := by
    rw [h1]; field_simp
  have hV0 : 0 < 2 * ((n : ℝ) + 1) + eb (n + 1) / ea (n + 1) := by positivity
  set V := 2 * ((n : ℝ) + 1) + eb (n + 1) / ea (n + 1)
  have hb : eb n = ea (n + 1) * (V + 1) := by linarith
  have ha : ea n = ea (n + 1) * (2 * V + 1) := by linarith
  rw [hb, ha]
  field_simp
  ring

/-- The reversed finite fraction. -/
lemma reverse_tail (n : ℕ) : (QC (n + 1) : ℝ) / QA (n + 1 + 1) =
    1 / 2 + 1 / (4 * (2 * ((n : ℝ) + 1) + QC n / QA (n + 1)) + 2) := by
  have hA : (0 : ℝ) < QA (n + 1) := by exact_mod_cast (Q_nonneg (n + 1)).1
  have hC : (0 : ℝ) < QC n := by exact_mod_cast (Q_nonneg n).2.2
  have h1 : (QB (n + 1) : ℝ) = QA (n + 1) * (2 * ((n : ℝ) + 1) + QC n / QA (n + 1)) := by
    rw [QB_succ]; push_cast; field_simp
  have hV0 : 0 < 2 * ((n : ℝ) + 1) + (QC n : ℝ) / QA (n + 1) := by positivity
  set V := 2 * ((n : ℝ) + 1) + (QC n : ℝ) / QA (n + 1)
  have h2 : (QC (n + 1) : ℝ) = QA (n + 1) * (V + 1) := by
    rw [QC_eq]; push_cast; rw [h1]; ring
  have h3 : (QA (n + 1 + 1) : ℝ) = QA (n + 1) * (2 * V + 1) := by
    rw [QA_succ]; push_cast; rw [h1, h2]; ring
  rw [h2, h3]
  field_simp
  ring

lemma forward_bounds (n : ℕ) : 1 / 2 ≤ eb n / ea n ∧
    eb n / ea n ≤ 1 / 2 + 1 / (8 * ((n : ℝ) + 1)) := by
  have h2 := ea_pos (n + 1)
  have h3 := eb_pos (n + 1)
  rw [forward_tail]
  constructor
  · have : 0 < eb (n + 1) / ea (n + 1) := by positivity
    have : (0 : ℝ) ≤ 1 / (4 * (2 * ((n : ℝ) + 1) + eb (n + 1) / ea (n + 1)) + 2) := by positivity
    linarith
  · have : 0 < eb (n + 1) / ea (n + 1) := by positivity
    gcongr
    linarith

lemma reverse_bounds (n : ℕ) : 1 / 2 ≤ (QC (n + 1) : ℝ) / QA (n + 1 + 1) ∧
    (QC (n + 1) : ℝ) / QA (n + 1 + 1) ≤ 1 / 2 + 1 / (8 * ((n : ℝ) + 1)) := by
  have hA : (0 : ℝ) < QA (n + 1) := by exact_mod_cast (Q_nonneg (n + 1)).1
  have hC : (0 : ℝ) < QC n := by exact_mod_cast (Q_nonneg n).2.2
  have : 0 < (QC n : ℝ) / QA (n + 1) := by positivity
  rw [reverse_tail]
  constructor
  · have : (0 : ℝ) ≤ 1 / (4 * (2 * ((n : ℝ) + 1) + QC n / QA (n + 1)) + 2) := by positivity
    linarith
  · gcongr
    linarith

/-- The classical formula for the reciprocal error of a convergent followed by an even digit. -/
lemma reciprocal_error (n : ℕ) : 1 / ((QA (n + 1) : ℝ) * ea (n + 1)) =
    2 * ((n : ℝ) + 1) + eb (n + 1) / ea (n + 1) + QC n / QA (n + 1) := by
  have hA : (0 : ℝ) < QA (n + 1) := by exact_mod_cast (Q_nonneg (n + 1)).1
  have ha := ea_pos (n + 1)
  have h1 := unimodular (n + 1)
  have h2 : (QB (n + 1) : ℝ) = 2 * ((n : ℝ) + 1) * QA (n + 1) + QC n := by
    exact_mod_cast QB_succ n
  rw [h2] at h1
  field_simp
  linear_combination -h1

lemma QA_mul_ea_le (n : ℕ) : (QA (n + 1) : ℝ) * ea (n + 1) ≤ 1 / (2 * ((n : ℝ) + 1)) := by
  have hA : (0 : ℝ) < QA (n + 1) := by exact_mod_cast (Q_nonneg (n + 1)).1
  have hC : (0 : ℝ) < QC n := by exact_mod_cast (Q_nonneg n).2.2
  have ha := ea_pos (n + 1)
  have hb := eb_pos (n + 1)
  have h1 := reciprocal_error n
  rw [le_one_div (by positivity) (by positivity), h1]
  have : 0 < eb (n + 1) / ea (n + 1) := by positivity
  have : 0 < (QC n : ℝ) / QA (n + 1) := by positivity
  linarith

/-- The convergents of the second kind have scaled error close to at least one half. -/
lemma QB_mul_eb_ge (n : ℕ) : 1 / 2 - 1 / (4 * ((n : ℝ) + 1)) ≤ (QB (n + 1) : ℝ) * eb (n + 1) := by
  have hA : (0 : ℝ) < QA (n + 1) := by exact_mod_cast (Q_nonneg (n + 1)).1
  have hB : (0 : ℝ) ≤ QB (n + 1) := by exact_mod_cast (Q_nonneg (n + 1)).2.1
  have h1 := unimodular (n + 1)
  have h2 := QA_mul_ea_le n
  have h3 := mul_le_mul_of_nonneg_left (eb_lt_ea (n + 1)).le hA.le
  have h4 := mul_le_mul_of_nonneg_left (ea_lt_two_eb (n + 1)).le hB
  have e : 1 / (4 * ((n : ℝ) + 1)) = 1 / (2 * ((n : ℝ) + 1)) / 2 := by field_simp; norm_num
  rw [e]
  linarith

/-- The same bound for the convergents of the third kind. -/
lemma QC_mul_ec_ge (n : ℕ) : 1 / 2 - 1 / (4 * ((n : ℝ) + 1)) ≤ (QC (n + 1) : ℝ) * ec (n + 1) := by
  have hA : (0 : ℝ) < QA (n + 1) := by exact_mod_cast (Q_nonneg (n + 1)).1
  have hB : (0 : ℝ) ≤ QB (n + 1) := by exact_mod_cast (Q_nonneg (n + 1)).2.1
  have hC : (0 : ℝ) < QC (n + 1) := by exact_mod_cast (Q_nonneg (n + 1)).2.2
  have h1 := unimodular (n + 1)
  have h2 := QA_mul_ea_le (n + 1)
  have e1 : (QA (n + 1 + 1) : ℝ) = QB (n + 1) + QC (n + 1) := by exact_mod_cast QA_succ _
  have e2 : (QC (n + 1) : ℝ) = QB (n + 1) + QA (n + 1) := by exact_mod_cast QC_eq _
  have e3 := ea_eq (n + 1)
  have e4 := ea_succ (n + 1)
  have ha' := ea_pos (n + 1 + 1)
  have hc := ec_pos (n + 1)
  have h3 : (QC (n + 1) : ℝ) * ea (n + 1 + 1) ≤ QA (n + 1 + 1) * ea (n + 1 + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) ha'.le
  have h4 : 2 * ((QC (n + 1) : ℝ) * ec (n + 1)) =
      1 + QA (n + 1) * ec (n + 1) - QC (n + 1) * ea (n + 1 + 1) := by
    rw [e4, e2]
    linear_combination h1 - (QB (n + 1) : ℝ) * e3
  have h5 : 1 / (2 * (((n + 1 : ℕ) : ℝ) + 1)) ≤ 1 / (2 * ((n : ℝ) + 1)) := by
    push_cast; gcongr; linarith
  have h6 : 0 < (QA (n + 1) : ℝ) * ec (n + 1) := by positivity
  have e : 1 / (4 * ((n : ℝ) + 1)) = 1 / (2 * ((n : ℝ) + 1)) / 2 := by field_simp; norm_num
  rw [e]
  linarith

lemma tail_sum {a u v : ℝ} (ha : 7 ≤ a) (hu : 0 ≤ u) (hu' : u ≤ 4 / a) (hv : 0 ≤ v)
    (hv' : v ≤ 4 / a) :
    |1 / (4 * (a + 2) + u) + 1 / (4 * (a - 2) + v) - 1 / (2 * a)| ≤ 4 / a ^ 3 := by
  have ha0 : 0 < a := by linarith
  have h2 : 0 < a - 2 := by linarith
  have h4 : 0 < a ^ 2 - 4 := by nlinarith
  have main : 1 / (4 * (a + 2)) + 1 / (4 * (a - 2)) - 1 / (2 * a) = 2 / (a * (a ^ 2 - 4)) := by
    have : a ^ 2 - 4 = (a - 2) * (a + 2) := by ring
    rw [this]; field_simp; ring
  have m1 : 2 / (a * (a ^ 2 - 4)) ≤ 4 / a ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 2 * a ^ 2 ≤ 4 * (a ^ 2 - 4) := by nlinarith
    calc 2 * a ^ 3 = a * (2 * a ^ 2) := by ring
      _ ≤ a * (4 * (a ^ 2 - 4)) := by gcongr
      _ = _ := by ring
  have m0 : 0 < 2 / (a * (a ^ 2 - 4)) := by positivity
  have p1 : ∀ {b t : ℝ}, 0 < b → a ^ 2 ≤ 2 * b ^ 2 → 0 ≤ t → t ≤ 4 / a →
      1 / (4 * b) - 1 / (4 * b + t) ≤ 1 / a ^ 3 ∧ 1 / (4 * b + t) ≤ 1 / (4 * b) := by
    intro b t hb hab ht ht'
    constructor
    · have : 1 / (4 * b) - 1 / (4 * b + t) = t / (4 * b * (4 * b + t)) := by field_simp; ring
      rw [this]
      calc t / (4 * b * (4 * b + t)) ≤ (4 / a) / (4 * b * (4 * b)) := by gcongr; linarith
        _ = 1 / (a * (4 * b ^ 2)) := by field_simp
        _ ≤ 1 / (a * a ^ 2) := by gcongr; nlinarith
        _ = _ := by ring
    · gcongr; linarith
  obtain ⟨a1, a2⟩ := p1 (b := a + 2) (by linarith) (by nlinarith) hu hu'
  obtain ⟨b1, b2⟩ := p1 (b := a - 2) h2 (by nlinarith) hv hv'
  have e4 : 4 / a ^ 3 = 4 * (1 / a ^ 3) := by ring
  have : 0 < 1 / a ^ 3 := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- The refined expansion of the reciprocal error, with `a = 2 N + 1` and `N = n + 3`. -/
theorem reciprocal_expansion (n : ℕ) :
    |1 / ((QA (n + 3) : ℝ) * ea (n + 3)) -
      ((2 * (n : ℝ) + 7) + 1 / (2 * (2 * (n : ℝ) + 7)))| ≤ 4 / (2 * (n : ℝ) + 7) ^ 3 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 := reciprocal_error (n + 2)
  have h2 := forward_tail (n + 3)
  have h3 := reverse_tail (n + 1)
  obtain ⟨x1, x2⟩ := forward_bounds (n + 4)
  obtain ⟨y1, y2⟩ := reverse_bounds n
  have h4 := tail_sum (a := 2 * (n : ℝ) + 7) (u := 4 * (eb (n + 4) / ea (n + 4)) - 2)
    (v := 4 * ((QC (n + 1) : ℝ) / QA (n + 1 + 1)) - 2) (by linarith) (by linarith)
    (by
      refine le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left x2 (by norm_num)) 2) ?_
      have : 4 * (1 / 2 + 1 / (8 * (((n + 4 : ℕ) : ℝ) + 1))) - 2 = 1 / (2 * ((n : ℝ) + 5)) := by
        push_cast; field_simp; ring
      rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith) (by linarith)
    (by
      refine le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left y2 (by norm_num)) 2) ?_
      have : 4 * (1 / 2 + 1 / (8 * ((n : ℝ) + 1))) - 2 = 1 / (2 * ((n : ℝ) + 1)) := by
        field_simp; ring
      rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith)
  refine le_trans (le_of_eq ?_) h4
  congr 1
  change 1 / ((QA (n + 3) : ℝ) * ea (n + 3)) = 2 * (((n + 2 : ℕ) : ℝ) + 1) +
    eb (n + 3) / ea (n + 3) + QC (n + 2) / QA (n + 3) at h1
  change eb (n + 3) / ea (n + 3) =
    1 / 2 + 1 / (4 * (2 * (((n + 3 : ℕ) : ℝ) + 1) + eb (n + 4) / ea (n + 4)) + 2) at h2
  change (QC (n + 2) : ℝ) / QA (n + 3) =
    1 / 2 + 1 / (4 * (2 * (((n + 1 : ℕ) : ℝ) + 1) + QC (n + 1) / QA (n + 1 + 1)) + 2) at h3
  rw [h1, h2, h3]
  push_cast
  have e1 : 4 * (2 * ((n : ℝ) + 3 + 1) + eb (n + 4) / ea (n + 4)) + 2 =
      4 * (2 * (n : ℝ) + 7 + 2) + (4 * (eb (n + 4) / ea (n + 4)) - 2) := by ring
  have e2 : 4 * (2 * ((n : ℝ) + 1 + 1) + (QC (n + 1) : ℝ) / QA (n + 1 + 1)) + 2 =
      4 * (2 * (n : ℝ) + 7 - 2) + (4 * ((QC (n + 1) : ℝ) / QA (n + 1 + 1)) - 2) := by ring
  rw [e1, e2]
  ring

end HarmonicOvershoots
