import Conjectures.RubelBoundedEntire.Analysis
import Conjectures.RubelBoundedEntire.Set
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Step 1: a function with both properties has no zeros in all but finitely many of the discs

Throughout, `h` is entire with `1 ≤ ‖h z‖` for `z ∉ E`. A zero in the disc around `4 ^ n` forces a
value of modulus at least `1 / radius n` on the circle of radius `4 ^ n / 2` around `4 ^ n`.
Harnack's inequality along a chain of discs bounds the logarithm of that value by a constant times
`81 ^ n`, and this is impossible for large `n`.
-/

open Complex Metric Set ComplexConjugate

namespace RubelBoundedEntire

/-- The point `s * (a + b * I)`. -/
def pt (s a b : ℝ) : ℂ := ⟨s * a, s * b⟩

lemma re_im_bound {z c : ℂ} {R : ℝ} (h : ‖z - c‖ ≤ R) :
    (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 ≤ R ^ 2 := by
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im] at h2
  linarith

lemma norm_pt_sub_le {s a b p q r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (h : (p - a) ^ 2 + (q - b) ^ 2 ≤ r ^ 2) : ‖pt s p q - pt s a b‖ ≤ s * r := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im]
  simp only [pt]
  have := mul_le_mul_of_nonneg_left h (sq_nonneg s)
  linarith

lemma four_pow_re (n : ℕ) : ((4 : ℂ) ^ n).re = 4 ^ n := by
  have hx : (4 : ℂ) ^ n = ((4 ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [hx, ofReal_re]

lemma four_pow_im (n : ℕ) : ((4 : ℂ) ^ n).im = 0 := by
  have hx : (4 : ℂ) ^ n = ((4 ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [hx, ofReal_im]

lemma norm_four_pow_sub (j n : ℕ) : ‖(4 : ℂ) ^ j - 4 ^ n‖ = |(4 : ℝ) ^ j - 4 ^ n| := by
  rw [← Real.norm_eq_abs, ← norm_real]; push_cast; rfl

lemma four_pow_gap {j n : ℕ} (h : j ≠ n) : 3 / 4 * (4 : ℝ) ^ n ≤ ‖(4 : ℂ) ^ j - 4 ^ n‖ := by
  rw [norm_four_pow_sub]
  rcases lt_or_gt_of_ne h with h | h
  · have : (4 : ℝ) ^ (j + 1) ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) h
    rw [pow_succ] at this
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · have : (4 : ℝ) ^ (n + 1) ≤ 4 ^ j := pow_le_pow_right₀ (by norm_num) h
    rw [pow_succ] at this
    have h0 : (0 : ℝ) < 4 ^ n := by positivity
    exact le_trans (by linarith) (le_abs_self _)

lemma sixteen_le {n : ℕ} (hn : 2 ≤ n) : (16 : ℝ) ≤ 4 ^ n := by
  calc (16 : ℝ) = 4 ^ 2 := by norm_num
    _ ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hn

/-- Points above the discs and to the right of the sector are not in `E`. -/
lemma notMem_E_of_im {z : ℂ} (h1 : 1 / 50 < z.im) (h2 : 0 < z.re + z.im) : z ∉ E := by
  rw [mem_E]
  rintro (h | ⟨n, hn, h⟩)
  · linarith [le_abs_self z.im]
  · have h3 := (abs_im_le_norm _).trans (h.trans (radius_le hn))
    rw [sub_im, four_pow_im, sub_zero] at h3
    linarith [le_abs_self z.im]

/-- Points to the right of the imaginary axis at distance more than `radius n` from `4 ^ n`, and
closer to `4 ^ n` than `3 / 4 * 4 ^ n - 1 / 50`, are not in `E`. -/
lemma notMem_E_of_near {z : ℂ} {n : ℕ} (hre : 0 < z.re) (h1 : radius n < ‖z - 4 ^ n‖)
    (h2 : ‖z - 4 ^ n‖ < 3 / 4 * 4 ^ n - 1 / 50) : z ∉ E := by
  rw [mem_E]
  rintro (h | ⟨j, hj, h⟩)
  · linarith [abs_nonneg z.im]
  · rcases eq_or_ne j n with rfl | hjn
    · linarith
    · have h3 := four_pow_gap hjn
      have h4 : ‖(4 : ℂ) ^ j - 4 ^ n‖ ≤ ‖z - 4 ^ j‖ + ‖z - 4 ^ n‖ := by
        calc _ = ‖-(z - 4 ^ j) + (z - 4 ^ n)‖ := by congr 1; ring
          _ ≤ ‖-(z - 4 ^ j)‖ + ‖z - 4 ^ n‖ := norm_add_le _ _
          _ = _ := by rw [norm_neg]
      linarith [radius_le hj]

variable {h : ℂ → ℂ}

/-- Harnack's inequality on a disc around `s * (a + b * I)` that lies above the small discs and outside
the sector of `E`. -/
lemma harnack_above (hh : Differentiable ℂ h) (h1 : ∀ z ∉ E, 1 ≤ ‖h z‖) {s a b p q R r : ℝ}
    (hs : 0 < s) (hb : 1 / 50 < s * (b - R)) (hab : 0 < a + b) (hR : 2 * R ^ 2 < (a + b) ^ 2)
    (hr : 0 ≤ r) (hrR : r < R) (hpq : (p - a) ^ 2 + (q - b) ^ 2 ≤ r ^ 2) :
    Real.log ‖h (pt s p q)‖ ≤ (R + r) / (R - r) * Real.log ‖h (pt s a b)‖ ∧
      Real.log ‖h (pt s a b)‖ ≤ (R + r) / (R - r) * Real.log ‖h (pt s p q)‖ := by
  have e : (s * R + s * r) / (s * R - s * r) = (R + r) / (R - r) := by
    rw [← mul_add, ← mul_sub, mul_div_mul_left _ _ hs.ne']
  rw [← e]
  refine harnack hh (mul_lt_mul_of_pos_left hrR hs) (fun z hz => h1 z ?_)
    (norm_pt_sub_le hs.le hr hpq)
  have hR0 : 0 < R := by linarith
  have hz2 := re_im_bound (mem_closedBall_iff_norm.1 hz)
  simp only [pt] at hz2
  set x := z.re - s * a
  set y := z.im - s * b
  have hx : z.re = x + s * a := by ring
  have hy : z.im = y + s * b := by ring
  refine notMem_E_of_im ?_ ?_
  · have : |y| ≤ s * R := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x]) (by positivity)
    rw [hy]; linarith [(abs_le.1 this).1]
  · have h3 : (x + y) ^ 2 < (s * (a + b)) ^ 2 := by
      have := mul_lt_mul_of_pos_left hR (by positivity : 0 < s ^ 2)
      nlinarith [sq_nonneg (x - y)]
    have := (abs_lt.1 (abs_lt_of_sq_lt_sq h3 (by positivity))).1
    rw [hx, hy]; linarith

lemma log_nonneg_pt (h1 : ∀ z ∉ E, 1 ≤ ‖h z‖) {s : ℝ} (hs : 1 ≤ s) :
    0 ≤ Real.log ‖h (pt s 1 1)‖ :=
  Real.log_nonneg (h1 _ (notMem_E_of_im (by simp only [pt]; linarith) (by simp only [pt]; linarith)))

lemma growth_diagonal (hh : Differentiable ℂ h) (h1 : ∀ z ∉ E, 1 ≤ ‖h z‖) (m : ℕ) :
    Real.log ‖h (pt (2 ^ m) 1 1)‖ ≤ 9 ^ m * Real.log ‖h (pt 1 1 1)‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have e : pt (2 ^ (m + 1)) 1 1 = pt (2 ^ m) 2 2 := by
      simp only [pt, pow_succ, mul_one]
    have := (harnack_above hh h1 (s := 2 ^ m) (a := 2) (b := 2) (p := 1) (q := 1) (R := 1.9)
      (r := 1.42) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2
    have h0 := log_nonneg_pt h1 hs
    rw [e, pow_succ]
    calc _ ≤ _ := this
      _ ≤ 9 * Real.log ‖h (pt (2 ^ m) 1 1)‖ := mul_le_mul_of_nonneg_right (by norm_num) h0
      _ ≤ 9 * (9 ^ m * Real.log ‖h (pt 1 1 1)‖) := by gcongr
      _ = _ := by ring

/-- On the upper half of the circle of radius `4 ^ n / 2` around `4 ^ n` the function `log ‖h‖` is
at most `539 * 81 ^ n` times its value at `1 + I`. -/
lemma circle_upper (hh : Differentiable ℂ h) (h1 : ∀ z ∉ E, 1 ≤ ‖h z‖) {n : ℕ} (hn : 2 ≤ n)
    {z : ℂ} (hz : ‖z - 4 ^ n‖ = 4 ^ n / 2) (him : 0 ≤ z.im) :
    Real.log ‖h z‖ ≤ 539 * 81 ^ n * Real.log ‖h (pt 1 1 1)‖ := by
  have hs := sixteen_le hn
  set s : ℝ := 4 ^ n with hsdef
  have s0 : 0 < s := by linarith
  obtain ⟨p, q, rfl⟩ : ∃ p q, z = pt s p q :=
    ⟨z.re / s, z.im / s, by apply Complex.ext <;> simp only [pt] <;> field_simp⟩
  have q0 : 0 ≤ q := by
    simp only [pt] at him
    exact nonneg_of_mul_nonneg_right him s0
  have hc : (4 : ℂ) ^ n = pt s 1 0 := by
    apply Complex.ext <;> simp [pt, four_pow_re, four_pow_im, hsdef]
  have hpq : (p - 1) ^ 2 + q ^ 2 = 1 / 4 := by
    have h2 := congrArg (· ^ 2) hz
    simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, hc, pt] at h2
    have h3 : s ^ 2 * ((p - 1) ^ 2 + q ^ 2) = s ^ 2 * (1 / 4) := by linarith
    exact mul_left_cancel₀ (by positivity) h3
  have A := (harnack hh (c := pt s p q) (w := pt s p (q + 0.2)) (R := s * 0.24) (r := s * 0.2)
    (by linarith) (fun w hw => h1 w ?_) (norm_pt_sub_le s0.le (by norm_num) (by norm_num))).2
  · have B := (harnack_above hh h1 (s := s) (a := 1) (b := 1) (p := p) (q := q + 0.2) (R := 0.99)
      (r := 0.95) s0 (by linarith) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by nlinarith)).1
    have h0 := log_nonneg_pt h1 (by linarith : 1 ≤ s)
    have G := growth_diagonal hh h1 (2 * n)
    have e2 : (2 : ℝ) ^ (2 * n) = s := by rw [pow_mul, hsdef]; norm_num
    have e9 : (9 : ℝ) ^ (2 * n) = 81 ^ n := by rw [pow_mul]; norm_num
    rw [e2, e9] at G
    have e : (s * 0.24 + s * 0.2) / (s * 0.24 - s * 0.2) = 11 := by
      rw [← mul_add, ← mul_sub, mul_div_mul_left _ _ s0.ne']; norm_num
    rw [e] at A
    have B' : Real.log ‖h (pt s p (q + 0.2))‖ ≤ 49 * Real.log ‖h (pt s 1 1)‖ :=
      B.trans (mul_le_mul_of_nonneg_right (by norm_num) h0)
    linarith
  · rw [mem_closedBall_iff_norm] at hw
    have hp : 1 / 2 ≤ p := by nlinarith
    have hre := (abs_le.1 ((abs_re_le_norm _).trans hw)).1
    simp only [sub_re, pt] at hre
    have u1 : ‖w - 4 ^ n‖ ≤ s * 0.24 + s / 2 := by
      calc _ = ‖(w - pt s p q) + (pt s p q - 4 ^ n)‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    have u2 : s / 2 ≤ s * 0.24 + ‖w - 4 ^ n‖ := by
      calc s / 2 = ‖-(w - pt s p q) + (w - 4 ^ n)‖ := by rw [← hz]; congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_neg]; linarith)
    refine notMem_E_of_near (n := n) (by nlinarith) ?_ ?_
    · linarith [radius_le (by lia : 1 ≤ n)]
    · rw [← hsdef]; linarith

/-- A zero in the disc around `4 ^ n` forces a large value on the circle of radius `4 ^ n / 2`. -/
lemma large_value_of_zero (hh : Differentiable ℂ h) (h1 : ∀ z ∉ E, 1 ≤ ‖h z‖) {n : ℕ} (hn : 2 ≤ n)
    {a : ℂ} (ha : ‖a - 4 ^ n‖ ≤ radius n) (h0 : h a = 0) :
    ∃ z : ℂ, ‖z - 4 ^ n‖ = 4 ^ n / 2 ∧ ((4 : ℝ) ^ n) ^ n ≤ Real.log ‖h z‖ := by
  have hs := sixteen_le hn
  have hd1 := radius_le (by lia : 1 ≤ n)
  have hd0 : 0 < radius n := Real.exp_pos _
  set δ := radius n with hδ
  have hq : Differentiable ℂ (dslope h a) := by
    rw [← differentiableOn_univ, differentiableOn_dslope Filter.univ_mem]
    exact hh.differentiableOn
  have nq : ∀ z, ‖h z‖ = ‖z - a‖ * ‖dslope h a z‖ := by
    intro z
    have := sub_smul_dslope h a z
    rw [h0, sub_zero] at this
    rw [← this, norm_smul]
  obtain ⟨z, hz, hmax⟩ := exists_mem_frontier_isMaxOn_norm (f := dslope h a)
    (U := ball ((4 : ℂ) ^ n) (4 ^ n / 2)) isBounded_ball ⟨4 ^ n, mem_ball_self (by positivity)⟩
    hq.diffContOnCl
  rw [frontier_ball _ (by positivity), mem_sphere_iff_norm] at hz
  refine ⟨z, hz, ?_⟩
  set y : ℂ := 4 ^ n + (2 * δ : ℝ)
  have hy : ‖y - 4 ^ n‖ = 2 * δ := by
    rw [add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by positivity)]
  have hyE : y ∉ E := by
    refine notMem_E_of_near (n := n) ?_ (by rw [hy]; linarith) (by rw [hy]; linarith)
    rw [add_re, four_pow_re, ofReal_re]; positivity
  have hya : ‖y - a‖ ≤ 3 * δ := by
    calc _ = ‖(y - 4 ^ n) - (a - 4 ^ n)‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
  have hle : ‖dslope h a y‖ ≤ ‖dslope h a z‖ :=
    hmax (subset_closure (by rw [mem_ball_iff_norm, hy]; linarith))
  have k1 : 1 ≤ 3 * δ * ‖dslope h a z‖ := by
    calc 1 ≤ ‖y - a‖ * ‖dslope h a y‖ := (h1 y hyE).trans_eq (nq y)
      _ ≤ _ := mul_le_mul hya hle (norm_nonneg _) (by positivity)
  have hza : 3 ≤ ‖z - a‖ := by
    have : ‖z - 4 ^ n‖ ≤ ‖z - a‖ + ‖a - 4 ^ n‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith
  have k2 : 1 / δ ≤ ‖h z‖ := by
    rw [div_le_iff₀ hd0, nq]
    nlinarith [mul_nonneg (norm_nonneg (dslope h a z)) hd0.le]
  have e : ((4 : ℝ) ^ n) ^ n = Real.log (1 / δ) := by
    rw [hδ, radius, one_div, ← Real.exp_neg, Real.log_exp, neg_neg]
  rw [e]
  exact Real.log_le_log (by positivity) k2

/-- The reflected function `z ↦ conj (h (conj z))`. -/
noncomputable def reflect (h : ℂ → ℂ) (z : ℂ) : ℂ := conj (h (conj z))

lemma differentiable_reflect (hh : Differentiable ℂ h) : Differentiable ℂ (reflect h) :=
  fun z => by
    have t := (hh (conj z)).conj_conj
    rw [conj_conj] at t
    exact t

lemma norm_reflect (z : ℂ) : ‖reflect h z‖ = ‖h (conj z)‖ := by rw [reflect, norm_conj]

lemma norm_conj_sub (z : ℂ) (n : ℕ) : ‖conj z - 4 ^ n‖ = ‖z - 4 ^ n‖ := by
  rw [← norm_conj (z - 4 ^ n), map_sub, map_pow, conj_ofNat]

lemma conj_mem_E {z : ℂ} : conj z ∈ E ↔ z ∈ E := by
  simp only [mem_E, conj_im, conj_re, abs_neg, norm_conj_sub]

/-- **Step 1.** An entire function with `1 ≤ ‖h‖` off `E` has no zero in the disc around `4 ^ n` for
all large `n`. -/
theorem exists_no_zeros (hh : Differentiable ℂ h) (h1 : ∀ z ∉ E, 1 ≤ ‖h z‖) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n, n₀ ≤ n → ∀ a : ℂ, ‖a - 4 ^ n‖ ≤ radius n → h a ≠ 0 := by
  have hh' := differentiable_reflect hh
  have h1' : ∀ z ∉ E, 1 ≤ ‖reflect h z‖ := fun z hz => by
    rw [norm_reflect]; exact h1 _ (fun hc => hz (conj_mem_E.1 hc))
  set V := max (Real.log ‖h (pt 1 1 1)‖) (Real.log ‖reflect h (pt 1 1 1)‖)
  obtain ⟨m, hm⟩ := exists_nat_ge (539 * V)
  refine ⟨max 5 m, by lia, fun n hn a ha h0 => ?_⟩
  have hn5 : 5 ≤ n := by lia
  obtain ⟨z, hz, hbig⟩ := large_value_of_zero hh h1 (by lia) ha h0
  have hV : Real.log ‖h z‖ ≤ 539 * 81 ^ n * V := by
    rcases le_total 0 z.im with him | him
    · exact (circle_upper hh h1 (by lia) hz him).trans (by gcongr; exact le_max_left _ _)
    · have hz' : ‖conj z - 4 ^ n‖ = 4 ^ n / 2 := (norm_conj_sub z n).trans hz
      have := circle_upper hh' h1' (by lia) hz' (by rw [conj_im]; linarith)
      rw [norm_reflect, conj_conj] at this
      exact this.trans (by gcongr; exact le_max_right _ _)
  have b1 : (2 : ℝ) ^ n * 81 ^ n ≤ ((4 : ℝ) ^ n) ^ n := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by norm_num) ?_ n
    calc (2 * 81 : ℝ) ≤ 4 ^ 5 := by norm_num
      _ ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hn5
  have b2 : (2 : ℝ) ^ n ≤ 539 * V := by
    have : (0 : ℝ) < 81 ^ n := by positivity
    refine le_of_mul_le_mul_right ?_ this
    linarith
  have b3 : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have b4 : (m : ℝ) ≤ n := by exact_mod_cast (by lia : m ≤ n)
  linarith

end RubelBoundedEntire
