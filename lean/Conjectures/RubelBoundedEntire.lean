import Conjectures.RubelBoundedEntire.NoZeros
import Mathlib.Analysis.Complex.Liouville

/-!
# Rubel's question on entire functions bounded on a set and bounded away from zero off it

L. A. Rubel asked (Problem 2.54 in Hayman and Lingham, *Research Problems in Function Theory*):
let `E` be a closed set in the plane such that some transcendental entire function is bounded on `E`
and some transcendental entire function is bounded away from `0` on the complement of `E`. Must one
transcendental entire function do both?

The answer is no. The set `E` of `Conjectures.RubelBoundedEntire.Set` is the closed sector
`|arg (-z)| ≤ π / 4` together with the closed discs of radius `exp (-(4 ^ n) ^ n)` around `4 ^ n`,
`n ≥ 1`. The main theorem `rubel_counterexample` says that `E` is closed, has both properties, and
that every entire function that is bounded on `E` and bounded away from `0` off `E` is constant.
`rubel_question_false` is the negative answer to the question itself.

Step 1 (`exists_no_zeros`): such a function has no zeros in the discs with large index. Step 2 (in
this file): then it is bounded. Harnack's inequality carries the bound at the points `4 ^ n` to the
closed quadrants on both sides of the positive half-line, and a maximum principle on triangles with
a side on the boundary of the sector carries it to that boundary.
-/

open Complex Metric Set ComplexConjugate

namespace RubelBoundedEntire

variable {h : ℂ → ℂ}

/-- The situation of Step 2, after normalisation: `1 ≤ ‖h z‖` for all `z` outside the closed sector
with `ρ ≤ ‖z‖`, and `h` is bounded by `C` on the closed sector and at the points `4 ^ n`, `n ≥ 1`. -/
structure Tame (h : ℂ → ℂ) (C ρ : ℝ) : Prop where
  diff : Differentiable ℂ h
  one_le : ∀ z : ℂ, -z.re < |z.im| → ρ ≤ ‖z‖ → 1 ≤ ‖h z‖
  sector_le : ∀ z : ℂ, |z.im| ≤ -z.re → ‖h z‖ ≤ C
  point_le : ∀ n : ℕ, 1 ≤ n → ‖h (4 ^ n)‖ ≤ C

lemma pt_mul (s t a b : ℝ) : pt (s * t) a b = pt s (t * a) (t * b) := by
  simp only [pt, mul_assoc]

/-- Harnack's inequality on a disc around `s * (a + b * I)` that stays to the right of the line
`re + im = s * m`. -/
lemma Tame.harnack_right {C ρ : ℝ} (H : Tame h C ρ) {s a b p q R r m : ℝ} (hs : 0 < s)
    (hm : ρ ≤ s * m / 2) (m0 : 0 < m) (hab : 0 ≤ a + b - m)
    (hR : 2 * R ^ 2 ≤ (a + b - m) ^ 2) (hr : 0 ≤ r) (hrR : r < R)
    (hpq : (p - a) ^ 2 + (q - b) ^ 2 ≤ r ^ 2) :
    Real.log ‖h (pt s p q)‖ ≤ (R + r) / (R - r) * Real.log ‖h (pt s a b)‖ ∧
      Real.log ‖h (pt s a b)‖ ≤ (R + r) / (R - r) * Real.log ‖h (pt s p q)‖ := by
  have e : (s * R + s * r) / (s * R - s * r) = (R + r) / (R - r) := by
    rw [← mul_add, ← mul_sub, mul_div_mul_left _ _ hs.ne']
  rw [← e]
  refine harnack H.diff (mul_lt_mul_of_pos_left hrR hs) (fun z hz => ?_)
    (norm_pt_sub_le hs.le hr hpq)
  have hz2 := re_im_bound (mem_closedBall_iff_norm.1 hz)
  simp only [pt] at hz2
  have h3 : ((z.re - s * a) + (z.im - s * b)) ^ 2 ≤ (s * (a + b - m)) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hR (sq_nonneg s)
    nlinarith [sq_nonneg ((z.re - s * a) - (z.im - s * b))]
  have h4 := (abs_le.1 (abs_le_of_sq_le_sq h3 (by positivity))).1
  have h5 : 0 < s * m := by positivity
  have h6 : s * m ≤ z.re + z.im := by linarith
  refine H.one_le z (by linarith [le_abs_self z.im]) ?_
  linarith [re_le_norm z, im_le_norm z]

lemma Tame.one_le_C {C ρ : ℝ} (H : Tame h C ρ) : 1 ≤ C := by
  obtain ⟨n, hn⟩ := exists_nat_ge ρ
  have h3 : (n : ℝ) < 4 ^ n := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 4)
  have h4 : (4 : ℝ) ^ n ≤ 4 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by lia)
  have h5 : (0 : ℝ) < 4 ^ (n + 1) := by positivity
  refine (H.one_le (4 ^ (n + 1)) ?_ ?_).trans (H.point_le (n + 1) (by lia))
  · rw [four_pow_re, four_pow_im, abs_zero]; linarith
  · rw [norm_pow, norm_ofNat]; linarith

/-- The bound on the positive half-line. -/
lemma Tame.log_real {C ρ : ℝ} (H : Tame h C ρ) {x : ℝ} (hx4 : 4 ≤ x) (hx : 8 * ρ ≤ x) :
    Real.log ‖h (pt x 1 0)‖ ≤ 13 * Real.log C := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near (by linarith : 1 ≤ x) (by norm_num : (1 : ℝ) < 4)
  rw [pow_succ] at h2
  have hn : 1 ≤ n := by
    by_contra hn
    have : n = 0 := by lia
    rw [this] at h2; linarith
  have hb : ∀ z ∈ closedBall (pt x 1 0) (7 / 8 * x), 1 ≤ ‖h z‖ := by
    intro z hz
    have := (abs_le.1 ((abs_re_le_norm _).trans (mem_closedBall_iff_norm.1 hz))).1
    simp only [sub_re, pt] at this
    exact H.one_le z (by linarith [abs_nonneg z.im]) (by linarith [re_le_norm z])
  have hd : ‖(4 : ℂ) ^ n - pt x 1 0‖ ≤ 3 / 4 * x := by
    have e : (4 : ℂ) ^ n - pt x 1 0 = ((4 ^ n - x : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [pt, four_pow_re, four_pow_im]
    rw [e, norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have A := (harnack H.diff (by linarith) hb hd).2
  have e : (7 / 8 * x + 3 / 4 * x) / (7 / 8 * x - 3 / 4 * x) = 13 := by
    field_simp; norm_num
  rw [e] at A
  have hp : 1 ≤ ‖h (4 ^ n)‖ := hb _ (mem_closedBall_iff_norm.2 (hd.trans (by linarith)))
  have := Real.log_le_log (by linarith) (H.point_le n hn)
  linarith

/-- The bound on the closed first quadrant, with `x = re z + im z`. -/
lemma Tame.log_quadrant {C ρ : ℝ} (H : Tame h C ρ) {x p q : ℝ} (hx4 : 4 ≤ x) (hx : 10 * ρ ≤ x)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    Real.log ‖h (pt x p q)‖ ≤ 1053 * Real.log C := by
  have x0 : 0 < x := by linarith
  have hC := Real.log_nonneg H.one_le_C
  have A := H.log_real hx4 (by linarith)
  have B := (H.harnack_right (s := x) (a := 1) (b := 1) (p := 1) (q := 0) (R := 5 / 4) (r := 1)
    (m := 1 / 5) x0 (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2
  have D := (H.harnack_right (s := x) (a := 1) (b := 1) (p := p) (q := q) (R := 5 / 4) (r := 1)
    (m := 1 / 5) x0 (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by nlinarith [mul_nonneg hp hq])).1
  norm_num at B D
  linarith

/-- The bound near the boundary ray of the sector. The point is `a * (-1 + I) + b * (1 + I)`. -/
lemma Tame.log_near_ray {C ρ : ℝ} (H : Tame h C ρ) {a b : ℝ} (ha4 : 2 ≤ a) (ha : 5 * ρ ≤ a)
    (hb : 0 < b) (hba : b ≤ a) :
    Real.log ‖h ⟨b - a, a + b⟩‖ ≤ 4212 * Real.log C * (a / b) := by
  have a0 : 0 < a := by linarith
  have hC := Real.log_nonneg H.one_le_C
  have h2 : (0 : ℝ) < √2 := by positivity
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have A := H.log_quadrant (x := 2 * a) (p := 0) (q := 1) (by linarith) (by linarith) le_rfl
    zero_le_one (by norm_num)
  have h15 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have B := (harnack H.diff (c := pt (2 * a) 0 1) (w := ⟨b - a, a + b⟩) (R := √2 * (a - b / 2))
    (r := √2 * (a - b)) (mul_lt_mul_of_pos_left (by linarith) h2) (fun z hz => ?_) ?_).1
  · have e : (√2 * (a - b / 2) + √2 * (a - b)) / (√2 * (a - b / 2) - √2 * (a - b)) =
        (4 * a - 3 * b) / b := by
      rw [← mul_add, ← mul_sub, mul_div_mul_left _ _ h2.ne', div_eq_div_iff (by linarith) hb.ne']
      ring
    rw [e] at B
    calc _ ≤ _ := B
      _ ≤ (4 * a - 3 * b) / b * (1053 * Real.log C) :=
        mul_le_mul_of_nonneg_left A (div_nonneg (by linarith) hb.le)
      _ ≤ 4 * a / b * (1053 * Real.log C) := by gcongr; linarith
      _ = _ := by ring
  · have hz1 := mem_closedBall_iff_norm.1 hz
    have hz2 := re_im_bound hz1
    simp only [pt, mul_zero, mul_one, sub_zero, mul_pow, h2sq] at hz2
    have h3 : (z.re + (z.im - 2 * a)) ^ 2 ≤ (2 * (a - b / 2)) ^ 2 := by
      nlinarith [sq_nonneg (z.re - (z.im - 2 * a))]
    have h4 := (abs_le.1 (abs_le_of_sq_le_sq h3 (by linarith))).1
    refine H.one_le z (by linarith [le_abs_self z.im]) ?_
    have h5 := (abs_le.1 ((abs_im_le_norm _).trans hz1)).1
    simp only [sub_im, pt, mul_one] at h5
    have h6 : √2 * (a - b / 2) ≤ 3 / 2 * a := mul_le_mul h15 (by linarith) (by linarith)
      (by norm_num)
    have h7 := im_le_norm z
    have : ρ ≤ a / 2 := by linarith
    linarith
  · refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h2.le (by linarith))).1 ?_
    rw [← normSq_eq_norm_sq, normSq_apply, mul_pow, h2sq]
    simp only [sub_re, sub_im, pt]
    nlinarith

/-- The bound for all large points of the closed upper half-plane outside the sector. -/
lemma Tame.bounded_upper {C ρ : ℝ} (H : Tame h C ρ) :
    ∃ B σ : ℝ, ∀ z : ℂ, 0 ≤ z.im → -z.re < |z.im| → σ ≤ ‖z‖ → ‖h z‖ ≤ B := by
  have hC1 := H.one_le_C
  have hC := Real.log_nonneg hC1
  set L := Real.log C
  set K := 4212 * L * 3 + 1 with hK
  have K0 : 0 < K := by positivity
  refine ⟨C * Real.exp (4 * K), max 16 (40 * ρ), fun z him hz hσ => ?_⟩
  have s1 := (le_max_left _ _).trans hσ
  have s2 := (le_max_right _ _).trans hσ
  rw [abs_of_nonneg him] at hz
  have hn := norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg him] at hn
  -- a bound for the logarithm suffices
  have fin : Real.log ‖h z‖ ≤ 4 * K → ‖h z‖ ≤ C * Real.exp (4 * K) := by
    intro hl
    have h1 : 1 ≤ ‖h z‖ :=
      H.one_le z (by rw [abs_of_nonneg him]; exact hz) (by linarith [norm_nonneg z])
    have h2 := (Real.log_le_iff_le_exp (by linarith)).1 hl
    exact h2.trans (le_mul_of_one_le_left (Real.exp_pos _).le hC1)
  rcases le_total 0 z.re with hre | hre
  · rw [abs_of_nonneg hre] at hn
    have x0 : 0 < z.re + z.im := by linarith
    have e : z = pt (z.re + z.im) (z.re / (z.re + z.im)) (z.im / (z.re + z.im)) := by
      apply Complex.ext <;> simp only [pt] <;> field_simp
    apply fin
    rw [e]
    refine (H.log_quadrant (by linarith) (by linarith) (by positivity) (by positivity)
      (by field_simp)).trans (by linarith)
  rw [abs_of_nonpos hre] at hn
  obtain ⟨a, b, ha, hb⟩ : ∃ a b : ℝ, b - a = z.re ∧ a + b = z.im :=
    ⟨(z.im - z.re) / 2, (z.im + z.re) / 2, by ring, by ring⟩
  have ez : z = ⟨b - a, a + b⟩ := Complex.ext ha.symm hb.symm
  have b0 : 0 < b := by linarith
  have hba : b ≤ a := by linarith
  have a8 : 8 ≤ a := by linarith
  have aρ : 20 * ρ ≤ a := by linarith
  rcases le_or_gt (a / 2) b with hab | hab
  · apply fin
    rw [ez]
    have h1 : a / b ≤ 2 := by rw [div_le_iff₀ b0]; linarith
    have h2 := H.log_near_ray (by linarith) (by linarith) b0 hba
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4212 * L)
    linarith
  · -- the triangle with a side on the boundary ray
    set F : ℂ → ℂ := fun w => h (a * (-1 + I) + a / 2 * (w * (1 - I))) with hF
    have eF : ∀ w : ℂ, a * (-1 + I) + a / 2 * (w * (1 - I)) =
        (⟨a / 2 * w.im - a * (1 - w.re / 2), a * (1 - w.re / 2) + a / 2 * w.im⟩ : ℂ) := by
      intro w
      have e2 : (a / 2 : ℂ) = ((a / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [e2]
      apply Complex.ext <;> simp <;> ring
    obtain ⟨t, hbt⟩ : ∃ t, b = a / 2 * t := ⟨b / (a / 2), by field_simp⟩
    have t0 : 0 < t := pos_of_mul_pos_right (hbt ▸ b0) (by linarith)
    have key := norm_le_of_base_of_height (H := F) (C := C) (K := K) (t := t)
      (H.diff.comp (by fun_prop)) hC1 K0 ?_ ?_ t0 (by nlinarith)
    · rw [hF] at key
      simp only [eF] at key
      convert key using 3
      rw [ez]
      apply Complex.ext <;> simp <;> linarith
    · intro u hu
      rw [hF]
      simp only [eF]
      refine H.sector_le _ ?_
      have := (abs_le.1 hu).2
      have h0 : 0 ≤ a * (1 - u / 2) := mul_nonneg (by linarith) (by linarith)
      simp only [ofReal_re, ofReal_im, mul_zero, zero_sub, add_zero, neg_neg]
      rw [abs_of_nonneg h0]
    · intro w w0 w1
      have hw := abs_le.1 (by linarith : |w.re| ≤ 1)
      have hw2 := le_abs_self w.re
      have hF' : F w = h ⟨a / 2 * w.im - a * (1 - w.re / 2), a * (1 - w.re / 2) + a / 2 * w.im⟩ := by
        rw [hF]; simp only [eF]
      have g1 : a / 2 ≤ a * (1 - w.re / 2) := by nlinarith
      have g2 : a * (1 - w.re / 2) ≤ 3 / 2 * a := by nlinarith
      have g3 := H.log_near_ray (a := a * (1 - w.re / 2)) (b := a / 2 * w.im) (by linarith)
        (by linarith) (by positivity) (by nlinarith)
      have g4 : a * (1 - w.re / 2) / (a / 2 * w.im) ≤ 3 / w.im := by
        rw [div_le_div_iff₀ (by positivity) w0]; nlinarith
      have g5 : Real.log ‖F w‖ ≤ K / w.im := by
        rw [hF']
        calc _ ≤ _ := g3
          _ ≤ 4212 * L * (3 / w.im) := by gcongr
          _ = 4212 * L * 3 / w.im := by ring
          _ ≤ K / w.im := by gcongr; linarith
      rcases (norm_nonneg (F w)).eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      · exact (Real.log_le_iff_le_exp h0).1 g5

lemma Tame.reflect {C ρ : ℝ} (H : Tame h C ρ) : Tame (reflect h) C ρ where
  diff := differentiable_reflect H.diff
  one_le z h1 h2 := by
    rw [norm_reflect]
    exact H.one_le _ (by rwa [conj_im, conj_re, abs_neg]) (by rwa [norm_conj])
  sector_le z h1 := by
    rw [norm_reflect]
    exact H.sector_le _ (by rwa [conj_im, conj_re, abs_neg])
  point_le n hn := by
    rw [norm_reflect, map_pow, conj_ofNat]
    exact H.point_le n hn

/-- **Step 2.** In the situation of `Tame` the function is constant. -/
lemma Tame.constant {C ρ : ℝ} (H : Tame h C ρ) (z w : ℂ) : h z = h w := by
  obtain ⟨B, σ, h1⟩ := H.bounded_upper
  obtain ⟨B', σ', h2⟩ := H.reflect.bounded_upper
  obtain ⟨N, hN⟩ := (isCompact_closedBall (0 : ℂ) (max σ σ')).exists_bound_of_continuousOn
    H.diff.continuous.continuousOn
  refine H.diff.apply_eq_apply_of_bounded ?_ z w
  refine (isBounded_iff_forall_norm_le).2 ⟨max (max B B') (max N C), ?_⟩
  rintro _ ⟨y, rfl⟩
  rcases le_or_gt ‖y‖ (max σ σ') with hy | hy
  · exact (hN y (mem_closedBall_zero_iff.2 hy)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  rcases le_or_gt |y.im| (-y.re) with hs | hs
  · exact (H.sector_le y hs).trans ((le_max_right _ _).trans (le_max_right _ _))
  rcases le_total 0 y.im with him | him
  · exact (h1 y him hs ((le_max_left _ _).trans hy.le)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · have := h2 (conj y) (by rw [conj_im]; linarith) (by rwa [conj_im, conj_re, abs_neg])
      (by rw [norm_conj]; exact (le_max_right _ _).trans hy.le)
    rw [norm_reflect, conj_conj] at this
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))

/-- If `h` has no zeros in the discs with index at least `n₀`, then `1 ≤ ‖h z‖` at all points outside
the sector with modulus at least `4 ^ n₀ / 2`. -/
lemma one_le_of_no_zeros (hh : Differentiable ℂ h) (h1 : ∀ z ∉ E, 1 ≤ ‖h z‖) {n₀ : ℕ}
    (hn₀ : 2 ≤ n₀) (hz : ∀ n, n₀ ≤ n → ∀ a : ℂ, ‖a - 4 ^ n‖ ≤ radius n → h a ≠ 0) {z : ℂ}
    (hs : -z.re < |z.im|) (hρ : 4 ^ n₀ / 2 ≤ ‖z‖) : 1 ≤ ‖h z‖ := by
  by_cases hzE : z ∈ E
  swap
  · exact h1 z hzE
  rcases mem_E.1 hzE with h2 | ⟨n, hn, h2⟩
  · linarith
  have hr := radius_le hn
  have hn' : n₀ ≤ n := by
    by_contra hc
    have a1 : (4 : ℝ) ^ (n + 1) ≤ 4 ^ n₀ := pow_le_pow_right₀ (by norm_num) (by lia)
    rw [pow_succ] at a1
    have a2 := sixteen_le hn₀
    have a3 : ‖z‖ ≤ ‖z - 4 ^ n‖ + ‖(4 : ℂ) ^ n‖ := norm_le_norm_sub_add _ _
    rw [norm_pow, norm_ofNat] at a3
    linarith
  have h16 := sixteen_le (hn₀.trans hn')
  -- in the disc of radius `1` around `4 ^ n` only the small disc belongs to `E`
  have hsub : ∀ w : ℂ, ‖w - 4 ^ n‖ ≤ 1 → radius n < ‖w - 4 ^ n‖ → 1 ≤ ‖h w‖ := by
    intro w hw hw2
    refine h1 w (notMem_E_of_near ?_ hw2 (by linarith))
    have := (abs_le.1 ((abs_re_le_norm _).trans hw)).1
    rw [sub_re, four_pow_re] at this
    linarith
  have hne : ∀ w ∈ closedBall ((4 : ℂ) ^ n) 1, h w ≠ 0 := by
    intro w hw
    rcases le_or_gt ‖w - 4 ^ n‖ (radius n) with hc | hc
    · exact hz n hn' w hc
    · exact norm_pos_iff.1 (one_pos.trans_le (hsub w (mem_closedBall_iff_norm.1 hw) hc))
  have key := norm_le_of_forall_mem_frontier_norm_le (f := fun w => (h w)⁻¹)
    (U := ball ((4 : ℂ) ^ n) 1) (C := 1) isBounded_ball ?_ ?_
    (subset_closure (mem_ball_iff_norm.2 (by linarith : ‖z - 4 ^ n‖ < 1)))
  · have hp : 0 < ‖h z‖ := norm_pos_iff.2 (hz n hn' z h2)
    rw [norm_inv] at key
    exact (inv_le_one₀ hp).1 key
  · refine DifferentiableOn.diffContOnCl fun w hw => ?_
    rw [closure_ball _ one_ne_zero] at hw
    exact ((hh w).inv (hne w hw)).differentiableWithinAt
  · intro w hw
    rw [frontier_ball _ one_ne_zero, mem_sphere_iff_norm] at hw
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (hsub w hw.le (by linarith))

/-- Every entire function that is bounded on `E` and bounded away from `0` off `E` is constant. -/
theorem constant_of_bounded (hh : Differentiable ℂ h) (hb : BoundedOn h E)
    (ha : BoundedAwayFromZeroOn h Eᶜ) (z w : ℂ) : h z = h w := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨c, c0, hc⟩ := ha
  set k : ℂ → ℂ := fun y => h y / c with hk
  have nk : ∀ y, ‖k y‖ = ‖h y‖ / c := fun y => by
    rw [hk, norm_div, norm_real, Real.norm_of_nonneg c0.le]
  have dk : Differentiable ℂ k := hh.div_const _
  have k1 : ∀ y ∉ E, 1 ≤ ‖k y‖ := fun y hy => by
    rw [nk, one_le_div c0]; exact hc y hy
  have k2 : ∀ y ∈ E, ‖k y‖ ≤ C / c := fun y hy => by
    rw [nk]; exact div_le_div_of_nonneg_right (hC y hy) c0.le
  obtain ⟨n₀, hn₀, hz⟩ := exists_no_zeros dk k1
  have T : Tame k (C / c) (4 ^ n₀ / 2) :=
    { diff := dk
      one_le := fun y hy hρ => one_le_of_no_zeros dk k1 hn₀ hz hy hρ
      sector_le := fun y hy => k2 y (mem_E.2 (Or.inl hy))
      point_le := fun n hn => k2 _ (mem_E.2 (Or.inr ⟨n, hn, by
        rw [sub_self, norm_zero]; exact (Real.exp_pos _).le⟩)) }
  have := T.constant z w
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast c0.ne'
  exact (div_left_inj' hc0).1 this

/-- **Main theorem.** The explicit set `E` is closed, some transcendental entire function is bounded
on `E`, some transcendental entire function is bounded away from `0` off `E`, and every entire
function with both properties is constant. -/
theorem rubel_counterexample :
    IsClosed E ∧
    (∃ f, TranscendentalEntire f ∧ BoundedOn f E) ∧
    (∃ g, TranscendentalEntire g ∧ BoundedAwayFromZeroOn g Eᶜ) ∧
    ∀ h, Differentiable ℂ h → BoundedOn h E → BoundedAwayFromZeroOn h Eᶜ → ∃ c, ∀ z, h z = c :=
  ⟨isClosed_E, ⟨_, transcendental_exp_neg_sq, bounded_exp_neg_sq⟩,
    ⟨_, transcendental_coshSqrt, awayFromZero_coshSqrt⟩,
    fun h hh hb ha => ⟨h 0, fun z => constant_of_bounded hh hb ha z 0⟩⟩

/-- The answer to Rubel's question (Problem 2.54 of Hayman and Lingham) is no. -/
theorem rubel_question_false :
    ¬ ∀ A : Set ℂ, IsClosed A →
      (∃ f, TranscendentalEntire f ∧ BoundedOn f A) →
      (∃ g, TranscendentalEntire g ∧ BoundedAwayFromZeroOn g Aᶜ) →
      ∃ h, TranscendentalEntire h ∧ BoundedOn h A ∧ BoundedAwayFromZeroOn h Aᶜ := by
  intro H
  obtain ⟨h1, h2, h3, h4⟩ := rubel_counterexample
  obtain ⟨h, ⟨hd, hp⟩, hb, ha⟩ := H E h1 h2 h3
  obtain ⟨c, hc⟩ := h4 h hd hb ha
  exact hp ⟨Polynomial.C c, fun z => by rw [hc, Polynomial.eval_C]⟩

/-- The radius of the disc around `4 ^ n`, written with a single exponent. -/
theorem radius_eq (n : ℕ) : radius n = Real.exp (-(4 : ℝ) ^ (n ^ 2)) := by
  rw [radius, ← pow_mul, pow_two]

/-- The set `E` in real coordinates, without the argument function. -/
theorem E_eq : E = {z : ℂ | |z.im| ≤ -z.re ∨
    ∃ n : ℕ, 1 ≤ n ∧ ‖z - (4 : ℂ) ^ n‖ ≤ Real.exp (-(4 : ℝ) ^ (n ^ 2))} := by
  ext z
  simp only [mem_E, radius_eq, mem_ofPred_eq]

/-- The discs with different indices are disjoint. -/
theorem disjoint_discs {j n : ℕ} (hj : 1 ≤ j) (hn : 1 ≤ n) (hjn : j ≠ n) :
    Disjoint (closedBall ((4 : ℂ) ^ j) (radius j)) (closedBall ((4 : ℂ) ^ n) (radius n)) := by
  refine closedBall_disjoint_closedBall ?_
  rw [dist_eq_norm]
  have h1 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  linarith [four_pow_gap hjn, radius_le hj, radius_le hn]

/-- The discs do not meet the sector. -/
theorem disjoint_sector_disc {n : ℕ} (hn : 1 ≤ n) :
    Disjoint sector (closedBall ((4 : ℂ) ^ n) (radius n)) := by
  rw [Set.disjoint_left]
  intro z hz h
  have h1 := (abs_le.1 ((abs_re_le_norm _).trans (mem_closedBall_iff_norm.1 h))).1
  rw [sub_re, four_pow_re] at h1
  have h2 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  linarith [mem_sector.1 hz, abs_nonneg z.im, radius_le hn]

end RubelBoundedEntire
