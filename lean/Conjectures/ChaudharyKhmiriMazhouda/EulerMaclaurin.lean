import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Euler–Maclaurin summation on a progression of step three

The tail of `∑ (c + 3j)^(-s)` is replaced by the expression `tailTerm c s`, which has two
Bernoulli corrections. The error is bounded by the right side of (9) in the written proof.
-/

namespace ChaudharyKhmiriMazhouda

open Complex Filter Topology

/-- The Euler–Maclaurin expression for the tail that begins at `c`. -/
noncomputable def tailTerm (c : ℝ) (s : ℂ) : ℂ :=
  (c : ℂ) ^ (1 - s) / (3 * (s - 1)) + 1 / 2 * (c : ℂ) ^ (-s) + s / 4 * (c : ℂ) ^ (-s - 1) -
    3 * s * (s + 1) * (s + 2) / 80 * (c : ℂ) ^ (-s - 3)

/-- The bound (9) for one tail. -/
noncomputable def tailBound (c : ℝ) (s : ℂ) : ℝ :=
  27 / 720 * ‖s * (s + 1) * (s + 2) * (s + 3)‖ * (c ^ (-s.re - 3) / (s.re + 3))

lemma tailTerm_eq {c : ℝ} (hc : 0 < c) (s : ℂ) : tailTerm c s = (c : ℂ) ^ (-s) *
    (c / (3 * (s - 1)) + 1 / 2 + s / (4 * c) - 3 * s * (s + 1) * (s + 2) / (80 * c ^ 3)) := by
  have h0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have h1 : (c : ℂ) ^ (1 - s) = c ^ (-s) * c := by
    rw [show 1 - s = -s + 1 by ring, cpow_add _ _ h0, cpow_one]
  have h2 : (c : ℂ) ^ (-s - 1) = c ^ (-s) / c := by rw [cpow_sub _ _ h0, cpow_one]
  have h3 : (c : ℂ) ^ (-s - 3) = c ^ (-s) / c ^ 3 := by
    rw [cpow_sub _ _ h0]; congr 1; exact_mod_cast cpow_natCast (c : ℂ) 3
  rw [tailTerm, h1, h2, h3]
  field_simp

lemma hasDerivAt_pow_neg {c x : ℝ} (hu : 0 < c + 3 * x) (s : ℂ) :
    HasDerivAt (fun x : ℝ => ((c + 3 * x : ℝ) : ℂ) ^ (-s))
      (-3 * s * (((c + 3 * x : ℝ) : ℂ) ^ (-s) / ((c + 3 * x : ℝ) : ℂ))) x := by
  have h0 : ((c + 3 * x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have h1 : HasDerivAt (fun x : ℝ => ((c + 3 * x : ℝ) : ℂ)) 3 x := by
    have : HasDerivAt (fun x : ℝ => c + 3 * x) 3 x := by
      simpa using ((hasDerivAt_id x).const_mul 3).const_add c
    exact_mod_cast this.ofReal_comp
  have hsl : ((c + 3 * x : ℝ) : ℂ) ∈ slitPlane := Or.inl (by rwa [ofReal_re])
  have h2 := (hasStrictDerivAt_cpow_const (c := -s) hsl).hasDerivAt.comp x h1
  refine h2.congr_deriv ?_
  rw [cpow_sub _ _ h0, cpow_one]; ring

lemma bernoulli_four_bound {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    |x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30| ≤ 1 / 30 := by
  have h2 : 0 ≤ x * (1 - x) := mul_nonneg h0 (by linarith)
  have h3 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have h4 : x ^ 4 - 2 * x ^ 3 + x ^ 2 = (x * (1 - x)) ^ 2 := by ring
  rw [h4, abs_le]; constructor <;> nlinarith

/-- Euler–Maclaurin summation over one step. -/
lemma one_step {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : -3 < s.re) (hs1 : s ≠ 1) :
    ‖(c : ℂ) ^ (-s) - (tailTerm c s - tailTerm (c + 3) s)‖ ≤
      tailBound c s - tailBound (c + 3) s := by
  set P : ℂ := s * (s + 1) * (s + 2) * (s + 3) with hP
  set f : ℝ → ℂ := fun x => ((c + 3 * x : ℝ) : ℂ) ^ (-s) *
    (((c + 3 * x : ℝ) : ℂ) / (3 * (1 - s)) - (x - 1 / 2)
      - 3 * s * (x ^ 2 - x + 1 / 6) / (2 * ((c + 3 * x : ℝ) : ℂ))
      - 9 * s * (s + 1) * (x ^ 3 - 3 / 2 * x ^ 2 + x / 2) / (6 * ((c + 3 * x : ℝ) : ℂ) ^ 2)
      - 27 * s * (s + 1) * (s + 2) * (x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30) /
        (24 * ((c + 3 * x : ℝ) : ℂ) ^ 3)) with hf
  set f' : ℝ → ℂ := fun x => 81 / 24 * (((x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30 : ℝ)) : ℂ) * P *
    (((c + 3 * x : ℝ) : ℂ) ^ (-s) / ((c + 3 * x : ℝ) : ℂ) ^ 4) with hf'
  have h1s : 1 - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
  have h1s' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (f' x) x := by
    intro x hx
    have hu : 0 < c + 3 * x := by positivity
    have h0 : ((c + 3 * x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    have hU : HasDerivAt (fun x : ℝ => ((c + 3 * x : ℝ) : ℂ)) 3 x := by
      have : HasDerivAt (fun x : ℝ => c + 3 * x) 3 x := by
        simpa using ((hasDerivAt_id x).const_mul 3).const_add c
      exact_mod_cast this.ofReal_comp
    have hX : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
    have b2 := (((hX.fun_pow 2).sub hX).add_const (1 / 6)).const_mul (3 * s)
    have b3 := (((hX.fun_pow 3).sub ((hX.fun_pow 2).const_mul (3 / 2))).add
      (hX.div_const 2)).const_mul (9 * s * (s + 1))
    have b4 := ((((hX.fun_pow 4).sub ((hX.fun_pow 3).const_mul 2)).add
      (hX.fun_pow 2)).sub_const (1 / 30)).const_mul (27 * s * (s + 1) * (s + 2))
    have t2 := b2.fun_div (hU.const_mul 2) (mul_ne_zero two_ne_zero h0)
    have t3 := b3.fun_div ((hU.fun_pow 2).const_mul 6)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 h0))
    have t4 := b4.fun_div ((hU.fun_pow 3).const_mul 24)
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 h0))
    have hall := (hasDerivAt_pow_neg hu s).mul
      ((((hU.div_const (3 * (1 - s))).sub (hX.sub_const (1 / 2))).sub t2).sub t3 |>.sub t4)
    refine hall.congr_deriv ?_
    simp only [hf', hP, Pi.sub_apply, Pi.add_apply]
    have hxc : ((x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30 : ℝ) : ℂ) =
      (x : ℂ) ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30 := by push_cast; ring
    rw [hxc]
    generalize ((c + 3 * x : ℝ) : ℂ) ^ (-s) = E
    generalize ((c + 3 * x : ℝ) : ℂ) = u at h0 ⊢
    field_simp
    push_cast
    ring
  set B : ℝ → ℝ := fun x => 27 / 720 * ‖P‖ *
    ((c ^ (-s.re - 3) - (c + 3 * x) ^ (-s.re - 3)) / (s.re + 3)) with hB
  set B' : ℝ → ℝ := fun x => 81 / 720 * ‖P‖ * (c + 3 * x) ^ (-s.re - 4) with hB'
  have hσ : s.re + 3 ≠ 0 := by linarith
  have hBd : ∀ x : ℝ, 0 ≤ x → HasDerivAt B (B' x) x := by
    intro x hx
    have hu : 0 < c + 3 * x := by positivity
    have h1 : HasDerivAt (fun x : ℝ => c + 3 * x) 3 x := by
      simpa using ((hasDerivAt_id x).const_mul 3).const_add c
    have h2 := h1.rpow_const (p := -s.re - 3) (Or.inl hu.ne')
    have h3 := ((h2.const_sub (c ^ (-s.re - 3))).div_const (s.re + 3)).const_mul (27 / 720 * ‖P‖)
    refine h3.congr_deriv ?_
    rw [hB', show -s.re - 3 - 1 = -s.re - 4 by ring]
    field_simp; ring
  have hbound : ∀ x ∈ Set.Ico (0 : ℝ) 1, ‖f' x‖ ≤ B' x := by
    intro x hx
    have hu : 0 < c + 3 * x := by have := hx.1; positivity
    have e : ‖((c + 3 * x : ℝ) : ℂ) ^ (-s) / ((c + 3 * x : ℝ) : ℂ) ^ 4‖ =
        (c + 3 * x) ^ (-s.re - 4) := by
      rw [norm_div, norm_cpow_eq_rpow_re_of_pos hu, norm_pow, norm_real,
        Real.norm_of_nonneg hu.le, neg_re, Real.rpow_sub hu]
      congr 1; exact_mod_cast (Real.rpow_natCast (c + 3 * x) 4).symm
    have h4 := bernoulli_four_bound hx.1 hx.2.le
    simp only [hf', hB']
    rw [norm_mul, norm_mul, norm_mul, e, norm_real, Real.norm_eq_abs]
    have : ‖(81 / 24 : ℂ)‖ = 81 / 24 := by norm_num
    rw [this]
    calc _ ≤ 81 / 24 * (1 / 30) * ‖P‖ * (c + 3 * x) ^ (-s.re - 4) := by gcongr
      _ = _ := by ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := 1)
    (f := fun x => f x - f 0) (f' := f') (B := B) (B' := B')
    (fun x hx => ((hd x hx.1).sub_const _).continuousAt.continuousWithinAt)
    (fun x hx => ((hd x hx.1).sub_const _).hasDerivWithinAt)
    (by simp [hB])
    (fun x hx => (hBd x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hBd x hx.1).hasDerivWithinAt) hbound (Set.right_mem_Icc.2 zero_le_one)
  have hR : B 1 = tailBound c s - tailBound (c + 3) s := by
    simp only [hB, tailBound, ← hP, mul_one]; ring
  rw [hR] at key
  refine le_trans (le_of_eq ?_) key
  rw [← norm_neg]; congr 1
  rw [tailTerm_eq hc, tailTerm_eq (by positivity : 0 < c + 3)]
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hc3 : ((c + 3 : ℝ) : ℂ) ≠ 0 := by
    have : 0 < c + 3 := by positivity
    exact_mod_cast this.ne'
  simp only [hf, mul_one, mul_zero, add_zero, ofReal_zero, ofReal_one]
  rw [show 1 - s = -(s - 1) by ring]
  generalize ((c : ℝ) : ℂ) ^ (-s) = E
  generalize ((c + 3 : ℝ) : ℂ) ^ (-s) = E'
  generalize hv : ((c + 3 : ℝ) : ℂ) = v at hc3 ⊢
  generalize ((c : ℝ) : ℂ) = u at hc0 ⊢
  field_simp
  ring

lemma tailBound_nonneg {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : -3 < s.re) : 0 ≤ tailBound c s := by
  have : 0 < s.re + 3 := by linarith
  unfold tailBound; positivity

/-- Euler–Maclaurin summation over finitely many steps. -/
lemma many_steps {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : -3 < s.re) (hs1 : s ≠ 1) (n : ℕ) :
    ‖∑ j ∈ Finset.range n, ((c + 3 * j : ℝ) : ℂ) ^ (-s) -
      (tailTerm c s - tailTerm (c + 3 * n) s)‖ ≤ tailBound c s := by
  have h : ‖∑ j ∈ Finset.range n, ((c + 3 * j : ℝ) : ℂ) ^ (-s) -
      (tailTerm c s - tailTerm (c + 3 * n) s)‖ ≤ tailBound c s - tailBound (c + 3 * n) s := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := one_step (c := c + 3 * n) (by positivity) hs hs1
      have e : c + 3 * ((n + 1 : ℕ) : ℝ) = c + 3 * n + 3 := by push_cast; ring
      rw [Finset.sum_range_succ, e]
      refine le_trans (le_of_eq ?_) ((norm_add_le_of_le ih h1).trans (le_of_eq (by ring)))
      congr 1; ring
  linarith [tailBound_nonneg (c := c + 3 * n) (by positivity) hs]

/-- Consecutive powers differ by one order less. -/
lemma pow_diff {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : -1 ≤ z.re) :
    ‖(c : ℂ) ^ (-z) - ((c + 1 : ℝ) : ℂ) ^ (-z)‖ ≤ ‖z‖ * c ^ (-z.re - 1) := by
  have hd : ∀ x ∈ Set.Icc c (c + 1), HasDerivWithinAt (fun x : ℝ => (x : ℂ) ^ (-z))
      (-z * (x : ℂ) ^ (-z - 1)) (Set.Icc c (c + 1)) x := by
    intro x hx
    have hx0 : 0 < x := hc.trans_le hx.1
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
    have hsl : (x : ℂ) ∈ slitPlane := Or.inl (by rwa [ofReal_re])
    have h2 := (hasStrictDerivAt_cpow_const (c := -z) hsl).hasDerivAt.comp x h1
    exact (h2.congr_deriv (by ring)).hasDerivWithinAt
  have h := (convex_Icc c (c + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := ‖z‖ * c ^ (-z.re - 1)) hd (fun x hx => by
      have hx0 : 0 < x := hc.trans_le hx.1
      rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hx0]
      simp only [sub_re, neg_re, one_re]
      gcongr ‖z‖ * ?_
      exact Real.rpow_le_rpow_of_nonpos hc hx.1 (by linarith))
    (Set.right_mem_Icc.2 (by linarith)) (Set.left_mem_Icc.2 (by linarith))
  refine h.trans (le_of_eq ?_)
  rw [show c - (c + 1) = -1 by ring]; simp

lemma tendsto_cpow_neg {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun c : ℝ => (c : ℂ) ^ (-s)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (tendsto_rpow_neg_atTop hs).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with c hc
  rw [norm_cpow_eq_rpow_re_of_pos hc, neg_re]

/-- The difference of the two progressions' tail expressions vanishes at infinity. -/
lemma tendsto_tail_diff {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun c : ℝ => tailTerm c s - tailTerm (c + 1) s) atTop (𝓝 0) := by
  have h1 := tendsto_cpow_neg hs
  have h2 := h1.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)
  have hinv : Tendsto (fun c : ℝ => ((c : ℂ))⁻¹) atTop (𝓝 0) := by
    have := (continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simpa [Function.comp_def] using this
  have hinv2 := hinv.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)
  have hmain : Tendsto (fun c : ℝ => ((c : ℂ) ^ (-(s - 1)) - ((c + 1 : ℝ) : ℂ) ^ (-(s - 1))) /
      (3 * (s - 1))) atTop (𝓝 0) := by
    rw [← zero_div (3 * (s - 1))]
    refine Tendsto.div_const ?_ _
    have h3 : Tendsto (fun c : ℝ => ‖s - 1‖ * c ^ (-s.re)) atTop (𝓝 (‖s - 1‖ * 0)) :=
      (tendsto_rpow_neg_atTop hs).const_mul _
    rw [mul_zero] at h3
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [eventually_gt_atTop 0] with c hc
    have := pow_diff hc (z := s - 1) (by simp; linarith)
    refine this.trans (le_of_eq ?_)
    congr 2; simp
  have hrest : ∀ {g : ℝ → ℝ}, Tendsto g atTop atTop → Tendsto (fun c : ℝ =>
      ((g c : ℝ) : ℂ) ^ (-s) * (1 / 2 + s / 4 * ((g c : ℂ))⁻¹ -
        3 * s * (s + 1) * (s + 2) / 80 * ((g c : ℂ))⁻¹ ^ 3)) atTop (𝓝 0) := by
    intro g hg
    have h5 := hinv.comp hg
    have h6 := (h1.comp hg).mul (((h5.const_mul (s / 4)).const_add (1 / 2)).sub
      ((h5.pow 3).const_mul (3 * s * (s + 1) * (s + 2) / 80)))
    rw [zero_mul] at h6
    exact h6
  have h7 := (hmain.add (hrest tendsto_id)).sub
    (hrest (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id))
  rw [add_zero, sub_zero] at h7
  refine h7.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with c hc
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hc1 : ((c + 1 : ℝ) : ℂ) ≠ 0 := by
    have : 0 < c + 1 := by positivity
    exact_mod_cast this.ne'
  have e1 : (c : ℂ) ^ (-(s - 1)) = c ^ (-s) * c := by
    rw [show -(s - 1) = -s + 1 by ring, cpow_add _ _ hc0, cpow_one]
  have e2 : ((c + 1 : ℝ) : ℂ) ^ (-(s - 1)) = ((c + 1 : ℝ) : ℂ) ^ (-s) * ((c + 1 : ℝ) : ℂ) := by
    rw [show -(s - 1) = -s + 1 by ring, cpow_add _ _ hc1, cpow_one]
  rw [tailTerm_eq hc, tailTerm_eq (by positivity : 0 < c + 1), e1, e2]
  simp only [id]
  generalize ((c : ℝ) : ℂ) ^ (-s) = E
  generalize ((c + 1 : ℝ) : ℂ) ^ (-s) = E'
  generalize ((c + 1 : ℝ) : ℂ) = v at hc1 ⊢
  generalize ((c : ℝ) : ℂ) = u at hc0 ⊢
  simp only [div_eq_mul_inv, mul_inv, inv_pow]
  ring

end ChaudharyKhmiriMazhouda
