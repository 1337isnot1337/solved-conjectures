import Conjectures.BBKQProductMonotonicity.ResidueBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The product `Λ` as a product of sines

For a primitive `d`-th root of unity, `d` odd, the number `lamRoot ζ d` is the product `lam d` of
`max (1, 2 sin (π i / d))` over `1 ≤ i ≤ (d - 1) / 2`. It is at most `√2 exp (0.16156 d)`, and it
has an explicit rational upper bound `lamQ d`.
-/

namespace BBKQProductMonotonicity

open Finset Real

/-- `∏_{i ≤ (d-1)/2} max (1, 2 sin (π i / d))`. -/
noncomputable def lam (d : ℕ) : ℝ := ∏ i ∈ Icc 1 (d / 2), max 1 (2 * sin (π * (i / d)))

theorem prod_range_eq_sq_half {d : ℕ} (hd : Odd d) (f : ℕ → ℝ) (h0 : f 0 = 1)
    (hf : ∀ n ≤ d, f (d - n) = f n) :
    ∏ r ∈ range d, f r = (∏ i ∈ Icc 1 (d / 2), f i) ^ 2 := by
  obtain ⟨h, rfl⟩ := hd
  rw [show (2 * h + 1) / 2 = h by omega, range_eq_Ico,
    ← prod_Ico_consecutive _ (Nat.zero_le (h + 1)) (show h + 1 ≤ 2 * h + 1 by omega),
    prod_eq_prod_Ico_succ_bot (by omega), h0, one_mul, zero_add, Ico_add_one_right_eq_Icc, pow_two]
  congr 1
  refine prod_bij' (fun i _ => 2 * h + 1 - i) (fun i _ => 2 * h + 1 - i) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [mem_Ico] at hi; rw [mem_Icc]; omega
  · intro i hi; rw [mem_Icc] at hi; rw [mem_Ico]; omega
  · intro i hi; rw [mem_Ico] at hi; omega
  · intro i hi; rw [mem_Icc] at hi; omega
  · intro i hi
    rw [mem_Ico] at hi
    exact (hf i (by omega)).symm

theorem norm_one_sub_exp (x : ℝ) (hx : 0 ≤ sin x) :
    ‖1 - Complex.exp (2 * x * Complex.I)‖ = 2 * sin x := by
  have h : 1 - Complex.exp (2 * x * Complex.I) =
      Complex.exp (x * Complex.I) * (-(2 * Complex.I) * (sin x : ℝ)) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : Complex.exp (2 * x * Complex.I) =
        Complex.exp (x * Complex.I) * Complex.exp (x * Complex.I) := by
      rw [← Complex.exp_add]; ring_nf
    have h2 : Complex.exp (x * Complex.I) * Complex.exp (-x * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    linear_combination (-1 : ℂ) * h1 - h2 + (Complex.exp (x * Complex.I) *
      Complex.exp (-x * Complex.I) - Complex.exp (x * Complex.I) * Complex.exp (x * Complex.I)) *
      Complex.I_sq
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_neg, norm_mul,
    Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hx]
  norm_num

theorem lamAll_standard {d : ℕ} (hd : Odd d) :
    lamAll (Complex.exp (2 * π * Complex.I / d)) d = lam d ^ 2 := by
  have hd0 : d ≠ 0 := hd.pos.ne'
  have hζ := Complex.isPrimitiveRoot_exp d hd0
  set ζ := Complex.exp (2 * π * Complex.I / d) with hζdef
  rw [lamAll, prod_range_eq_sq_half hd (fun r => max 1 (chord ζ d r)) (by simp [chord])
    fun n hn => by rw [chord_symm hζ hd0 hn], lam]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [mem_Icc] at hi
  have hi' : ¬ d ∣ i := fun h => by
    have := Nat.le_of_dvd (by omega) h
    omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd.pos
  rw [chord, ite_eq_right hi']
  congr 1
  rw [← norm_one_sub_exp]
  · congr 2
    rw [hζdef, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  · refine sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    refine mul_le_of_le_one_right pi_pos.le ((div_le_one hdpos).2 ?_)
    exact_mod_cast (show i ≤ d by omega)

theorem lamAll_invariant {d k : ℕ} (hd : 0 < d) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d)
    (hk : k.Coprime d) : lamAll (ζ ^ k) d = lamAll ζ d := by
  have h1 : ∀ r, chord (ζ ^ k) d r = chord ζ d (k * r % d) := fun r => by
    rw [chord_mod hζ]
    simp only [chord, ← pow_mul, hk.symm.dvd_mul_left]
  have hinj : Set.InjOn (fun r => k * r % d) (range d : Finset ℕ) := by
    intro r hr t ht h
    rw [mem_coe, mem_range] at hr ht
    have := Nat.ModEq.cancel_left_of_coprime hk.symm h
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt ht] at this
  have himg : (range d).image (fun r => k * r % d) = range d := by
    refine eq_of_subset_of_card_le (fun r hr => ?_) ?_
    · obtain ⟨j, _, rfl⟩ := mem_image.1 hr
      exact mem_range.2 (Nat.mod_lt _ hd)
    · rw [card_image_of_injOn hinj]
  rw [lamAll, lamAll]
  conv_rhs => rw [← himg, prod_image hinj]
  exact prod_congr rfl fun r _ => by rw [h1]

theorem lam_pos (d : ℕ) : 0 < lam d := prod_pos fun _ _ => lt_max_of_lt_left one_pos

/-- `lamRoot ζ d` does not depend on the primitive root `ζ`. -/
theorem lamRoot_eq_lam {d : ℕ} (hd : Odd d) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d) :
    lamRoot ζ d = lam d := by
  have hd0 : d ≠ 0 := hd.pos.ne'
  have : NeZero d := ⟨hd0⟩
  obtain ⟨k, _, hk, rfl⟩ := ((Complex.isPrimitiveRoot_exp d hd0).isPrimitiveRoot_iff).1 hζ
  have h := lamAll_invariant hd.pos (Complex.isPrimitiveRoot_exp d hd0) hk
  rw [lamAll_standard hd, lamAll_eq hζ hd] at h
  exact (pow_left_inj₀ lamRoot_pos.le (lam_pos d).le two_ne_zero).1 h

/-! ### Polynomial bounds for the cosine -/

theorem le_of_hasDerivAt {f g f' g' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x) (h0 : f 0 ≤ g 0) (h : ∀ x, 0 ≤ x → f' x ≤ g' x)
    {x : ℝ} (hx : 0 ≤ x) : f x ≤ g x := by
  have hm : MonotoneOn (fun x => g x - f x) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => ((hg x).sub (hf x)).continuousAt.continuousWithinAt)
      (fun x _ => ((hg x).sub (hf x)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    have hd : deriv (fun x => g x - f x) x = g' x - f' x := ((hg x).sub (hf x)).deriv
    rw [hd]
    exact sub_nonneg.2 (h x (le_of_lt hx))
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only at this
  linarith

/-- The Taylor polynomials of degree `n` of sine and cosine with their derivatives. -/
theorem hasDerivAt_poly (c : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => c * x ^ (n + 1)) (c * ((n + 1 : ℕ) * x ^ n)) x := by
  simpa using (hasDerivAt_pow (n + 1) x).const_mul c

theorem cos_le_four {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have := le_of_hasDerivAt (f := cos) (g := fun x => 1 + -1 / 2 * x ^ (1 + 1) + 1 / 24 * x ^ (3 + 1))
    hasDerivAt_cos (fun x => ((hasDerivAt_poly _ _ _).const_add 1).add (hasDerivAt_poly _ _ _))
    (by simp) (fun x hx => by
      have := sin_ge_sub_cube hx
      norm_num
      linarith) hx
  norm_num at this
  linarith

theorem sin_le_five {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have := le_of_hasDerivAt (f := sin)
    (g := fun x => 1 * x ^ (0 + 1) + -1 / 6 * x ^ (2 + 1) + 1 / 120 * x ^ (4 + 1))
    hasDerivAt_sin (fun x => ((hasDerivAt_poly _ _ _).add (hasDerivAt_poly _ _ _)).add
      (hasDerivAt_poly _ _ _)) (by simp) (fun x hx => by
      have := cos_le_four hx
      norm_num
      linarith) hx
  norm_num at this
  linarith

theorem six_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have := le_of_hasDerivAt (g := cos)
    (f := fun x => 1 + -1 / 2 * x ^ (1 + 1) + 1 / 24 * x ^ (3 + 1) + -1 / 720 * x ^ (5 + 1))
    (fun x => (((hasDerivAt_poly _ _ _).const_add 1).add (hasDerivAt_poly _ _ _)).add
      (hasDerivAt_poly _ _ _)) hasDerivAt_cos (by simp) (fun x hx => by
      have := sin_le_five hx
      norm_num
      linarith) hx
  norm_num at this
  linarith

theorem seven_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  have := le_of_hasDerivAt (g := sin)
    (f := fun x => 1 * x ^ (0 + 1) + -1 / 6 * x ^ (2 + 1) + 1 / 120 * x ^ (4 + 1) +
      -1 / 5040 * x ^ (6 + 1))
    (fun x => (((hasDerivAt_poly _ _ _).add (hasDerivAt_poly _ _ _)).add
      (hasDerivAt_poly _ _ _)).add (hasDerivAt_poly _ _ _)) hasDerivAt_sin (by simp)
    (fun x hx => by
      have := six_le_cos hx
      norm_num
      linarith) hx
  norm_num at this
  linarith

theorem cos_le_eight {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have := le_of_hasDerivAt (f := cos)
    (g := fun x => 1 + -1 / 2 * x ^ (1 + 1) + 1 / 24 * x ^ (3 + 1) + -1 / 720 * x ^ (5 + 1) +
      1 / 40320 * x ^ (7 + 1)) hasDerivAt_cos
    (fun x => ((((hasDerivAt_poly _ _ _).const_add 1).add (hasDerivAt_poly _ _ _)).add
      (hasDerivAt_poly _ _ _)).add (hasDerivAt_poly _ _ _)) (by simp) (fun x hx => by
      have := seven_le_sin hx
      norm_num
      linarith) hx
  norm_num at this
  linarith

/-- A rational upper bound for `2 sin (π t)`, `0 ≤ t ≤ 1/2`. -/
def sinQ (t : ℚ) : ℚ :=
  let y := 314159 / 100000 * (1 / 2 - t)
  2 * (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320)

theorem two_sin_le {t : ℚ} (h1 : t ≤ 1 / 2) (h0 : 0 ≤ t) : 2 * sin (π * t) ≤ sinQ t := by
  have h1' : (t : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 h1
    push_cast at this
    exact this
  have h0' : (0 : ℝ) ≤ t := by exact_mod_cast h0
  have hp : (314159 / 100000 : ℝ) ≤ π := by
    have := pi_gt_d6
    linarith
  set y : ℝ := 314159 / 100000 * (1 / 2 - t) with hy
  have hy0 : 0 ≤ y := by
    rw [hy]
    exact mul_nonneg (by norm_num) (by linarith)
  have h2 : sin (π * t) ≤ cos y := by
    rw [← cos_pi_div_two_sub, show π / 2 - π * t = π * (1 / 2 - t) by ring]
    have h3 : y ≤ π * (1 / 2 - t) := mul_le_mul_of_nonneg_right hp (by linarith)
    refine cos_le_cos_of_nonneg_of_le_pi hy0 ?_ h3
    nlinarith [pi_pos]
  have h3 := cos_le_eight hy0
  have h4 : ((sinQ t : ℚ) : ℝ) =
      2 * (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320) := by
    rw [hy, sinQ]
    push_cast
    rfl
  rw [h4]
  linarith

/-- A rational upper bound for `lam d`. -/
def lamQ (d : ℕ) : ℚ := ∏ i ∈ Icc 1 (d / 2), max 1 (sinQ (i / d))

theorem lam_le_lamQ {d : ℕ} (hd : Odd d) : lam d ≤ lamQ d := by
  rw [lam, lamQ]
  push_cast
  refine prod_le_prod₀ (fun i _ => zero_le_one.trans (le_max_left _ _)) fun i hi => ?_
  rw [mem_Icc] at hi
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd.pos
  have h := two_sin_le (t := (i : ℚ) / d) (by
    rw [div_le_div_iff₀ hd' two_pos]
    exact_mod_cast (show i * 2 ≤ 1 * d by omega)) (by positivity)
  push_cast at h
  exact max_le_max le_rfl h

/-! ### The integral of `log (2 sin (π x))` over `[1/6, 1/2]` -/

/-- `log (2 sin (π x))`. -/
noncomputable def logSin (x : ℝ) : ℝ := log (2 * sin (π * x))

theorem sin_pos_of {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < sin (π * x) :=
  sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])

theorem continuousOn_logSin : ContinuousOn logSin (Set.Ioo 0 1) := by
  intro x hx
  have := sin_pos_of hx.1 hx.2
  exact (ContinuousAt.log (by fun_prop) (by positivity)).continuousWithinAt

theorem intervalIntegrable_logSin {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1) :
    IntervalIntegrable logSin MeasureTheory.volume p q :=
  (continuousOn_logSin.mono (by
    rw [Set.uIcc_of_le hpq]
    exact Set.Icc_subset_Ioo hp hq)).intervalIntegrable

/-- The midpoint rule gives an upper bound, since `log sin` is concave. -/
theorem integral_logSin_le {m δ : ℝ} (hδ : 0 ≤ δ) (h0 : 0 < m - δ) (h1 : m + δ < 1) :
    ∫ x in (m - δ)..(m + δ), logSin x ≤ 2 * δ * logSin m := by
  have hint := intervalIntegrable_logSin h0 (show m - δ ≤ m + δ by linarith) h1
  have h2 : ∫ x in (m - δ)..(m + δ), logSin (2 * m - x) = ∫ x in (m - δ)..(m + δ), logSin x := by
    rw [intervalIntegral.integral_comp_sub_left]
    congr 1 <;> ring
  have hint2 : IntervalIntegrable (fun x => logSin (2 * m - x)) MeasureTheory.volume
      (m - δ) (m + δ) := by
    have := (hint.comp_sub_left (2 * m)).symm
    convert this using 1 <;> ring
  have h3 : ∫ x in (m - δ)..(m + δ), (logSin x + logSin (2 * m - x)) ≤
      ∫ _ in (m - δ)..(m + δ), 2 * logSin m := by
    refine intervalIntegral.integral_mono_on (by linarith) (hint.add hint2)
      intervalIntegrable_const fun x hx => ?_
    have hx1 := sin_pos_of (show 0 < x by linarith [hx.1]) (show x < 1 by linarith [hx.2])
    have hx2 := sin_pos_of (show 0 < 2 * m - x by linarith [hx.2])
      (show 2 * m - x < 1 by linarith [hx.1])
    have hm := sin_pos_of (show 0 < m by linarith) (show m < 1 by linarith)
    rw [logSin, logSin, logSin, ← log_mul (by positivity) (by positivity), two_mul (log _),
      ← log_mul (by positivity) (by positivity)]
    refine log_le_log (by positivity) ?_
    have e1 : sin (π * x) = sin (π * m) * cos (π * (x - m)) + cos (π * m) * sin (π * (x - m)) := by
      rw [← sin_add]; ring_nf
    have e2 : sin (π * (2 * m - x)) =
        sin (π * m) * cos (π * (x - m)) - cos (π * m) * sin (π * (x - m)) := by
      rw [← sin_sub]; ring_nf
    rw [e1, e2]
    have h4 := sin_sq_add_cos_sq (π * (x - m))
    have h5 := sin_sq_add_cos_sq (π * m)
    nlinarith [sq_nonneg (sin (π * (x - m)))]
  rw [intervalIntegral.integral_add hint hint2, h2, intervalIntegral.integral_const] at h3
  simp only [smul_eq_mul] at h3
  linarith

/-- The midpoints of the `36` cells of `[1/6, 1/2]`. -/
def mid (i : ℕ) : ℚ := 1 / 6 + (2 * i + 1) / 216

theorem mid_check : ∏ i ∈ range 36, sinQ (mid i) ≤ 37800000 := by decide +kernel

theorem exp_check : (37800000 : ℝ) ≤ exp (108 * 0.16156) := by
  have h1 : exp (108 * 0.16156) = exp 1 ^ 17 * exp 0.44848 := by
    rw [← exp_nat_mul, ← exp_add]
    norm_num
  have h2 := exp_one_gt_d9
  have h3 : (1 + 0.44848 + 0.44848 ^ 2 / 2 + 0.44848 ^ 3 / 6 + 0.44848 ^ 4 / 24 : ℝ) ≤ exp 0.44848 := by
    have := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.44848 by norm_num) 5
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at this
    norm_num at this ⊢
    linarith
  have h4 : (2.7182818283 : ℝ) ^ 17 ≤ exp 1 ^ 17 := pow_le_pow_left₀ (by norm_num) h2.le _
  rw [h1]
  refine le_trans ?_ (mul_le_mul h4 h3 (by norm_num) (by positivity))
  norm_num

theorem integral_logSin_bound : ∫ x in (1 / 6 : ℝ)..(1 / 2), logSin x ≤ 0.16156 := by
  have h1 : ∑ i ∈ range 36, ∫ x in (1 / 6 + (i : ℕ) / 108 : ℝ)..(1 / 6 + (i + 1 : ℕ) / 108),
      logSin x = ∫ x in (1 / 6 : ℝ)..(1 / 2), logSin x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => (1 / 6 + i / 108 : ℝ))]
    · norm_num
    · intro k hk
      have hk' : ((k : ℝ)) + 1 ≤ 36 := by exact_mod_cast hk
      refine intervalIntegrable_logSin (by positivity) ?_ ?_
      · push_cast; linarith
      · push_cast; linarith
  have hpos : ∀ i ∈ range 36, 0 < 2 * sin (π * mid i) := fun i hi => by
    have hi' : ((i : ℝ)) + 1 ≤ 36 := by exact_mod_cast mem_range.1 hi
    have := sin_pos_of (x := (mid i : ℝ)) (by rw [mid]; push_cast; positivity)
      (by rw [mid]; push_cast; linarith)
    positivity
  have h2 : ∀ i ∈ range 36, ∫ x in (1 / 6 + (i : ℕ) / 108 : ℝ)..(1 / 6 + (i + 1 : ℕ) / 108),
      logSin x ≤ 1 / 108 * log (2 * sin (π * mid i)) := fun i hi => by
    have hi' : ((i : ℝ)) + 1 ≤ 36 := by exact_mod_cast mem_range.1 hi
    have := integral_logSin_le (m := (mid i : ℝ)) (δ := 1 / 216) (by norm_num)
      (by rw [mid]; push_cast; ring_nf; positivity) (by rw [mid]; push_cast; linarith)
    rw [logSin] at this
    convert this using 2
    · rw [mid]; push_cast; ring
    · rw [mid]; push_cast; ring
    · norm_num
  rw [← h1]
  refine (sum_le_sum h2).trans ?_
  rw [← mul_sum, ← log_prod fun i hi => (hpos i hi).ne']
  have h3 : ∏ i ∈ range 36, 2 * sin (π * mid i) ≤ exp (108 * 0.16156) := by
    refine le_trans ?_ exp_check
    have h4 : ((∏ i ∈ range 36, sinQ (mid i) : ℚ) : ℝ) ≤ (37800000 : ℚ) := by
      exact_mod_cast mid_check
    push_cast at h4
    refine le_trans (prod_le_prod₀ (fun i hi => (hpos i hi).le) fun i hi => two_sin_le ?_ ?_) h4
    · have hi' : ((i : ℚ)) + 1 ≤ 36 := by exact_mod_cast mem_range.1 hi
      rw [mid]; linarith
    · rw [mid]; positivity
  have h5 := log_le_log (prod_pos hpos) h3
  rw [log_exp] at h5
  linarith

/-- **The bound for `Λ`** in Lemma 8.1: `Λ ≤ 2 exp (ϑ d)` with `ϑ = 2 · 0.16156`. -/
theorem lam_le {d : ℕ} (hd : Odd d) (h3 : 3 ≤ d) : lam d ≤ √2 * exp (0.16156 * d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.pos
  obtain ⟨h, rfl⟩ := hd
  set d := 2 * h + 1 with hddef
  have hdh : (d : ℝ) = 2 * h + 1 := by rw [hddef]; push_cast; ring
  have hh : d / 2 = h := by omega
  -- the first index with `i / d ≥ 1 / 6`
  set l := (d + 5) / 6 with hl
  have hl1 : 1 ≤ l := by omega
  have hlh : l ≤ h := by omega
  have hl6 : d ≤ 6 * l := by omega
  have hlt : 6 * (l - 1) < d := by omega
  have hmono : ∀ x y : ℝ, 1 / 6 ≤ x → x ≤ y → y ≤ 1 / 2 → logSin x ≤ logSin y := by
    intro x y hx hxy hy
    have h1 := sin_pos_of (show 0 < x by linarith) (show x < 1 by linarith)
    refine log_le_log (by positivity) (mul_le_mul_of_nonneg_left ?_ two_pos.le)
    refine sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_ <;> nlinarith [pi_pos]
  have hlog6 : logSin (1 / 6) = 0 := by
    rw [logSin, show π * (1 / 6) = π / 6 by ring, sin_pi_div_six]
    norm_num
  have hge : ∀ i, l ≤ i → (1 / 6 : ℝ) ≤ i / d := fun i hi => by
    rw [div_le_div_iff₀ (by norm_num) hd0]
    exact_mod_cast (show 1 * d ≤ i * 6 by omega)
  have hle : ∀ i, i ≤ h → (i : ℝ) / d ≤ 1 / 2 := fun i hi => by
    rw [div_le_div_iff₀ hd0 (by norm_num)]
    exact_mod_cast (show i * 2 ≤ 1 * d by omega)
  have hlam : lam d = exp (∑ i ∈ Ico l (h + 1), logSin (i / d)) := by
    rw [exp_sum, lam, hh, ← Ico_add_one_right_eq_Icc, ← prod_Ico_consecutive _ hl1
      (show l ≤ h + 1 by omega), prod_eq_one, one_mul]
    · refine prod_congr rfl fun i hi => ?_
      rw [mem_Ico] at hi
      have h1 := hmono (1 / 6) (i / d) le_rfl (hge i hi.1) (hle i (by omega))
      rw [hlog6] at h1
      have h2 := sin_pos_of (show (0 : ℝ) < i / d by linarith [hge i hi.1])
        (show (i : ℝ) / d < 1 by linarith [hle i (by omega)])
      rw [logSin] at h1 ⊢
      rw [exp_log (by positivity), max_eq_right]
      exact (log_nonneg_iff (by positivity)).1 h1
    · intro i hi
      rw [mem_Ico] at hi
      refine max_eq_left ?_
      have h1 : (i : ℝ) / d ≤ 1 / 6 := by
        rw [div_le_div_iff₀ hd0 (by norm_num)]
        exact_mod_cast (show i * 6 ≤ 1 * d by omega)
      have h2 : sin (π * (i / d)) ≤ sin (π / 6) := by
        refine sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
        · have : 0 ≤ π * ((i : ℝ) / d) := by positivity
          linarith [pi_pos]
        · linarith [pi_pos]
        · nlinarith [pi_pos]
      rw [sin_pi_div_six] at h2
      linarith
  -- all terms but the last are bounded by integrals over adjacent intervals
  have hcell : ∀ p q : ℝ, 1 / 6 ≤ p → p ≤ q → q ≤ 1 / 2 →
      (q - p) * logSin p ≤ ∫ x in p..q, logSin x := by
    intro p q hp hpq hq
    have h1 : ∫ _ in p..q, logSin p = (q - p) * logSin p := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← h1]
    exact intervalIntegral.integral_mono_on hpq intervalIntegrable_const
      (intervalIntegrable_logSin (by linarith) hpq (by linarith)) fun x hx =>
        hmono p x hp hx.1 (hx.2.trans hq)
  have hsum : ∑ i ∈ Ico l h, logSin (i / d) ≤ d * ∫ x in ((l : ℝ) / d)..((h : ℝ) / d), logSin x := by
    have h1 : ∑ i ∈ Ico l h, ∫ x in ((i : ℕ) / d : ℝ)..((i + 1 : ℕ) / d), logSin x =
        ∫ x in ((l : ℝ) / d)..((h : ℝ) / d), logSin x := by
      refine intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun i : ℕ => (i / d : ℝ))
        hlh fun k hk => ?_
      refine intervalIntegrable_logSin (by linarith [hge k hk.1]) ?_ ?_
      · push_cast
        exact div_le_div_of_nonneg_right (by linarith) hd0.le
      · linarith [hle (k + 1) hk.2]
    rw [← h1, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mem_Ico] at hi
    have h2 := hcell (i / d) ((i + 1 : ℕ) / d) (hge i hi.1)
      (div_le_div_of_nonneg_right (by push_cast; linarith) hd0.le) (hle (i + 1) hi.2)
    have h3 : (((i + 1 : ℕ) : ℝ) / d - i / d) = 1 / d := by push_cast; ring
    rw [h3] at h2
    calc logSin (i / d) = d * (1 / d * logSin (i / d)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hd0.le
  have hlast := hcell (h / d) (1 / 2) (hge h hlh) (hle h le_rfl) le_rfl
  have hfirst : 0 ≤ ∫ x in (1 / 6 : ℝ)..((l : ℝ) / d), logSin x := by
    have := hcell (1 / 6) (l / d) le_rfl (hge l le_rfl) (hle l hlh)
    rwa [hlog6, mul_zero] at this
  have hhalf : logSin (h / d) ≤ log 2 := by
    refine (hmono _ (1 / 2) (hge h hlh) (hle h le_rfl) le_rfl).trans (le_of_eq ?_)
    rw [logSin, show π * (1 / 2) = π / 2 by ring, sin_pi_div_two, mul_one]
  have hint : ∀ p q : ℝ, 1 / 6 ≤ p → p ≤ q → q ≤ 1 / 2 →
      IntervalIntegrable logSin MeasureTheory.volume p q := fun p q h1 h2 h3 =>
    intervalIntegrable_logSin (by linarith) h2 (by linarith)
  have hl2 : (l : ℝ) / d ≤ h / d := div_le_div_of_nonneg_right (by exact_mod_cast hlh) hd0.le
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint (1 / 6) (l / d) le_rfl (hge l le_rfl) (hle l hlh))
    (hint (l / d) (h / d) (hge l le_rfl) hl2 (hle h le_rfl))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hint (1 / 6) (h / d) le_rfl (hge h hlh) (hle h le_rfl))
    (hint (h / d) (1 / 2) (hge h hlh) (hle h le_rfl) le_rfl)
  have hfin := integral_logSin_bound
  have hwidth : (1 / 2 - (h : ℝ) / d) = 1 / (2 * d) := by
    rw [hdh]
    have : (2 * (h : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  rw [hwidth] at hlast
  have hlast' : logSin (h / d) / 2 ≤ d * ∫ x in ((h : ℝ) / d)..(1 / 2), logSin x := by
    calc logSin (h / d) / 2 = d * (1 / (2 * d) * logSin (h / d)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlast hd0.le
  have hsqrt : √2 = exp (log 2 / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos two_pos]
    congr 1
    ring
  rw [hlam, hsqrt, ← exp_add, sum_Ico_succ_top hlh]
  refine exp_le_exp.2 ?_
  have h7 : (d : ℝ) * ∫ x in ((l : ℝ) / d)..((h : ℝ) / d), logSin x ≤
      d * (0.16156 - ∫ x in ((h : ℝ) / d)..(1 / 2), logSin x) :=
    mul_le_mul_of_nonneg_left (by linarith) hd0.le
  linarith

end BBKQProductMonotonicity
