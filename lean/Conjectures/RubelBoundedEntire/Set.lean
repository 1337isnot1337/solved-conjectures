import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The closed set in the solution of Rubel's problem, and the two separate functions

`E` is the sector `|arg (-z)| ≤ π / 4` together with the discs of radius `exp (-(4 ^ n) ^ n)`
around `4 ^ n`, `n ≥ 1`. This file proves that `E` is closed, that `exp (-z ^ 2)` is bounded on `E`
and that `cosh √z` is bounded away from `0` off `E`. Both functions are entire and transcendental.
-/

open Complex Metric Set

namespace RubelBoundedEntire

/-- The closed sector of opening `π / 2` around the negative half-line. -/
def sector : Set ℂ := {0} ∪ {z | |arg (-z)| ≤ Real.pi / 4}

/-- The radius `δ_n = exp (-x_n ^ n)` with `x_n = 4 ^ n`. -/
noncomputable def radius (n : ℕ) : ℝ := Real.exp (-((4 : ℝ) ^ n) ^ n)

/-- The set `E`: the closed sector and the discs around `4 ^ n` with radius `radius n`, `n ≥ 1`. -/
def E : Set ℂ := sector ∪ ⋃ (n : ℕ) (_ : 1 ≤ n), closedBall ((4 : ℂ) ^ n) (radius n)

/-- A transcendental entire function: entire and not given by a polynomial. -/
def TranscendentalEntire (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ¬ ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z

/-- `f` is bounded on the set `A`. -/
def BoundedOn (f : ℂ → ℂ) (A : Set ℂ) : Prop := ∃ C : ℝ, ∀ z ∈ A, ‖f z‖ ≤ C

/-- `f` is bounded away from `0` on the set `A`. -/
def BoundedAwayFromZeroOn (f : ℂ → ℂ) (A : Set ℂ) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ z ∈ A, c ≤ ‖f z‖

lemma abs_arg_le_pi_div_four_iff (w : ℂ) : |arg w| ≤ Real.pi / 4 ↔ |w.im| ≤ w.re := by
  have hpi := Real.pi_pos
  rcases eq_or_ne w 0 with rfl | hw
  · simp; positivity
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hre : w.re = ‖w‖ * Real.cos |arg w| := by
    rw [Real.cos_abs]; exact (norm_mul_cos_arg w).symm
  have him : |w.im| = ‖w‖ * Real.sin |arg w| := by
    rw [← norm_mul_sin_arg w, abs_mul, abs_of_pos hn,
      Real.abs_sin_eq_sin_abs_of_abs_le_pi (abs_arg_le_pi w)]
  have h0 : 0 ≤ |arg w| := abs_nonneg _
  have hs : Real.sin |arg w| = Real.cos (Real.pi / 2 - |arg w|) := (Real.cos_pi_div_two_sub _).symm
  rw [him, hre, mul_le_mul_iff_of_pos_left hn, hs]
  constructor
  · intro h
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith)
  · intro h
    by_contra hc
    have hle : |arg w| ≤ Real.pi / 2 := by
      by_contra h2
      have a := Real.cos_neg_of_pi_div_two_lt_of_lt (not_le.1 h2)
        (by linarith [abs_arg_le_pi w])
      rw [← hs] at h
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi h0 (abs_arg_le_pi w)]
    exact absurd (Real.cos_lt_cos_of_nonneg_of_le_pi (x := Real.pi / 2 - |arg w|) (y := |arg w|)
      (by linarith) (by linarith) (by linarith)) (not_lt.2 h)

lemma mem_sector {z : ℂ} : z ∈ sector ↔ |z.im| ≤ -z.re := by
  have : z ∈ sector ↔ z = 0 ∨ |arg (-z)| ≤ Real.pi / 4 := Iff.rfl
  rw [this, abs_arg_le_pi_div_four_iff, neg_im, abs_neg, neg_re, or_iff_right_of_imp]
  rintro rfl
  simp

lemma mem_E {z : ℂ} :
    z ∈ E ↔ |z.im| ≤ -z.re ∨ ∃ n : ℕ, 1 ≤ n ∧ ‖z - (4 : ℂ) ^ n‖ ≤ radius n := by
  simp only [E, mem_union, mem_sector, mem_iUnion, mem_closedBall_iff_norm, exists_prop]

lemma radius_le {n : ℕ} (hn : 1 ≤ n) : radius n ≤ 1 / 50 := by
  have h1 : (4 : ℝ) ≤ ((4 : ℝ) ^ n) ^ n := by
    rw [← pow_mul]
    exact le_self_pow₀ (by norm_num) (by positivity)
  have h2 : (50 : ℝ) ≤ Real.exp 4 := by
    have h := Real.exp_one_gt_d9
    have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (50 : ℝ) ≤ 2.7 ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  calc radius n ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
    _ = 1 / Real.exp 4 := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / 50 := one_div_le_one_div_of_le (by norm_num) h2

theorem isClosed_E : IsClosed E := by
  have hs : IsClosed sector := by
    have : sector = {z : ℂ | |z.im| ≤ -z.re} := by ext z; exact mem_sector
    rw [this]
    exact isClosed_le continuous_im.abs continuous_re.neg
  refine hs.union (LocallyFinite.isClosed_iUnion ?_ fun n => ?_)
  · intro x
    refine ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_ge (‖x‖ + 2)
    refine (finite_lt_nat m).subset ?_
    rintro n ⟨z, hz, hzx⟩
    simp only [mem_iUnion, mem_closedBall_iff_norm, exists_prop] at hz
    rw [mem_ball_iff_norm] at hzx
    have h1 := radius_le hz.1
    have h2 : ‖(4 : ℂ) ^ n‖ = 4 ^ n := by simp
    have h3 : (n : ℝ) < 4 ^ n := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 4)
    have h4 : ‖(4 : ℂ) ^ n‖ ≤ ‖z - 4 ^ n‖ + ‖z - x‖ + ‖x‖ := by
      calc ‖(4 : ℂ) ^ n‖ = ‖-(z - 4 ^ n) + (z - x) + x‖ := by congr 1; ring
        _ ≤ ‖-(z - 4 ^ n)‖ + ‖z - x‖ + ‖x‖ := norm_add₃_le
        _ = _ := by rw [norm_neg]
    have : (n : ℝ) < m := by linarith [hz.2]
    exact_mod_cast this
  · exact isClosed_iUnion_of_finite fun _ => isClosed_closedBall

/-! ### A transcendental entire function bounded on `E` -/

theorem transcendental_exp_neg_sq : TranscendentalEntire fun z => exp (-z ^ 2) := by
  refine ⟨by fun_prop, ?_⟩
  rintro ⟨p, hp⟩
  have hd : p.degree = 0 := by
    by_contra hd
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p hd
    exact exp_ne_zero _ ((hp z).trans hz)
  rw [Polynomial.eq_C_of_degree_eq_zero hd] at hp
  have h1 := hp 1
  have h0 := hp 0
  rw [Polynomial.eval_C] at h1 h0
  have h := congrArg norm (h1.trans h0.symm)
  simp [norm_exp] at h

theorem bounded_exp_neg_sq : BoundedOn (fun z => exp (-z ^ 2)) E := by
  refine ⟨1, fun z hz => ?_⟩
  rw [norm_exp, Real.exp_le_one_iff]
  have hre : (-z ^ 2).re = z.im ^ 2 - z.re ^ 2 := by simp [pow_two]
  rw [hre, sub_nonpos, sq_le_sq]
  rcases mem_E.1 hz with h | ⟨n, hn, h⟩
  · exact h.trans (neg_le_abs _)
  · have h1 := radius_le hn
    have hx : (4 : ℂ) ^ n = ((4 ^ n : ℝ) : ℂ) := by push_cast; rfl
    have h2 := (abs_im_le_norm (z - 4 ^ n)).trans h
    have h3 := (abs_re_le_norm (z - 4 ^ n)).trans h
    rw [hx, sub_im, ofReal_im, sub_zero] at h2
    rw [hx, sub_re, ofReal_re] at h3
    have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    have := (abs_le.1 h3).1
    exact le_trans (by linarith) (le_abs_self z.re)

/-! ### A transcendental entire function bounded away from zero off `E` -/

/-- The entire function `cosh √z`. -/
noncomputable def coshSqrt (z : ℂ) : ℂ := cosh (z ^ (1 / 2 : ℂ))

lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [← cpow_nat_mul]; norm_num

lemma coshSqrt_eq {z w : ℂ} (h : w ^ 2 = z) : coshSqrt z = cosh w := by
  have h2 := (cpow_half_sq z).trans h.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
  · rw [coshSqrt, h3]
  · rw [coshSqrt, h3, cosh_neg]

lemma differentiable_coshSqrt : Differentiable ℂ coshSqrt := by
  have h0 : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ coshSqrt z := by
    intro z hz
    by_cases hs : z ∈ slitPlane
    · exact (Complex.differentiable_cosh _).comp z
        (DifferentiableAt.cpow_const differentiableAt_fun_id hs)
    · have hs' : -z ∈ slitPlane := by
        rw [mem_slitPlane_iff] at hs ⊢
        push Not at hs
        left
        rw [neg_re, neg_pos]
        refine lt_of_le_of_ne hs.1 fun h => hz (Complex.ext h hs.2)
      have he : coshSqrt = fun z => cosh (I * (-z) ^ (1 / 2 : ℂ)) := by
        funext y
        refine coshSqrt_eq ?_
        rw [mul_pow, cpow_half_sq, I_sq]; ring
      rw [he]
      exact (Complex.differentiable_cosh _).comp z
        ((DifferentiableAt.cpow_const differentiableAt_fun_id.neg hs').const_mul I)
  have hc : ContinuousAt coshSqrt 0 := by
    refine continuous_cosh.continuousAt.comp ?_
    exact continuousAt_cpow_const_of_re_pos (by simp) (by norm_num)
  rw [← differentiableOn_univ,
    ← differentiableOn_compl_singleton_and_continuousAt_iff (c := 0) Filter.univ_mem]
  exact ⟨fun z hz => (h0 z hz.2).differentiableWithinAt, hc⟩

theorem transcendental_coshSqrt : TranscendentalEntire coshSqrt := by
  refine ⟨differentiable_coshSqrt, ?_⟩
  rintro ⟨p, hp⟩
  have hroot : ∀ k : ℕ, p.IsRoot (-((k * Real.pi + Real.pi / 2 : ℝ) : ℂ) ^ 2) := by
    intro k
    rw [Polynomial.IsRoot, ← hp,
      coshSqrt_eq (w := ((k * Real.pi + Real.pi / 2 : ℝ) : ℂ) * I) (by rw [mul_pow, I_sq]; ring),
      cosh_mul_I, ← ofReal_cos, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]
    simp
  have hinj : Function.Injective fun k : ℕ => (-((k * Real.pi + Real.pi / 2 : ℝ) : ℂ) ^ 2) := by
    intro a b hab
    have h1 : ((a * Real.pi + Real.pi / 2 : ℝ) : ℂ) ^ 2 = ((b * Real.pi + Real.pi / 2 : ℝ) : ℂ) ^ 2 :=
      neg_injective hab
    have h2 : (a * Real.pi + Real.pi / 2) ^ 2 = (b * Real.pi + Real.pi / 2) ^ 2 := by
      exact_mod_cast h1
    have hpi := Real.pi_pos
    have h3 := (sq_eq_sq₀ (by positivity) (by positivity)).1 h2
    have h4 : (a : ℝ) = b := mul_right_cancel₀ hpi.ne' (by linarith)
    exact_mod_cast h4
  have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p
    ((infinite_range_of_injective hinj).mono (by rintro _ ⟨k, rfl⟩; exact hroot k))
  have := hp 0
  rw [coshSqrt_eq (w := 0) (by simp), hp0] at this
  simp at this

lemma normSq_cosh (w : ℂ) : normSq (cosh w) = Real.sinh w.re ^ 2 + Real.cos w.im ^ 2 := by
  have h : cosh w = (Real.cosh w.re * Real.cos w.im : ℝ) + (Real.sinh w.re * Real.sin w.im : ℝ) * I
      := by
    conv_lhs => rw [← re_add_im w]
    rw [cosh_add, cosh_mul_I, sinh_mul_I]
    push_cast; ring
  rw [h, normSq_add_mul_I]
  nlinarith [Real.cosh_sq w.re, Real.sin_sq_add_cos_sq w.im]

theorem awayFromZero_coshSqrt : BoundedAwayFromZeroOn coshSqrt Eᶜ := by
  refine ⟨1 / 5, by norm_num, fun z hz => ?_⟩
  have hS : ¬ |z.im| ≤ -z.re := fun h => hz (mem_E.2 (Or.inl h))
  set w := z ^ (1 / 2 : ℂ) with hw
  have hzw : w ^ 2 = z := cpow_half_sq z
  have hre : z.re = |w.re| ^ 2 - |w.im| ^ 2 := by rw [← hzw]; simp [pow_two]
  have him : |z.im| = 2 * (|w.re| * |w.im|) := by
    rw [← hzw, ← abs_mul, ← abs_two, ← abs_mul]; simp only [pow_two, mul_im]; congr 1; ring
  rw [him, hre] at hS
  have h1 : (1 / 5 : ℝ) ^ 2 ≤ normSq (cosh w) := by
    rw [normSq_cosh, ← Real.cos_abs w.im]
    set a := |w.re| with ha
    set b := |w.im|
    have a0 : 0 ≤ a := abs_nonneg _
    have b0 : 0 ≤ b := abs_nonneg _
    have hsh : a ^ 2 ≤ Real.sinh w.re ^ 2 := by
      have e : Real.sinh w.re ^ 2 = Real.sinh a ^ 2 := by
        rcases abs_choice w.re with e | e <;> rw [ha, e]
        rw [Real.sinh_neg, neg_sq]
      rw [e]
      exact pow_le_pow_left₀ a0 (Real.self_le_sinh_iff.2 a0) 2
    rcases le_or_gt (1 / 5) a with h | h
    · nlinarith [sq_nonneg (Real.cos b)]
    · have hb : b ≤ 1 := by
        by_contra hb
        nlinarith
      have := Real.one_sub_sq_div_two_le_cos (x := b)
      have hc : 1 / 2 ≤ Real.cos b := by nlinarith
      nlinarith [sq_nonneg (Real.sinh w.re)]
  rw [normSq_eq_norm_sq] at h1
  exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).1 h1

end RubelBoundedEntire
