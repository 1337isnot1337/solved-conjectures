import Conjectures.KrooRateSmoothBodies.Homogeneous
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The order `1/n` cannot be improved

The function `|x 0|` on the Euclidean unit sphere is not approximated by sums `h + g` of homogeneous
polynomials of degrees `n` and `n + 1` with an error smaller than `1 / (48 n)`. The written proof
restricts to a great circle and quotes a theorem of S. Bernstein. Here the restriction to the circle
is estimated directly. With `s = n + 1` and the points `θ j = π j / (2 s)` the functional
`∑ j < 4 s, (-1) ^ j * F (θ j) * T (θ j)`, where `F` is the unnormalised Fejér kernel
`|∑ a < s, exp (i a θ)| ^ 2`, vanishes for trigonometric polynomials `T` of degree at most `s`, but
not for `|sin θ|`.
-/

open Finset Complex

namespace KrooRateSmoothBodies

/-- The functions `θ ↦ exp (i k θ)`. -/
noncomputable def expo (k : ℤ) (θ : ℝ) : ℂ := exp ((k * θ : ℝ) * I)

lemma expo_add (k l : ℤ) (θ : ℝ) : expo (k + l) θ = expo k θ * expo l θ := by
  rw [expo, expo, expo, ← exp_add]; congr 1; push_cast; ring

lemma expo_zero (θ : ℝ) : expo 0 θ = 1 := by simp [expo]

/-- Trigonometric polynomials of degree at most `r`. -/
noncomputable def trig (r : ℕ) : Submodule ℂ (ℝ → ℂ) :=
  Submodule.span ℂ {f | ∃ k : ℤ, |k| ≤ r ∧ f = expo k}

lemma expo_mem {k : ℤ} {r : ℕ} (h : |k| ≤ r) : expo k ∈ trig r := Submodule.subset_span ⟨k, h, rfl⟩

lemma trig_mono {r r' : ℕ} (h : r ≤ r') : trig r ≤ trig r' :=
  Submodule.span_mono fun _ ⟨k, hk, e⟩ ↦ ⟨k, hk.trans (by exact_mod_cast h), e⟩

lemma one_mem_trig (r : ℕ) : (1 : ℝ → ℂ) ∈ trig r := by
  have : (1 : ℝ → ℂ) = expo 0 := funext fun θ ↦ (expo_zero θ).symm
  rw [this]; exact expo_mem (by simp)

lemma mul_mem_trig {r r' : ℕ} {f g : ℝ → ℂ} (hf : f ∈ trig r) (hg : g ∈ trig r') :
    f * g ∈ trig (r + r') := by
  have h : trig r * trig r' ≤ trig (r + r') := by
    rw [trig, trig, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, hk, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩
    have : expo k * expo l = expo (k + l) := funext fun θ ↦ (expo_add k l θ).symm
    change expo k * expo l ∈ trig (r + r')
    rw [this]
    refine expo_mem ((abs_add_le _ _).trans ?_)
    push_cast; exact add_le_add hk hl
  exact h (Submodule.mul_mem_mul hf hg)

lemma pow_mem_trig {f : ℝ → ℂ} (hf : f ∈ trig 1) (m : ℕ) : f ^ m ∈ trig m := by
  induction m with
  | zero => rw [pow_zero]; exact one_mem_trig _
  | succ m ih => rw [pow_succ]; exact mul_mem_trig ih hf

/-- The great circle `(sin θ, cos θ, 0, …, 0)`. -/
noncomputable def circlePt (d : ℕ) (θ : ℝ) : EuclideanSpace ℝ (Fin (d + 2)) :=
  WithLp.toLp 2 (Fin.cons (Real.sin θ) (Fin.cons (Real.cos θ) 0))

lemma norm_circlePt (d : ℕ) (θ : ℝ) : ‖circlePt d θ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ,
    Fin.sum_univ_succ]
  simp [circlePt]

lemma circlePt_mem (d : ℕ) (i : Fin (d + 2)) : (fun θ ↦ (circlePt d θ i : ℂ)) ∈ trig 1 := by
  have h1 : expo 1 ∈ trig 1 := expo_mem (by simp)
  have h2 : expo (-1) ∈ trig 1 := expo_mem (by simp)
  have e : ∀ θ : ℝ, expo 1 θ = cos θ + sin θ * I ∧ expo (-1) θ = cos θ - sin θ * I := fun θ ↦ by
    constructor
    · rw [expo, ← exp_mul_I]; simp
    · rw [expo, show (((-1 : ℤ) * θ : ℝ) : ℂ) * I = (-(θ : ℂ)) * I by push_cast; ring, exp_mul_I,
        cos_neg, sin_neg]; ring
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i
  · have : (fun θ ↦ (circlePt d θ 0 : ℂ)) = (-I / 2) • (expo 1 - expo (-1)) := by
      ext θ
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, (e θ).1, (e θ).2, circlePt,
        Fin.cons_zero, ofReal_sin]
      linear_combination sin θ * I_sq
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ h1 h2)
  · have : (fun θ ↦ (circlePt d θ (Fin.succ 0) : ℂ)) = (1 / 2 : ℂ) • (expo 1 + expo (-1)) := by
      ext θ
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, (e θ).1, (e θ).2, circlePt,
        Fin.cons_zero, Fin.cons_succ, ofReal_cos]
      ring
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ h1 h2)
  · have : (fun θ ↦ (circlePt d θ i.succ.succ : ℂ)) = 0 := by
      ext θ; simp [circlePt]
    rw [this]; exact Submodule.zero_mem _

/-- The restriction of a homogeneous polynomial to the great circle. -/
lemma eval_circlePt_mem {d r : ℕ} {h : MvPolynomial (Fin (d + 2)) ℝ} (hh : h.IsHomogeneous r) :
    (fun θ ↦ (MvPolynomial.eval (fun i ↦ circlePt d θ i) h : ℂ)) ∈ trig r := by
  have e : (fun θ ↦ (MvPolynomial.eval (fun i ↦ circlePt d θ i) h : ℂ)) =
      ∑ m ∈ h.support, (h.coeff m : ℂ) • ∏ i, (fun θ ↦ (circlePt d θ i : ℂ)) ^ m i := by
    ext θ
    rw [MvPolynomial.eval_eq']
    simp [Finset.sum_apply, Finset.prod_apply]
  rw [e]
  refine Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ ?_
  have h1 : ∑ i, m i = r := by
    have := hh (MvPolynomial.mem_support_iff.1 hm)
    rwa [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_congr rfl
      (fun i _ ↦ by simp : ∀ i ∈ univ, m i • (1 : Fin (d + 2) → ℕ) i = m i)] at this
  rw [← h1]
  have key : ∀ t : Finset (Fin (d + 2)),
      ∏ i ∈ t, (fun θ ↦ (circlePt d θ i : ℂ)) ^ m i ∈ trig (∑ i ∈ t, m i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using one_mem_trig 0
    | insert a t ha ih =>
      rw [prod_insert ha, sum_insert ha]
      exact mul_mem_trig (pow_mem_trig (circlePt_mem d a) _) ih
  exact key univ

/-- The nodes. -/
noncomputable def node (s j : ℕ) : ℝ := Real.pi * j / (2 * s)

/-- The sum of a nontrivial character over the nodes is zero. -/
lemma sum_expo {s : ℕ} (hs : 0 < s) {k : ℤ} (hk : k ≠ 0) (hk1 : -(4 * s) < k) (hk2 : k < 4 * s) :
    ∑ j ∈ range (4 * s), expo k (node s j) = 0 := by
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set x : ℂ := exp (Real.pi * k / (2 * s) * I) with hx
  have h1 : ∀ j : ℕ, expo k (node s j) = x ^ j := fun j ↦ by
    rw [hx, ← exp_nat_mul, expo, node]; congr 1; push_cast; ring
  have h2 : x ^ (4 * s) = 1 := by
    rw [hx, ← exp_nat_mul, exp_eq_one_iff]
    exact ⟨k, by push_cast; field_simp; ring⟩
  have h3 : x ≠ 1 := by
    rw [hx, Ne, exp_eq_one_iff]
    rintro ⟨m, hm⟩
    have h4 : (k : ℂ) = 4 * s * m := by
      have h5 : (Real.pi : ℂ) * I * k = Real.pi * I * (4 * s * m) := by
        field_simp at hm
        linear_combination hm * (Real.pi * I)
      exact mul_left_cancel₀ (mul_ne_zero hπ I_ne_zero) h5
    have h6 : k = 4 * s * m := by exact_mod_cast h4
    have h7 : (0 : ℤ) < 4 * s := by exact_mod_cast (by lia : 0 < 4 * s)
    have h8 : m < 1 := by
      by_contra hcon
      nlinarith
    have h9 : -1 < m := by
      by_contra hcon
      nlinarith
    have : m = 0 := by lia
    rw [this, mul_zero] at h6
    exact hk h6
  simp_rw [h1]
  rw [geom_sum_eq h3, h2, sub_self, zero_div]

/-- The unnormalised Fejér kernel. -/
noncomputable def fejer (s : ℕ) (θ : ℝ) : ℝ := ‖∑ a ∈ range s, expo a θ‖ ^ 2

lemma fejer_nonneg (s : ℕ) (θ : ℝ) : 0 ≤ fejer s θ := by unfold fejer; positivity

lemma fejer_eq (s : ℕ) (θ : ℝ) :
    (fejer s θ : ℂ) = ∑ a ∈ range s, ∑ b ∈ range s, expo (a - b) θ := by
  have hconj : ∀ b : ℕ, (starRingEnd ℂ) (expo b θ) = expo (-b) θ := fun b ↦ by
    rw [expo, expo, ← exp_conj]; congr 1; simp
  rw [fejer, ofReal_pow, ← mul_conj', map_sum, sum_mul_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [hconj, sub_eq_add_neg, expo_add]

lemma sum_fejer {s : ℕ} (hs : 0 < s) : ∑ j ∈ range (4 * s), fejer s (node s j) = 4 * s ^ 2 := by
  have h : ((∑ j ∈ range (4 * s), fejer s (node s j) : ℝ) : ℂ) = 4 * s ^ 2 := by
    push_cast
    simp_rw [fejer_eq]
    rw [sum_comm]
    simp_rw [sum_comm (s := range (4 * s))]
    have : ∀ a ∈ range s, ∑ b ∈ range s, ∑ j ∈ range (4 * s), expo ((a : ℤ) - b) (node s j) =
        4 * s := by
      intro a ha
      rw [sum_eq_single_of_mem a ha]
      · simp [expo_zero]
      · intro b hb hab
        rw [mem_range] at ha hb
        exact sum_expo hs (by lia) (by lia) (by lia)
    rw [sum_congr rfl this]
    simp; ring
  exact_mod_cast h

/-- The functional vanishes on trigonometric polynomials of degree at most `s`. -/
lemma functional_eq_zero {s : ℕ} (hs : 0 < s) {T : ℝ → ℂ} (hT : T ∈ trig s) :
    ∑ j ∈ range (4 * s), (-1) ^ j * (fejer s (node s j) : ℂ) * T (node s j) = 0 := by
  induction hT using Submodule.span_induction with
  | zero => simp
  | add f g _ _ hf hg =>
    simp only [Pi.add_apply, mul_add, sum_add_distrib, hf, hg, add_zero]
  | smul c f _ hf =>
    have : ∀ j : ℕ, (-1) ^ j * (fejer s (node s j) : ℂ) * (c • f) (node s j) =
        c * ((-1) ^ j * (fejer s (node s j) : ℂ) * f (node s j)) := fun j ↦ by
      rw [Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [this]
    rw [← mul_sum, hf, mul_zero]
  | mem f hf =>
    obtain ⟨k, hk, rfl⟩ := hf
    have hsign : ∀ j : ℕ, ((-1) ^ j : ℂ) = expo (2 * s) (node s j) := fun j ↦ by
      rw [← exp_pi_mul_I, ← exp_nat_mul, expo, node]
      congr 1
      have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      push_cast; field_simp
    have h1 : ∀ j ∈ range (4 * s), (-1) ^ j * (fejer s (node s j) : ℂ) * expo k (node s j) =
        ∑ a ∈ range s, ∑ b ∈ range s, expo (2 * s + (a - b) + k) (node s j) := fun j _ ↦ by
      rw [hsign, fejer_eq, mul_sum, sum_mul]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [mul_sum, sum_mul]
      exact sum_congr rfl fun b _ ↦ by rw [expo_add, expo_add]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_eq_zero fun a ha ↦ ?_
    rw [sum_comm]
    refine sum_eq_zero fun b hb ↦ ?_
    rw [mem_range] at ha hb
    have := abs_le.1 hk
    exact sum_expo hs (by lia) (by lia) (by lia)

/-- The value of the Fejér kernel at the nodes. -/
lemma fejer_mul_sin_sq (s j : ℕ) (hs : 0 < s) :
    fejer s (node s j) * Real.sin (node s j / 2) ^ 2 = Real.sin (Real.pi * j / 4) ^ 2 := by
  set w := expo 1 (node s j) with hw
  have h1 : ∀ a : ℕ, expo a (node s j) = w ^ a := fun a ↦ by
    rw [hw, expo, expo, ← exp_nat_mul]; congr 1; push_cast; ring
  have h2 := geom_sum_mul w s
  have h3 : ‖w - 1‖ ^ 2 = 4 * Real.sin (node s j / 2) ^ 2 := by
    rw [hw, expo, mul_comm, Int.cast_one, one_mul, norm_exp_I_mul_ofReal_sub_one,
      Real.norm_eq_abs, sq_abs]; ring
  have h4 : ‖w ^ s - 1‖ ^ 2 = 4 * Real.sin (Real.pi * j / 4) ^ 2 := by
    have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [← h1, expo, mul_comm, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs, node,
      show ((s : ℤ) : ℝ) * (Real.pi * j / (2 * s)) / 2 = Real.pi * j / 4 by
        push_cast; field_simp; ring]
    ring
  have h5 : fejer s (node s j) * ‖w - 1‖ ^ 2 = ‖w ^ s - 1‖ ^ 2 := by
    rw [fejer, ← h2, norm_mul, mul_pow, sum_congr rfl fun a _ ↦ h1 a]
  rw [h3, h4] at h5
  linarith

/-- The absolute value of the cotangent. -/
noncomputable def acot (φ : ℝ) : ℝ := |Real.cos φ| / Real.sin φ

lemma cot_second_difference {a h : ℝ} (h1 : Real.sin (a - h) ≠ 0) (h2 : Real.sin a ≠ 0)
    (h3 : Real.sin (a + h) ≠ 0) :
    Real.cos (a - h) / Real.sin (a - h) + Real.cos (a + h) / Real.sin (a + h) -
      2 * (Real.cos a / Real.sin a) =
      2 * Real.cos a * Real.sin h ^ 2 / (Real.sin a * Real.sin (a - h) * Real.sin (a + h)) := by
  have e1 : Real.sin (a + h) * Real.cos (a - h) + Real.cos (a + h) * Real.sin (a - h) =
      2 * Real.sin a * Real.cos a := by
    rw [← Real.sin_add, show a + h + (a - h) = 2 * a by ring, Real.sin_two_mul]
  have e2 : Real.sin (a - h) * Real.sin (a + h) = Real.sin a ^ 2 - Real.sin h ^ 2 := by
    rw [Real.sin_add, Real.sin_sub]
    linear_combination (Real.sin a ^ 2) * Real.sin_sq_add_cos_sq h -
      (Real.sin h ^ 2) * Real.sin_sq_add_cos_sq a
  field_simp
  linear_combination Real.sin a * e1 - 2 * Real.cos a * e2

lemma acot_convex {a h : ℝ} (h1 : 0 < Real.sin (a - h)) (h2 : 0 < Real.sin a)
    (h3 : 0 < Real.sin (a + h)) : 2 * acot a ≤ acot (a - h) + acot (a + h) := by
  have key := cot_second_difference h1.ne' h2.ne' h3.ne'
  unfold acot
  have b1 := div_le_div_of_nonneg_right (le_abs_self (Real.cos (a - h))) h1.le
  have b2 := div_le_div_of_nonneg_right (le_abs_self (Real.cos (a + h))) h3.le
  have b3 := div_le_div_of_nonneg_right (neg_abs_le (Real.cos (a - h))) h1.le
  have b4 := div_le_div_of_nonneg_right (neg_abs_le (Real.cos (a + h))) h3.le
  rw [neg_div] at b3 b4
  rcases le_total 0 (Real.cos a) with hc | hc
  · have : 0 ≤ 2 * Real.cos a * Real.sin h ^ 2 /
        (Real.sin a * Real.sin (a - h) * Real.sin (a + h)) := by positivity
    rw [abs_of_nonneg hc]
    linarith
  · have : 2 * Real.cos a * Real.sin h ^ 2 /
        (Real.sin a * Real.sin (a - h) * Real.sin (a + h)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (by positivity)
    rw [abs_of_nonpos hc, neg_div]
    linarith

lemma acot_first_block {h : ℝ} (h0 : 0 < h) (h1 : h ≤ Real.pi / 8) :
    1 / (6 * h) ≤ acot (2 * h - h) + acot (2 * h + h) - 2 * acot (2 * h) := by
  have hπ := Real.pi_pos
  have s1 : 0 < Real.sin (2 * h - h) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s2 : 0 < Real.sin (2 * h) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s3 : 0 < Real.sin (2 * h + h) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 1 / 2 ≤ Real.cos (2 * h) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hc1 : 0 < Real.cos h := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have key := cot_second_difference s1.ne' s2.ne' s3.ne'
  have b1 := div_le_div_of_nonneg_right (le_abs_self (Real.cos (2 * h - h))) s1.le
  have b2 := div_le_div_of_nonneg_right (le_abs_self (Real.cos (2 * h + h))) s3.le
  have hle : 1 / (6 * h) ≤ 2 * Real.cos (2 * h) * Real.sin h ^ 2 /
      (Real.sin (2 * h) * Real.sin (2 * h - h) * Real.sin (2 * h + h)) := by
    have e : 2 * h - h = h := by ring
    rw [e] at s1 ⊢
    have hs3 : Real.sin (2 * h + h) ≤ 3 * h := (Real.sin_le (by linarith)).trans (by linarith)
    calc 1 / (6 * h) = 1 / 2 / (1 * (3 * h)) := by field_simp; norm_num
      _ ≤ Real.cos (2 * h) / (Real.cos h * Real.sin (2 * h + h)) := by
        gcongr
        exact Real.cos_le_one h
      _ = _ := by rw [Real.sin_two_mul]; field_simp
  unfold acot
  rw [abs_of_nonneg (by linarith : 0 ≤ Real.cos (2 * h))]
  linarith

lemma sum_range_four_mul (u : ℕ → ℝ) (s : ℕ) : ∑ j ∈ range (4 * s), u j =
    ∑ i ∈ range s, (u (4 * i) + u (4 * i + 1) + u (4 * i + 2) + u (4 * i + 3)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [mul_add, mul_one, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]; ring

/-- The value of the functional at `|sin θ|`. -/
lemma functional_abs_sin {s : ℕ} (hs : 2 ≤ s) :
    ∑ j ∈ range (4 * s), (-1) ^ j * fejer s (node s j) * |Real.sin (node s j)| ≤ -(s / 6) := by
  have hπ := Real.pi_pos
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by lia : 0 < s)
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  set h := Real.pi / (4 * s) with hh
  have hh0 : 0 < h := by positivity
  have hhs : h * (4 * s) = Real.pi := by rw [hh]; field_simp
  have hnode : ∀ j : ℕ, node s j / 2 = j * h := fun j ↦ by rw [node, hh]; field_simp; ring
  have hsin : ∀ j : ℕ, 0 < j → j < 4 * s → 0 < Real.sin (j * h) := by
    intro j hj hj'
    have h1 : (0 : ℝ) < j := by exact_mod_cast hj
    have h2 : (j : ℝ) < 4 * s := by exact_mod_cast hj'
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [← hhs, mul_comm]; gcongr
  have hterm : ∀ j : ℕ, 0 < j → j < 4 * s →
      fejer s (node s j) * |Real.sin (node s j)| =
        2 * Real.sin (Real.pi * j / 4) ^ 2 * acot (j * h) := by
    intro j hj hj'
    have h1 := hsin j hj hj'
    have h2 := fejer_mul_sin_sq s j (by lia)
    have h3 : Real.sin (node s j) = 2 * Real.sin (j * h) * Real.cos (j * h) := by
      rw [← Real.sin_two_mul, ← hnode]; congr 1; ring
    rw [hnode] at h2
    rw [h3, abs_mul, abs_of_pos (by positivity), ← h2, acot]
    field_simp
  have hquarter : ∀ i l : ℕ, Real.sin (Real.pi * ((4 * i + l : ℕ) : ℝ) / 4) ^ 2 =
      Real.sin (Real.pi * l / 4) ^ 2 := by
    intro i l
    rw [show Real.pi * ((4 * i + l : ℕ) : ℝ) / 4 = Real.pi * l / 4 + i * Real.pi by
      push_cast; ring, Real.sin_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm i 2, pow_mul]
    norm_num
  have hq1 : Real.sin (Real.pi * ((1 : ℕ) : ℝ) / 4) ^ 2 = 1 / 2 := by
    rw [Nat.cast_one, mul_one, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hq2 : Real.sin (Real.pi * ((2 : ℕ) : ℝ) / 4) ^ 2 = 1 := by
    rw [show Real.pi * ((2 : ℕ) : ℝ) / 4 = Real.pi / 2 by push_cast; ring, Real.sin_pi_div_two]
    norm_num
  have hq3 : Real.sin (Real.pi * ((3 : ℕ) : ℝ) / 4) ^ 2 = 1 / 2 := by
    rw [show Real.pi * ((3 : ℕ) : ℝ) / 4 = Real.pi - Real.pi / 4 by push_cast; ring,
      Real.sin_pi_sub, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hblock : ∀ i ∈ range s,
      ((-1) ^ (4 * i) * fejer s (node s (4 * i)) * |Real.sin (node s (4 * i))| +
        (-1) ^ (4 * i + 1) * fejer s (node s (4 * i + 1)) * |Real.sin (node s (4 * i + 1))| +
        (-1) ^ (4 * i + 2) * fejer s (node s (4 * i + 2)) * |Real.sin (node s (4 * i + 2))| +
        (-1) ^ (4 * i + 3) * fejer s (node s (4 * i + 3)) * |Real.sin (node s (4 * i + 3))|) =
      -(acot (((4 * i + 2 : ℕ) : ℝ) * h - h) + acot (((4 * i + 2 : ℕ) : ℝ) * h + h) -
        2 * acot (((4 * i + 2 : ℕ) : ℝ) * h)) := by
    intro i hi
    rw [mem_range] at hi
    have p0 : ((-1 : ℝ)) ^ (4 * i) = 1 := by rw [pow_mul]; norm_num
    have t0 : fejer s (node s (4 * i)) * |Real.sin (node s (4 * i))| = 0 := by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp [node]
      · rw [hterm _ (by lia) (by lia)]
        have := hquarter i 0
        rw [add_zero] at this
        rw [this]; simp
    have t1 := hterm (4 * i + 1) (by lia) (by lia)
    have t2 := hterm (4 * i + 2) (by lia) (by lia)
    have t3 := hterm (4 * i + 3) (by lia) (by lia)
    rw [hquarter, hq1] at t1
    rw [hquarter, hq2] at t2
    rw [hquarter, hq3] at t3
    rw [show ((4 * i + 2 : ℕ) : ℝ) * h - h = ((4 * i + 1 : ℕ) : ℝ) * h by push_cast; ring,
      show ((4 * i + 2 : ℕ) : ℝ) * h + h = ((4 * i + 3 : ℕ) : ℝ) * h by push_cast; ring,
      pow_add, pow_add, pow_add, p0]
    linear_combination t0 - t1 + t2 - t3
  rw [sum_range_four_mul, sum_congr rfl hblock, sum_neg_distrib, neg_le_neg_iff]
  have hnn : ∀ i ∈ range s, 0 ≤ acot (((4 * i + 2 : ℕ) : ℝ) * h - h) +
      acot (((4 * i + 2 : ℕ) : ℝ) * h + h) - 2 * acot (((4 * i + 2 : ℕ) : ℝ) * h) := by
    intro i hi
    rw [mem_range] at hi
    have a1 := hsin (4 * i + 1) (by lia) (by lia)
    have a2 := hsin (4 * i + 2) (by lia) (by lia)
    have a3 := hsin (4 * i + 3) (by lia) (by lia)
    rw [sub_nonneg]
    refine acot_convex ?_ a2 ?_
    · rwa [show ((4 * i + 2 : ℕ) : ℝ) * h - h = ((4 * i + 1 : ℕ) : ℝ) * h by push_cast; ring]
    · rwa [show ((4 * i + 2 : ℕ) : ℝ) * h + h = ((4 * i + 3 : ℕ) : ℝ) * h by push_cast; ring]
  refine le_trans ?_ (single_le_sum hnn (mem_range.2 (by lia : 0 < s)))
  have h1 : h ≤ Real.pi / 8 := by
    rw [hh]; gcongr; linarith
  have h2 := acot_first_block hh0 h1
  simp only [mul_zero, zero_add, Nat.cast_ofNat]
  refine le_trans ?_ h2
  rw [hh, show 6 * (Real.pi / (4 * s)) = 6 * Real.pi / (4 * s) by ring, one_div_div,
    div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [Real.pi_le_four]

/-- The error of approximation of `|x 0|` on the unit sphere is at least `1 / (48 n)`. -/
theorem sphere_lower_bound (d : ℕ) {n : ℕ} (hn : 1 ≤ n) {h g : MvPolynomial (Fin (d + 2)) ℝ}
    (hh : h.IsHomogeneous n) (hg : g.IsHomogeneous (n + 1)) {ε : ℝ}
    (hε : ∀ x : EuclideanSpace ℝ (Fin (d + 2)), ‖x‖ = 1 →
      |(|x 0|) - (MvPolynomial.eval (fun i ↦ x i) h + MvPolynomial.eval (fun i ↦ x i) g)| ≤ ε) :
    1 / (48 * n) ≤ ε := by
  set s := n + 1 with hs
  set T : ℝ → ℝ := fun θ ↦ MvPolynomial.eval (fun i ↦ circlePt d θ i) h +
    MvPolynomial.eval (fun i ↦ circlePt d θ i) g with hT
  have h1 : (fun θ ↦ (T θ : ℂ)) ∈ trig s := by
    have := Submodule.add_mem _ (trig_mono (Nat.le_succ n) (eval_circlePt_mem hh))
      (eval_circlePt_mem hg)
    convert this using 1
    ext θ; simp [hT]
  have h2 : ∑ j ∈ range (4 * s), (-1) ^ j * fejer s (node s j) * T (node s j) = 0 := by
    have := functional_eq_zero (Nat.succ_pos n) h1
    exact_mod_cast this
  have h3 := functional_abs_sin (by lia : 2 ≤ s)
  have h4 : ∀ θ, |(|Real.sin θ|) - T θ| ≤ ε := fun θ ↦ by
    have := hε (circlePt d θ) (norm_circlePt d θ)
    simpa [hT, circlePt] using this
  have h5 : |∑ j ∈ range (4 * s), (-1) ^ j * fejer s (node s j) *
      (|Real.sin (node s j)| - T (node s j))| ≤ 4 * s ^ 2 * ε := by
    rw [← sum_fejer (Nat.succ_pos n), sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (fejer_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (h4 _) (fejer_nonneg _ _)
  simp_rw [mul_sub] at h5
  rw [sum_sub_distrib, h2, sub_zero] at h5
  have h6 := (abs_le.1 h5).1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs' : (s : ℝ) = n + 1 := by rw [hs]; push_cast; ring
  have hs0 : (0 : ℝ) < s := by rw [hs']; linarith
  have h7 : (s : ℝ) * 1 ≤ s * (24 * s * ε) := by nlinarith
  have h8 := le_of_mul_le_mul_left h7 hs0
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (h4 0)
  rw [div_le_iff₀ (by positivity)]
  have : 24 * (s : ℝ) * ε ≤ 48 * n * ε :=
    mul_le_mul_of_nonneg_right (by rw [hs']; linarith) hε0
  linarith

end KrooRateSmoothBodies
