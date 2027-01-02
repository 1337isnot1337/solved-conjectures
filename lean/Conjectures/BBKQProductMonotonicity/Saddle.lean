import Conjectures.BBKQProductMonotonicity.FactorSums
import Conjectures.BBKQProductMonotonicity.Phase
import Mathlib.Topology.Order.IntermediateValue

/-!
# The saddle point

`Er A B v` is the product `∏ sinh ((z i + B) v) / sinh (z i v)` for real `v`, and `dphi A B` is the
derivative of its logarithm.
-/

namespace BBKQProductMonotonicity

open Real Finset

/-- The product on the real axis. -/
noncomputable def Er (A B : ℕ) (v : ℝ) : ℝ :=
  ∏ i ∈ range A, sinh ((zz i + B) * v) / sinh (zz i * v)

/-- The logarithmic derivative of `Er`. -/
noncomputable def dphi (A B : ℕ) (v : ℝ) : ℝ :=
  ∑ i ∈ range A, ((zz i + B) * cosh ((zz i + B) * v) / sinh ((zz i + B) * v) -
    zz i * cosh (zz i * v) / sinh (zz i * v))

theorem zzB_pos (B i : ℕ) : 0 < zz i + B := by have := zz_pos i; positivity

theorem Er_pos (A B : ℕ) {v : ℝ} (hv : 0 < v) : 0 < Er A B v :=
  prod_pos fun i _ => div_pos (sinh_pos_iff.2 (mul_pos (zzB_pos B i) hv))
    (sinh_pos_iff.2 (mul_pos (zz_pos i) hv))

theorem hasDerivAt_log_Er (A B : ℕ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun v => log (Er A B v)) (dphi A B v) v := by
  have h1 : ∀ r : ℝ, 0 < r → HasDerivAt (fun v => log (sinh (r * v)))
      (r * cosh (r * v) / sinh (r * v)) v := fun r hr => by
    have := (((hasDerivAt_id v).const_mul r).sinh).log (sinh_pos_iff.2 (mul_pos hr hv)).ne'
    refine this.congr_deriv ?_
    simp only [id_eq, mul_one]
    ring
  have h2 := HasDerivAt.fun_sum fun i (_ : i ∈ range A) =>
    (h1 _ (zzB_pos B i)).sub (h1 _ (zz_pos i))
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hv] with w hw
  rw [Er, log_prod fun i _ => (div_pos (sinh_pos_iff.2 (mul_pos (zzB_pos B i) hw))
    (sinh_pos_iff.2 (mul_pos (zz_pos i) hw))).ne']
  refine sum_congr rfl fun i _ => ?_
  rw [log_div (sinh_pos_iff.2 (mul_pos (zzB_pos B i) hw)).ne'
    (sinh_pos_iff.2 (mul_pos (zz_pos i) hw)).ne']
  rfl

theorem continuousOn_dphi (A B : ℕ) : ContinuousOn (dphi A B) (Set.Ioi 0) := by
  refine continuousOn_finsetSum _ fun i _ => ContinuousOn.sub ?_ ?_
  · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv =>
      (sinh_pos_iff.2 (mul_pos (zzB_pos B i) hv)).ne'
  · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv =>
      (sinh_pos_iff.2 (mul_pos (zz_pos i) hv)).ne'

/-- The constant `V = A B (A + B + 4) / 3`. -/
theorem sum_sq_sub (A B : ℕ) : ∑ i ∈ range A, ((zz i + B) ^ 2 - zz i ^ 2) / 3 =
    (A * B * (A + B + 4) / 3 : ℝ) := by
  induction A with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, zz]; push_cast; ring

/-- `x² / sinh² x + x² / 3` is increasing. -/
theorem sq_div_sinh_sq_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x ^ 2 / sinh x ^ 2 + x ^ 2 / 3 ≤ y ^ 2 / sinh y ^ 2 + y ^ 2 / 3 := by
  have hm : MonotoneOn (fun x => x ^ 2 / sinh x ^ 2 + x ^ 2 / 3) (Set.Ioi 0) := by
    have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun x => x ^ 2 / sinh x ^ 2 + x ^ 2 / 3)
        ((2 * x * sinh x ^ 2 - x ^ 2 * (2 * sinh x * cosh x)) / (sinh x ^ 2) ^ 2 + 2 * x / 3) x :=
      fun x hx => by
        have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        have h2 : HasDerivAt (fun x : ℝ => sinh x ^ 2) (2 * sinh x * cosh x) x := by
          simpa using (hasDerivAt_sinh x).fun_pow 2
        exact (h1.div h2 (pow_pos (sinh_pos_iff.2 hx) 2).ne').add (h1.div_const 3)
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx0 : 0 < x := interior_subset hx
    rw [(hd x hx0).deriv]
    have hS := sinh_pos_iff.2 hx0
    have h1 := mul_cosh_le hx0.le
    have h2 := self_le_sinh_iff.2 hx0.le
    have h3 : 0 ≤ sinh x * (sinh x ^ 2 - x ^ 2) :=
      mul_nonneg hS.le (sub_nonneg.2 (pow_le_pow_left₀ hx0.le h2 2))
    have e : (2 * x * sinh x ^ 2 - x ^ 2 * (2 * sinh x * cosh x)) / (sinh x ^ 2) ^ 2 + 2 * x / 3 =
        2 * x * (sinh x ^ 3 - 3 * (x * cosh x - sinh x)) / (3 * sinh x ^ 3) := by
      field_simp; ring
    rw [e]
    have h4 : 3 * (x * cosh x - sinh x) ≤ sinh x ^ 3 := by linarith
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  exact hm hx (hx.trans_le hxy) hxy

theorem hasDerivAt_coth {r v : ℝ} (hr : 0 < r) (hv : 0 < v) :
    HasDerivAt (fun v => r * cosh (r * v) / sinh (r * v)) (-(r ^ 2 / sinh (r * v) ^ 2)) v := by
  have hS := sinh_pos_iff.2 (mul_pos hr hv)
  have h1 : HasDerivAt (fun v => r * cosh (r * v)) (r * (sinh (r * v) * r)) v := by
    simpa using (((hasDerivAt_id v).const_mul r).cosh).const_mul r
  have h2 : HasDerivAt (fun v => sinh (r * v)) (cosh (r * v) * r) v := by
    simpa using ((hasDerivAt_id v).const_mul r).sinh
  refine (h1.div h2 hS.ne').congr_deriv ?_
  have := cosh_sq (r * v)
  field_simp
  linarith

/-- `dphi` grows at most linearly with the slope `V`. -/
theorem dphi_sub_le (A B : ℕ) {v w : ℝ} (hv : 0 < v) (hvw : v ≤ w) :
    dphi A B w - dphi A B v ≤ A * B * (A + B + 4) / 3 * (w - v) := by
  have h1 : ∀ i ∈ range A, ((zz i + B) * cosh ((zz i + B) * w) / sinh ((zz i + B) * w) -
      zz i * cosh (zz i * w) / sinh (zz i * w)) -
      ((zz i + B) * cosh ((zz i + B) * v) / sinh ((zz i + B) * v) -
      zz i * cosh (zz i * v) / sinh (zz i * v)) ≤ ((zz i + B) ^ 2 - zz i ^ 2) / 3 * (w - v) := by
    intro i _
    set z := zz i
    have hz : 0 < z := zz_pos i
    have hz' : 0 < z + B := zzB_pos B i
    have hm : MonotoneOn (fun x => ((z + B) ^ 2 - z ^ 2) / 3 * x -
        ((z + B) * cosh ((z + B) * x) / sinh ((z + B) * x) - z * cosh (z * x) / sinh (z * x)))
        (Set.Ioi 0) := by
      have hd := fun x (hx : x ∈ Set.Ioi (0 : ℝ)) => ((hasDerivAt_id x).const_mul
        (((z + B) ^ 2 - z ^ 2) / 3)).sub ((hasDerivAt_coth hz' hx).sub (hasDerivAt_coth hz hx))
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      have hx0 : 0 < x := interior_subset hx
      refine le_of_le_of_eq ?_ (hd x hx0).deriv.symm
      have h2 := sq_div_sinh_sq_mono (mul_pos hz hx0)
        (mul_le_mul_of_nonneg_right (show z ≤ z + B by simp) hx0.le)
      have h3 : 0 < x ^ 2 := by positivity
      refine le_of_mul_le_mul_right ?_ h3
      have e1 : (z * x) ^ 2 / sinh (z * x) ^ 2 = z ^ 2 / sinh (z * x) ^ 2 * x ^ 2 := by ring
      have e2 : ((z + B) * x) ^ 2 / sinh ((z + B) * x) ^ 2 =
        (z + B) ^ 2 / sinh ((z + B) * x) ^ 2 * x ^ 2 := by ring
      rw [e1, e2] at h2
      nlinarith
    have := hm hv (hv.trans_le hvw) hvw
    dsimp only at this
    linarith
  rw [dphi, dphi, ← sum_sub_distrib]
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  rw [← sum_mul, sum_sq_sub]

/-- The change of the line. -/
theorem Er_le (A B : ℕ) {σ x t : ℝ} (hσ : 0 < σ) (hσx : σ ≤ x) (ht : dphi A B σ = t) :
    Er A B x * exp (-(t * x)) ≤ Er A B σ * exp (-(t * σ)) *
      exp (A * B * (A + B + 4) / 6 * (x - σ) ^ 2) := by
  have hm : MonotoneOn (fun x => t * x + A * B * (A + B + 4) / 6 * (x - σ) ^ 2 - log (Er A B x))
      (Set.Ici σ) := by
    have hd := fun x (hx : x ∈ Set.Ici σ) => ((((hasDerivAt_id x).const_mul t).add
      ((((hasDerivAt_id x).sub_const σ).pow 2).const_mul ((A * B * (A + B + 4) : ℝ) / 6))).sub
        (hasDerivAt_log_Er A B (hσ.trans_le hx)))
    refine monotoneOn_of_deriv_nonneg (convex_Ici σ)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    refine le_of_le_of_eq ?_ (hd x (interior_subset hx)).deriv.symm
    have := dphi_sub_le A B hσ (interior_subset hx : σ ≤ x)
    rw [ht] at this
    norm_num
    linarith
  have h := hm (Set.self_mem_Ici) hσx hσx
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero] at h
  have hx := hσ.trans_le hσx
  calc Er A B x * exp (-(t * x)) = exp (log (Er A B x) - t * x) := by
        rw [sub_eq_add_neg, exp_add, exp_log (Er_pos A B hx)]
    _ ≤ exp (log (Er A B σ) - t * σ + A * B * (A + B + 4) / 6 * (x - σ) ^ 2) :=
        exp_le_exp.2 (by linarith)
    _ = _ := by rw [exp_add, sub_eq_add_neg, exp_add, exp_log (Er_pos A B hσ)]

/-- `Er` is at least its limit at `0`. -/
theorem prod_le_Er (A B : ℕ) {v : ℝ} (hv : 0 < v) :
    ∏ i ∈ range A, (zz i + B) / zz i ≤ Er A B v := by
  refine prod_le_prod₀ (fun i _ => (div_pos (zzB_pos B i) (zz_pos i)).le) fun i _ => ?_
  have hz := zz_pos i
  have hx : 0 < zz i * v := by positivity
  have hS := sinh_pos_iff.2 hx
  have hm : MonotoneOn (fun x => sinh x / x) (Set.Ioi 0) := by
    have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun x => sinh x / x)
        ((cosh x * x - sinh x * 1) / x ^ 2) x := fun x hx =>
      (hasDerivAt_sinh x).div (hasDerivAt_id x) hx.ne'
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    have hx0 : 0 < x := interior_subset hx
    have := sinh_le_mul_cosh hx0.le
    exact div_nonneg (by linarith) (sq_nonneg _)
  have h1 := hm hx (mul_pos (zzB_pos B i) hv)
    (mul_le_mul_of_nonneg_right (show zz i ≤ zz i + B by simp) hv.le)
  dsimp only at h1
  rw [div_le_div_iff₀ hx (mul_pos (zzB_pos B i) hv)] at h1
  rw [div_le_div_iff₀ hz hS]
  refine le_of_mul_le_mul_right ?_ hv
  linarith

theorem dphi_le (A B : ℕ) {v : ℝ} (hv : 0 < v) :
    dphi A B v ≤ (∑ i ∈ range A, (zz i + B) ^ 2 / 3) * v := by
  rw [dphi, sum_mul]
  refine sum_le_sum fun i _ => ?_
  have h1 : ∀ r : ℝ, 0 < r → 1 / v ≤ r * cosh (r * v) / sinh (r * v) ∧
      r * cosh (r * v) / sinh (r * v) ≤ 1 / v + r ^ 2 / 3 * v := fun r hr => by
    have hx := mul_pos hr hv
    have hS := sinh_pos_iff.2 hx
    constructor
    · rw [div_le_div_iff₀ hv hS]
      linarith [sinh_le_mul_cosh hx.le]
    · rw [div_le_iff₀ hS]
      refine le_of_mul_le_mul_right ?_ hv
      have e : (1 / v + r ^ 2 / 3 * v) * sinh (r * v) * v = (1 + (r * v) ^ 2 / 3) * sinh (r * v) := by
        field_simp
      rw [e]
      linarith [mul_cosh_le hx.le]
  linarith [(h1 _ (zzB_pos B i)).2, (h1 _ (zz_pos i)).1]

theorem dphi_ge (A B : ℕ) {v : ℝ} (hv : 0 < v) : A * B - 1 / v ^ 2 ≤ dphi A B v := by
  have h1 : ∀ i ∈ range A, (B : ℝ) - 1 / v * exp (-(v * zz i)) ≤
      (zz i + B) * cosh ((zz i + B) * v) / sinh ((zz i + B) * v) -
        zz i * cosh (zz i * v) / sinh (zz i * v) := by
    intro i _
    have h2 : zz i + B ≤ (zz i + B) * cosh ((zz i + B) * v) / sinh ((zz i + B) * v) := by
      rw [le_div_iff₀ (sinh_pos_iff.2 (mul_pos (zzB_pos B i) hv))]
      exact mul_le_mul_of_nonneg_left (sinh_lt_cosh _).le (zzB_pos B i).le
    have hx := mul_pos (zz_pos i) hv
    have hS := sinh_pos_iff.2 hx
    have h3 : zz i * cosh (zz i * v) / sinh (zz i * v) ≤ zz i + 1 / v * exp (-(v * zz i)) := by
      rw [div_le_iff₀ hS]
      have e : cosh (zz i * v) = sinh (zz i * v) + exp (-(v * zz i)) := by
        rw [mul_comm v, ← cosh_sub_sinh]; ring
      have h4 := self_le_sinh_iff.2 hx.le
      have h5 : zz i ≤ 1 / v * sinh (zz i * v) := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hv]; exact h4
      have h6 := mul_le_mul_of_nonneg_right h5 (exp_pos (-(v * zz i))).le
      rw [e]
      linarith
    linarith
  refine le_trans ?_ (sum_le_sum h1)
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  have h7 := mul_le_mul_of_nonneg_left (sum_exp_zz_le A hv) (show 0 ≤ 1 / v by positivity)
  have e : 1 / v ^ 2 = 1 / v * (1 / v) := by field_simp
  linarith

theorem dphi_pos {A B : ℕ} (hA : 0 < A) (hB : 0 < B) {v : ℝ} (hv : 0 < v) : 0 < dphi A B v := by
  refine sum_pos (fun i _ => ?_) ⟨0, mem_range.2 hA⟩
  have hz := zz_pos i
  have hz' := zzB_pos B i
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hm : StrictMonoOn (fun v => v * cosh v / sinh v) (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun x hx => (hasDerivAt_mul_coth hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    have hx0 : 0 < x := interior_subset hx
    rw [(hasDerivAt_mul_coth hx0).deriv]
    have h1 := self_lt_sinh_iff.2 hx0
    have h2 := one_lt_cosh.2 hx0.ne'
    exact div_pos (by nlinarith) (pow_pos (sinh_pos_iff.2 hx0) 2)
  have h := hm (mul_pos hz hv) (mul_pos hz' hv)
    (mul_lt_mul_of_pos_right (show zz i < zz i + B by linarith) hv)
  dsimp only at h
  have e : ∀ r : ℝ, r * v * cosh (r * v) / sinh (r * v) = v * (r * cosh (r * v) / sinh (r * v)) :=
    fun r => by ring
  rw [e, e] at h
  exact sub_pos.2 (lt_of_mul_lt_mul_left h hv.le)

/-- A saddle point exists between `0` and every `w` with `t ≤ dphi w`. -/
theorem exists_saddle {A B : ℕ} (hA : 0 < A) {t w : ℝ} (ht : 0 < t) (hw : 0 < w)
    (h : t ≤ dphi A B w) : ∃ σ, 0 < σ ∧ σ ≤ w ∧ dphi A B σ = t := by
  set K := ∑ i ∈ range A, (zz i + B) ^ 2 / 3 with hK
  have hK0 : 0 < K := sum_pos (fun i _ => by have := zzB_pos B i; positivity) ⟨0, mem_range.2 hA⟩
  set v := min w (t / K) with hv
  have hv0 : 0 < v := lt_min hw (by positivity)
  have h1 : dphi A B v ≤ t := by
    refine (dphi_le A B hv0).trans ?_
    have := mul_le_mul_of_nonneg_left (min_le_right w (t / K)) hK0.le
    rwa [mul_div_cancel₀ _ hK0.ne'] at this
  obtain ⟨σ, hσ, h2⟩ := intermediate_value_Icc (min_le_left w (t / K))
    ((continuousOn_dphi A B).mono fun x hx => hv0.trans_le hx.1) ⟨h1, h⟩
  exact ⟨σ, hv0.trans_le hσ.1, hσ.2, h2⟩

end BBKQProductMonotonicity
