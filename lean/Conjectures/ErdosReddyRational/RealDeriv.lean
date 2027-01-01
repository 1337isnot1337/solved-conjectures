import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

/-!
# Real variable derivative estimates

Two ingredients of the bounds (17). A `k`-th derivative of constant sign has an `L¹` norm
controlled by the sup norm on a larger interval, and the intermediate derivatives are controlled by
the function and its `k`-th derivative.
-/

open Set MeasureTheory Polynomial Finset
open scoped ContDiff Topology

namespace ErdosReddyRational

lemma iteratedDeriv_contDiff {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (i : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv i u) := by
  induction i with
  | zero => simpa using hu
  | succ i ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.1 ih).2

lemma hasDerivAt_iteratedDeriv {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (i : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv i u) (iteratedDeriv (i + 1) u x) x := by
  rw [iteratedDeriv_succ]
  exact ((iteratedDeriv_contDiff hu i).differentiable (by simp) x).hasDerivAt

lemma continuous_iteratedDeriv' {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (i : ℕ) :
    Continuous (iteratedDeriv i u) := (iteratedDeriv_contDiff hu i).continuous

/-- A function vanishing left of `c` has all derivatives zero at `c`. -/
lemma iteratedDeriv_eq_zero_left {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) {c : ℝ}
    (h : ∀ x < c, u x = 0) (i : ℕ) : iteratedDeriv i u c = 0 := by
  have h1 : Set.EqOn (iteratedDeriv i u) 0 (Iio c) := by
    intro x hx
    have : u =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy using h y hy
    rw [this.iteratedDeriv_eq i, iteratedDeriv_const]
    simp
  have h2 := h1.closure (continuous_iteratedDeriv' hu i) continuous_const
  rw [closure_Iio] at h2
  exact h2 self_mem_Iic

lemma iteratedDeriv_eq_zero_right {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) {d : ℝ}
    (h : ∀ x, d < x → u x = 0) (i : ℕ) : iteratedDeriv i u d = 0 := by
  have h1 : Set.EqOn (iteratedDeriv i u) 0 (Ioi d) := by
    intro x hx
    have : u =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using h y hy
    rw [this.iteratedDeriv_eq i, iteratedDeriv_const]
    simp
  have h2 := h1.closure (continuous_iteratedDeriv' hu i) continuous_const
  rw [closure_Ioi] at h2
  exact h2 self_mem_Ici

/-- Repeated integration by parts against a function vanishing outside `[c, d]`. -/
lemma integral_mul_iteratedDeriv {wt : ℝ → ℝ} (hwt : ContDiff ℝ ∞ wt) {c d : ℝ}
    (hc : ∀ x < c, wt x = 0) (hd : ∀ x, d < x → wt x = 0) (j : ℕ) :
    ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v →
      ∫ x in c..d, wt x * iteratedDeriv j v x
        = (-1) ^ j * ∫ x in c..d, iteratedDeriv j wt x * v x := by
  induction j with
  | zero => intro v _; simp
  | succ j ih =>
    intro v hv
    have hv' : ContDiff ℝ ∞ (deriv v) := (contDiff_infty_iff_deriv.1 hv).2
    rw [iteratedDeriv_succ', ih _ hv', pow_succ]
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := c) (b := d)
      (u := iteratedDeriv j wt) (u' := iteratedDeriv (j + 1) wt) (v := v) (v' := deriv v)
      (fun x _ => hasDerivAt_iteratedDeriv hwt j x)
      (fun x _ => (hv.differentiable (by simp) x).hasDerivAt)
      ((continuous_iteratedDeriv' hwt _).intervalIntegrable _ _)
      (hv'.continuous.intervalIntegrable _ _)
    rw [h, iteratedDeriv_eq_zero_left hwt hc, iteratedDeriv_eq_zero_right hwt hd]
    ring

/-- A derivative of constant sign is bounded in `L¹` on an inner interval. -/
lemma exists_signed_bound (k : ℕ) {c a b d : ℝ} (hca : c < a) (hab : a ≤ b) (hbd : b < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : ℝ → ℝ) (M : ℝ), ContDiff ℝ ∞ v → (∀ x ∈ Icc c d, |v x| ≤ M) →
      ((∀ x ∈ Icc c d, 0 ≤ iteratedDeriv k v x) ∨
        (∀ x ∈ Icc c d, iteratedDeriv k v x ≤ 0)) →
      ∫ x in a..b, |iteratedDeriv k v x| ≤ C * M := by
  set wt : ℝ → ℝ := fun x => Real.smoothTransition ((x - c) / (a - c))
    * Real.smoothTransition ((d - x) / (d - b)) with hwt
  have hwts : ContDiff ℝ ∞ wt :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hac : 0 < a - c := sub_pos.2 hca
  have hdb : 0 < d - b := sub_pos.2 hbd
  have hwt0 : ∀ x, 0 ≤ wt x := fun x =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hwt1 : ∀ x ∈ Icc a b, wt x = 1 := by
    intro x hx
    simp only [hwt]
    rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
    · rw [le_div_iff₀ hdb]; linarith [hx.2]
    · rw [le_div_iff₀ hac]; linarith [hx.1]
  have hwtc : ∀ x < c, wt x = 0 := by
    intro x hx
    simp only [hwt]
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hac.le), zero_mul]
  have hwtd : ∀ x, d < x → wt x = 0 := by
    intro x hx
    simp only [hwt]
    rw [Real.smoothTransition.zero_of_nonpos (x := (d - x) / (d - b))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hdb.le), mul_zero]
  have hcd : c ≤ d := by linarith
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := c) (b := d)).exists_bound_of_continuousOn
    (continuous_iteratedDeriv' hwts k).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB c (left_mem_Icc.2 hcd))
  refine ⟨B * (d - c) + 1, by
    have := mul_nonneg hB0 (sub_nonneg.2 hcd); linarith, fun v M hv hM hsign => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM c (left_mem_Icc.2 hcd))
  have hI : |∫ x in c..d, wt x * iteratedDeriv k v x| ≤ B * (d - c) * M := by
    rw [integral_mul_iteratedDeriv hwts hwtc hwtd k v hv, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B * M) fun x hx => ?_).trans ?_
    · rw [uIoc_of_le hcd] at hx
      have hx' : x ∈ Icc c d := Ioc_subset_Icc_self hx
      rw [norm_mul, Real.norm_eq_abs (v x)]
      exact mul_le_mul (hB x hx') (hM x hx') (abs_nonneg _) hB0
    · rw [abs_of_nonneg (sub_nonneg.2 hcd)]
      exact le_of_eq (by ring)
  have key : ∀ w : ℝ → ℝ, Continuous w → (∀ x ∈ Icc c d, 0 ≤ w x) →
      ∫ x in a..b, w x ≤ ∫ x in c..d, wt x * w x := by
    intro w hw h0
    have h1 : ∫ x in a..b, w x = ∫ x in a..b, wt x * w x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hab] at hx
      simp only [hwt1 x hx, one_mul]
    rw [h1]
    refine intervalIntegral.integral_mono_interval hca.le hab hbd.le ?_
      ((hwts.continuous.mul hw).intervalIntegrable _ _)
    refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
    exact mul_nonneg (hwt0 x) (h0 x (Ioc_subset_Icc_self hx))
  have hsub : Icc a b ⊆ Icc c d := Icc_subset_Icc hca.le hbd.le
  have hfinal : ∫ x in a..b, |iteratedDeriv k v x| ≤ |∫ x in c..d, wt x * iteratedDeriv k v x| := by
    rcases hsign with h | h
    · have e : ∫ x in a..b, |iteratedDeriv k v x| = ∫ x in a..b, iteratedDeriv k v x := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le hab] at hx
        exact abs_of_nonneg (h x (hsub hx))
      rw [e]
      exact (key _ (continuous_iteratedDeriv' hv k) h).trans (le_abs_self _)
    · have e : ∫ x in a..b, |iteratedDeriv k v x| = ∫ x in a..b, -iteratedDeriv k v x := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le hab] at hx
        exact abs_of_nonpos (h x (hsub hx))
      rw [e]
      refine (key _ (continuous_iteratedDeriv' hv k).neg fun x hx => neg_nonneg.2 (h x hx)).trans ?_
      simp only [Pi.neg_apply, mul_neg, intervalIntegral.integral_neg]
      exact neg_le_abs _
  refine hfinal.trans (hI.trans ?_)
  nlinarith

lemma iteratedDeriv_polynomial (Q : ℝ[X]) (i : ℕ) :
    iteratedDeriv i (fun x => Q.eval x) = fun x => (derivative^[i] Q).eval x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [Polynomial.deriv, Function.iterate_succ_apply']

/-- Rolle: between `m + 1` zeros of a function lie `m` zeros of its derivative. -/
lemma exists_zeros_deriv {v v' : ℝ → ℝ} (hv : ∀ x, HasDerivAt v (v' x) x) {a b : ℝ}
    {s : Finset ℝ} {m : ℕ} (hs : s.card = m + 1) (hsub : ∀ x ∈ s, x ∈ Icc a b)
    (h0 : ∀ x ∈ s, v x = 0) :
    ∃ t : Finset ℝ, t.card = m ∧ (∀ x ∈ t, x ∈ Icc a b) ∧ ∀ x ∈ t, v' x = 0 := by
  set e := s.orderEmbOfFin hs with he
  have hmem : ∀ j, e j ∈ s := fun j => s.orderEmbOfFin_mem hs j
  have H : ∀ j : Fin m, ∃ c ∈ Ioo (e j.castSucc) (e j.succ), v' c = 0 := by
    intro j
    refine exists_hasDerivAt_eq_zero (e.strictMono j.castSucc_lt_succ)
      (continuous_iff_continuousAt.2 fun x => (hv x).continuousAt).continuousOn ?_ fun x _ => hv x
    rw [h0 _ (hmem _), h0 _ (hmem _)]
  choose c hc hc0 using H
  have hmono : StrictMono c := by
    intro i j hij
    have h1 : e i.succ ≤ e j.castSucc := e.monotone (Fin.succ_le_castSucc_iff.2 hij)
    exact (hc i).2.trans (h1.trans_lt (hc j).1)
  refine ⟨Finset.univ.image c, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨(hsub _ (hmem _)).1.trans (hc j).1.le, (hc j).2.le.trans (hsub _ (hmem _)).2⟩
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
    exact hc0 j

/-- Intermediate derivatives are bounded by the function and its `k`-th derivative. -/
lemma exists_intermediate_bound {k : ℕ} (hk : k ≠ 0) {a b : ℝ} (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ℝ → ℝ) (M N : ℝ), ContDiff ℝ ∞ u → (∀ x ∈ Icc a b, |u x| ≤ M) →
      ∫ x in a..b, |iteratedDeriv k u x| ≤ N → ∀ i < k, ∀ x ∈ Icc a b,
        |iteratedDeriv i u x| ≤ C * (M + N) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  set t : ℕ → ℝ := fun j => a + j * ((b - a) / k) with ht
  have hstep : 0 < (b - a) / k := div_pos (sub_pos.2 hab) hk0
  have htinj : Function.Injective t := by
    intro i j h
    simpa [ht, hstep.ne'] using h
  have htmem : ∀ j ∈ range k, t j ∈ Icc a b := by
    intro j hj
    have hj' : (j : ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.1 hj).le
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hstep.le), ?_⟩
    have := mul_le_mul_of_nonneg_right hj' hstep.le
    rw [mul_div_cancel₀ _ hk0.ne'] at this
    simp only [ht]; linarith
  set ℓ : ℕ → ℝ[X] := fun j => Lagrange.basis (range k) t j with hℓ
  have hbd : ∀ j i : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Icc a b, |(derivative^[i] (ℓ j)).eval x| ≤ B := by
    intro j i
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      (derivative^[i] (ℓ j)).continuous.continuousOn
    exact ⟨max B 0, le_max_right _ _, fun x hx => (hB x hx).trans (le_max_left _ _)⟩
  choose B hB0 hB using hbd
  set S := ∑ i ∈ range k, ∑ j ∈ range k, B j i with hS
  set P := ∑ i ∈ range k, (b - a) ^ i with hP
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hB0 j i
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun i _ => pow_nonneg (sub_nonneg.2 hab.le) _
  refine ⟨S + P + 1, by positivity, fun u M N hu hM hN i hi x hx => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a (left_mem_Icc.2 hab.le))
  have hN0 : 0 ≤ N :=
    (intervalIntegral.integral_nonneg hab.le fun _ _ => abs_nonneg _).trans hN
  set Q : ℝ[X] := ∑ j ∈ range k, C (u (t j)) * ℓ j with hQ
  have hQd : Q.degree < k := by
    have h1 := Lagrange.degree_interpolate_lt (s := range k) (v := t) (fun j => u (t j))
      htinj.injOn
    rw [Finset.card_range] at h1
    simpa [Lagrange.interpolate_apply, hQ, hℓ] using h1
  have hQnode : ∀ j ∈ range k, Q.eval (t j) = u (t j) := by
    intro j hj
    have h1 := Lagrange.eval_interpolate_at_node (s := range k) (v := t) (fun j => u (t j))
      htinj.injOn hj
    simpa [Lagrange.interpolate_apply, hQ, hℓ] using h1
  have hQs : ContDiff ℝ ∞ fun x => Q.eval x := by
    simp only [Q.eval_eq_sum_range]
    exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_id.pow i)
  set v : ℝ → ℝ := fun x => u x - Q.eval x with hv
  have hvs : ContDiff ℝ ∞ v := hu.sub hQs
  have hvi : ∀ i y, iteratedDeriv i v y
      = iteratedDeriv i u y - (derivative^[i] Q).eval y := by
    intro i y
    rw [hv, iteratedDeriv_fun_sub (hu.of_le (by exact_mod_cast le_top)).contDiffAt
      (hQs.of_le (by exact_mod_cast le_top)).contDiffAt, iteratedDeriv_polynomial]
  have hQk : derivative^[k] Q = 0 := by
    rcases eq_or_ne Q 0 with h | h
    · simp [h]
    · exact iterate_derivative_eq_zero ((natDegree_lt_iff_degree_lt h).2 hQd)
  have hzeros : ∀ i < k, ∃ s : Finset ℝ, s.card = k - i ∧ (∀ x ∈ s, x ∈ Icc a b) ∧
      ∀ x ∈ s, iteratedDeriv i v x = 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨(range k).image t, ?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ htinj, Finset.card_range, Nat.sub_zero]
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
        exact htmem j hj
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
        simp [hv, hQnode j hj]
    | succ i ih =>
      intro hi
      obtain ⟨s, h1, h2, h3⟩ := ih (by omega)
      exact exists_zeros_deriv (hasDerivAt_iteratedDeriv hvs i)
        (show s.card = (k - (i + 1)) + 1 by omega) h2 h3
  have hint : ∀ i < k, ∀ y ∈ Icc a b, ∃ z ∈ Icc a b,
      iteratedDeriv i v y = ∫ w in z..y, iteratedDeriv (i + 1) v w := by
    intro i hi y _
    obtain ⟨s, h1, h2, h3⟩ := hzeros i hi
    obtain ⟨z, hz⟩ := Finset.card_pos.1 (show 0 < s.card by omega)
    refine ⟨z, h2 z hz, ?_⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun w _ => hasDerivAt_iteratedDeriv hvs i w)
      ((continuous_iteratedDeriv' hvs _).intervalIntegrable _ _), h3 z hz, sub_zero]
  have hsmall : ∀ m < k, ∀ y ∈ Icc a b,
      |iteratedDeriv (k - 1 - m) v y| ≤ (b - a) ^ m * N := by
    intro m
    induction m with
    | zero =>
      intro _ y hy
      obtain ⟨z, hz, h⟩ := hint (k - 1) (by omega) y hy
      rw [Nat.sub_zero, h, show k - 1 + 1 = k by omega, pow_zero, one_mul]
      have e : iteratedDeriv k v = iteratedDeriv k u := by
        funext w
        rw [hvi, hQk, eval_zero, sub_zero]
      rw [e]
      have hi := (continuous_iteratedDeriv' hu k).abs.intervalIntegrable (μ := volume) a b
      refine le_trans ?_ hN
      rw [intervalIntegral.integral_of_le hab.le, ← Real.norm_eq_abs,
        intervalIntegral.norm_integral_eq_norm_integral_uIoc]
      refine (norm_integral_le_integral_norm _).trans ?_
      simp only [Real.norm_eq_abs]
      refine setIntegral_mono_set hi.1 (ae_of_all _ fun _ => abs_nonneg _) ?_
      exact (uIoc_subset_uIcc.trans (uIcc_subset_Icc hz hy)).eventuallyLE.trans
        Ioc_ae_eq_Icc.symm.le
    | succ m ih =>
      intro hm y hy
      obtain ⟨z, hz, h⟩ := hint (k - 1 - (m + 1)) (by omega) y hy
      rw [h, show k - 1 - (m + 1) + 1 = k - 1 - m by omega, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := (b - a) ^ m * N) fun w hw => ?_).trans ?_
      · rw [Real.norm_eq_abs]
        exact ih (by omega) w (uIcc_subset_Icc hz hy (uIoc_subset_uIcc hw))
      · have h1 : |y - z| ≤ b - a := by
          rw [abs_le]
          exact ⟨by linarith [hy.1, hz.2], by linarith [hy.2, hz.1]⟩
        refine (mul_le_mul_of_nonneg_left h1
          (mul_nonneg (pow_nonneg (sub_nonneg.2 hab.le) _) hN0)).trans (le_of_eq ?_)
        ring
  have h1 : |iteratedDeriv i v x| ≤ P * N := by
    have h2 := hsmall (k - 1 - i) (by omega) x hx
    rw [show k - 1 - (k - 1 - i) = i by omega] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ hN0)
    exact Finset.single_le_sum (f := fun i => (b - a) ^ i)
      (fun i _ => pow_nonneg (sub_nonneg.2 hab.le) _) (Finset.mem_range.2 (by omega))
  have h3 : |(derivative^[i] Q).eval x| ≤ S * M := by
    have e : (derivative^[i] Q).eval x =
        ∑ j ∈ range k, u (t j) * (derivative^[i] (ℓ j)).eval x := by
      rw [hQ, iterate_derivative_sum, eval_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [iterate_derivative_C_mul, eval_mul, eval_C]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h4 : ∀ j ∈ range k, |u (t j) * (derivative^[i] (ℓ j)).eval x| ≤ M * B j i := by
      intro j hj
      rw [abs_mul]
      exact mul_le_mul (hM _ (htmem j hj)) (hB j i x hx) (abs_nonneg _) hM0
    refine (Finset.sum_le_sum h4).trans ?_
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ∑ j ∈ range k, B j i)
      (fun i _ => Finset.sum_nonneg fun j _ => hB0 j i) (Finset.mem_range.2 hi)) hM0
  have h5 : iteratedDeriv i u x = iteratedDeriv i v x + (derivative^[i] Q).eval x := by
    rw [hvi]; ring
  rw [h5]
  refine (abs_add_le _ _).trans ((add_le_add h1 h3).trans ?_)
  nlinarith [mul_nonneg hS0 hN0, mul_nonneg hP0 hM0]

end ErdosReddyRational
