import Conjectures.ErdosReddyRational.Cutoff

/-!
# Theorem 2: derivative bounds on one interval

`exists_deriv_bounds`: for an entire `f` with `‖f z‖ ≤ exp (A (1 + ‖z‖ ^ ρ))` and
`f - L = O(x ^ (-α))` on the ray, whose `k`-th derivative (`k ≥ 1`) keeps one weak sign far out,
the `L¹` norms on `[1/2, 2]` of the derivatives of `s ↦ f (T s) - L` are `O(T ^ (-α))` up to order
`k` and `O(T ^ (ρ - α))` at order `k + 1`.
-/

open Set MeasureTheory Polynomial Finset Filter
open scoped ContDiff Topology ENNReal

namespace ErdosReddyRational

set_option maxHeartbeats 1000000 in
-- one long chain of estimates
/-- The bounds (17) on the derivatives of `s ↦ f (T s) - L`. -/
lemma exists_deriv_bounds {f : ℂ → ℂ} (hf : Differentiable ℂ f) {ρ α L A C0 X0 x0 : ℝ}
    (hρ : 0 < ρ) (hα : 0 < α) {k : ℕ} (hk : k ≠ 0) (hA : 0 ≤ A)
    (hgrowth : ∀ z, ‖f z‖ ≤ Real.exp (A * (1 + ‖z‖ ^ ρ)))
    (hlim : ∀ x : ℝ, X0 ≤ x → |(f x).re - L| ≤ C0 * x ^ (-α))
    (hsign : (∀ x : ℝ, x0 ≤ x → 0 ≤ iteratedDeriv k (fun t : ℝ => (f t).re) x) ∨
      (∀ x : ℝ, x0 ≤ x → iteratedDeriv k (fun t : ℝ => (f t).re) x ≤ 0)) :
    ∃ C T1 : ℝ, 0 < C ∧ 1 ≤ T1 ∧ ∀ T : ℝ, T1 ≤ T →
      (∀ s ∈ Icc (1 / 4 : ℝ) 3, |(f (T * s : ℝ)).re - L| ≤ C * T ^ (-α)) ∧
      (∀ i ≤ k, ∫ s in (1 / 2 : ℝ)..2,
        |iteratedDeriv i (fun t : ℝ => (f (T * t : ℝ)).re - L) s| ≤ C * T ^ (-α)) ∧
      ∫ s in (1 / 2 : ℝ)..2,
        |iteratedDeriv (k + 1) (fun t : ℝ => (f (T * t : ℝ)).re - L) s| ≤ C * T ^ (ρ - α) := by
  set F : ℝ → ℝ := fun t => (f t).re with hF
  have hFs : ContDiff ℝ ∞ F := contDiff_re hf
  set M0 := (max C0 0 + 1) * (8 : ℝ) ^ α with hM0
  have h8α : (0 : ℝ) < 8 ^ α := by positivity
  have hM00 : 0 < M0 := by
    have : 0 ≤ max C0 0 := le_max_right _ _
    positivity
  obtain ⟨C1, hC10, hC1⟩ := exists_signed_bound k (c := 1 / 8) (a := 1 / 4) (b := 3) (d := 4)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C2, hC20, hC2⟩ := exists_intermediate_bound hk (a := 1 / 4) (b := 3) (by norm_num)
  set C6 := A + A * (32 : ℝ) ^ ρ + |L| + Real.log ((k + 1).factorial) + α / ρ with hC6
  have h32 : (0 : ℝ) < 32 ^ ρ := by positivity
  have hfac : 0 ≤ Real.log ((k + 1).factorial) := Real.log_natCast_nonneg _
  have hαρ : 0 ≤ α / ρ := (div_pos hα hρ).le
  have hC60 : 0 ≤ C6 := by
    have := mul_nonneg hA h32.le
    have := abs_nonneg L
    rw [hC6]; linarith
  set C3 := 60 * (C6 + 2) * (C1 * M0 + 3) + 2 with hC3
  set Cf := M0 + C1 * M0 + C2 * (M0 + C1 * M0) * 2 + C3 with hC
  have hC30 : 0 ≤ C3 := by rw [hC3]; positivity
  have hC1M : 0 ≤ C1 * M0 := by positivity
  have hC2M : 0 ≤ C2 * (M0 + C1 * M0) := by positivity
  refine ⟨Cf, max 1 (max (8 * X0) (8 * x0)), by rw [hC]; linarith, le_max_left _ _,
    fun T hT => ?_⟩
  have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT
  have hTX : 8 * X0 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hTx : 8 * x0 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT0 : 0 < T := by linarith
  set Ta := T ^ (-α) with hTa
  have hTa0 : 0 < Ta := Real.rpow_pos_of_pos hT0 _
  set u : ℝ → ℝ := fun t => (f (T * t : ℝ)).re - L with hu
  have hus : ContDiff ℝ ∞ u :=
    (hFs.comp (contDiff_const.mul contDiff_id)).sub contDiff_const
  have huM : ∀ s ∈ Icc (1 / 8 : ℝ) 4, |u s| ≤ M0 * Ta := by
    intro s hs
    have h1 : T / 8 ≤ T * s := by
      have := mul_le_mul_of_nonneg_left hs.1 hT0.le
      linarith
    have h2 := hlim (T * s) (le_trans (by linarith) h1)
    have h3 : (T * s) ^ (-α) ≤ (T / 8) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    have h4 : (T / 8) ^ (-α) = 8 ^ α * Ta := by
      rw [Real.div_rpow hT0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8),
        div_inv_eq_mul, mul_comm]
    have h5 : (0 : ℝ) ≤ (T * s) ^ (-α) := Real.rpow_nonneg
      (le_trans (by positivity) h1) _
    refine h2.trans ((mul_le_mul_of_nonneg_right ((le_max_left C0 0).trans
      (le_add_of_nonneg_right zero_le_one)) h5).trans ?_)
    rw [hM0, mul_assoc, ← h4]
    refine mul_le_mul_of_nonneg_left h3 ?_
    have : 0 ≤ max C0 0 := le_max_right _ _
    linarith
  -- derivatives of `u`
  have huD : ∀ i, i ≠ 0 → ∀ s, iteratedDeriv i u s = T ^ i * iteratedDeriv i F (T * s) := by
    intro i hi s
    have e : u = fun t => -L + F (T * t) := by
      funext t; simp only [hu, hF]; ring
    rw [e, iteratedDeriv_const_add (Nat.pos_of_ne_zero hi),
      iteratedDeriv_comp_const_mul (hFs.of_le (by exact_mod_cast le_top))]
  have husign : (∀ s ∈ Icc (1 / 8 : ℝ) 4, 0 ≤ iteratedDeriv k u s) ∨
      (∀ s ∈ Icc (1 / 8 : ℝ) 4, iteratedDeriv k u s ≤ 0) := by
    have hx : ∀ s ∈ Icc (1 / 8 : ℝ) 4, x0 ≤ T * s := fun s hs => by
      have := mul_le_mul_of_nonneg_left hs.1 hT0.le
      linarith
    have hTk : (0 : ℝ) ≤ T ^ k := by positivity
    rcases hsign with h | h
    · exact Or.inl fun s hs => by
        rw [huD k hk]; exact mul_nonneg hTk (h _ (hx s hs))
    · exact Or.inr fun s hs => by
        rw [huD k hk]; exact mul_nonpos_of_nonneg_of_nonpos hTk (h _ (hx s hs))
  have hk1 : ∫ s in (1 / 4 : ℝ)..3, |iteratedDeriv k u s| ≤ C1 * M0 * Ta := by
    rw [mul_assoc]
    exact hC1 u (M0 * Ta) hus huM husign
  have hsub : Icc (1 / 4 : ℝ) 3 ⊆ Icc (1 / 8) 4 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hint : ∀ i, IntervalIntegrable (fun s => |iteratedDeriv i u s|) volume (1 / 4) 3 :=
    fun i => (continuous_iteratedDeriv' hus i).abs.intervalIntegrable _ _
  have hmono : ∀ i, ∫ s in (1 / 2 : ℝ)..2, |iteratedDeriv i u s|
      ≤ ∫ s in (1 / 4 : ℝ)..3, |iteratedDeriv i u s| := fun i =>
    intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
      (ae_of_all _ fun _ => abs_nonneg _) (hint i)
  refine ⟨fun s hs => ?_, fun i hi => ?_, ?_⟩
  · refine (huM s (hsub hs)).trans (mul_le_mul_of_nonneg_right ?_ hTa0.le)
    rw [hC]; linarith
  · rcases lt_or_eq_of_le hi with hi | rfl
    · have h1 : ∀ s ∈ Icc (1 / 4 : ℝ) 3,
          |iteratedDeriv i u s| ≤ C2 * (M0 + C1 * M0) * Ta := by
        intro s hs
        have h2 := hC2 u (M0 * Ta) (C1 * M0 * Ta) hus (fun x hx => huM x (hsub hx)) hk1 i hi s hs
        refine h2.trans (le_of_eq (by ring))
      have h3 : ∫ s in (1 / 2 : ℝ)..2, |iteratedDeriv i u s|
          ≤ ∫ _ in (1 / 2 : ℝ)..2, C2 * (M0 + C1 * M0) * Ta :=
        intervalIntegral.integral_mono_on (by norm_num)
          ((continuous_iteratedDeriv' hus i).abs.intervalIntegrable _ _)
          intervalIntegrable_const fun s hs => h1 s ⟨le_trans (by norm_num) hs.1,
            hs.2.trans (by norm_num)⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at h3
      refine h3.trans ?_
      have h4 : C2 * (M0 + C1 * M0) * 2 ≤ Cf := by rw [hC]; linarith
      have h5 := mul_le_mul_of_nonneg_right h4 hTa0.le
      have h6 := mul_nonneg hC2M hTa0.le
      nlinarith
    · refine (hmono i).trans (hk1.trans (mul_le_mul_of_nonneg_right ?_ hTa0.le))
      rw [hC]; linarith
  -- the `(k+1)`-st derivative through a polynomial approximation and (18)
  set G : ℂ → ℂ := fun z => f (T * z) - L with hG
  have hGd : Differentiable ℂ G := (hf.comp (differentiable_id.const_mul _)).sub_const _
  set Mw := Real.exp (A * (1 + (T * 32) ^ ρ)) + |L| with hMw
  have hGM : ∀ z : ℂ, ‖z‖ = 32 → ‖G z‖ ≤ Mw := by
    intro z hz
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine add_le_add ((hgrowth _).trans (le_of_eq ?_)) le_rfl
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hT0.le, hz]
  obtain ⟨a, _, htail⟩ := taylor_tail hGd (by norm_num : (0 : ℝ) < 32) hGM
  set Tr := T ^ ρ with hTr
  have hTr1 : 1 ≤ Tr := Real.one_le_rpow hT1 hρ.le
  set m := ⌈C6 * Tr⌉₊ with hm
  have hm1 : C6 * Tr ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) ≤ (C6 + 1) * Tr := by
    have := Nat.ceil_lt_add_one (show 0 ≤ C6 * Tr by positivity)
    rw [hm]; nlinarith
  set Pc : ℂ[X] := ∑ j ∈ range (m + 1), C (a j) * X ^ j with hPc
  have hPe : ∀ z : ℂ, Pc.eval z = ∑ j ∈ range (m + 1), a j * z ^ j := by
    intro z
    rw [hPc, eval_finsetSum]
    simp
  set E : ℂ → ℂ := fun z => G z - Pc.eval z with hE
  have hEd : Differentiable ℂ E := hGd.sub Pc.differentiable
  have herr : (k + 1).factorial * (Mw * (1 / 4) ^ m) ≤ Ta := by
    have h1 : Mw ≤ Real.exp ((A + A * 32 ^ ρ + |L|) * Tr) := by
      have h2 : Mw ≤ Real.exp (A * (1 + (T * 32) ^ ρ) + |L|) := by
        rw [hMw, Real.exp_add]
        have h3 : 1 ≤ Real.exp (A * (1 + (T * 32) ^ ρ)) := Real.one_le_exp (by positivity)
        have h4 := Real.add_one_le_exp |L|
        nlinarith [abs_nonneg L]
      refine h2.trans (Real.exp_le_exp.2 ?_)
      rw [Real.mul_rpow hT0.le (by norm_num), ← hTr]
      nlinarith [mul_le_mul_of_nonneg_left hTr1 hA,
        mul_le_mul_of_nonneg_left hTr1 (abs_nonneg L)]
    have h5 : ((k + 1).factorial : ℝ) ≤ Real.exp (Real.log ((k + 1).factorial) * Tr) := by
      have hf : (0 : ℝ) < (k + 1).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
      conv_lhs => rw [← Real.exp_log hf]
      exact Real.exp_le_exp.2 (le_mul_of_one_le_right hfac hTr1)
    have h6 : (1 / 4 : ℝ) ^ m ≤ Real.exp (-(C6 * Tr)) := by
      have h7 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
      refine (pow_le_pow_left₀ (by norm_num) h7 m).trans ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by linarith)
    have h8 : Real.exp (-(α / ρ * Tr)) ≤ Ta := by
      rw [hTa, Real.rpow_def_of_pos hT0]
      refine Real.exp_le_exp.2 ?_
      have h9 := Real.log_le_rpow_div hT0.le hρ
      rw [← hTr] at h9
      have h10 := mul_le_mul_of_nonneg_left h9 hα.le
      have e : α * (Tr / ρ) = α / ρ * Tr := by ring
      linarith
    refine le_trans (mul_le_mul h5 (mul_le_mul h1 h6 (by positivity) (Real.exp_pos _).le)
      (mul_nonneg (by positivity) (by positivity)) (Real.exp_pos _).le) (le_trans ?_ h8)
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 (le_of_eq ?_)
    rw [hC6]; ring
  have hcauchy : ∀ i, k ≤ i → i ≤ k + 1 → ∀ s ∈ Icc (1 / 4 : ℝ) 3,
      |(iteratedDeriv i E s).re| ≤ Ta := by
    intro i _ hi s hs
    refine (Complex.abs_re_le_norm _).trans ?_
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i one_pos
      hEd.diffContOnCl (c := (s : ℂ)) (C := Mw * (1 / 4) ^ m) (fun z hz => by
        have h2 : ‖z‖ ≤ 32 / 4 := by
          have h3 : ‖z - s‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
          have h4 := norm_le_norm_add_norm_sub' z (s : ℂ)
          rw [Complex.norm_real, Real.norm_of_nonneg (le_trans (by norm_num) hs.1)] at h4
          linarith [hs.2]
        have h5 := htail m z h2
        rwa [hE, show (fun z => G z - Pc.eval z) z = G z - Pc.eval z from rfl, hPe])
    rw [one_pow, div_one] at h1
    refine h1.trans (le_trans ?_ herr)
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.factorial_le hi)) ?_
    have : 0 ≤ Mw := (norm_nonneg _).trans (hGM 32 (by simp))
    positivity
  set Q : ℝ[X] := truncPoly a m with hQ
  have hQd : Q.natDegree ≤ m := natDegree_truncPoly_le _ _
  have hres : ∀ t : ℝ, (E t).re = u t - Q.eval t := by
    intro t
    have h := re_sub_truncPoly G a m t
    have e : G t = (u t : ℂ) + ((f (T * t : ℝ)).im : ℂ) * Complex.I := by
      have h2 : G t = f (T * t : ℝ) - L := by simp [hG]
      rw [h2]
      apply Complex.ext <;> simp [hu]
    have h3 : (G t).re = u t := by rw [e]; simp
    rw [h3] at h
    simp only [hE]
    rw [hPe]
    exact h
  have hdiff : ∀ (i : ℕ) (s : ℝ), (iteratedDeriv i E s).re
      = iteratedDeriv i u s - (derivative^[i] Q).eval s := by
    intro i s
    have hQs : ContDiff ℝ ∞ fun x => Q.eval x := by
      simp only [Q.eval_eq_sum_range]
      exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_id.pow i)
    rw [← iteratedDeriv_re hEd i s, show (fun t : ℝ => (E t).re) = fun t => u t - Q.eval t from
      funext hres, iteratedDeriv_fun_sub (hus.of_le (by exact_mod_cast le_top)).contDiffAt
      (hQs.of_le (by exact_mod_cast le_top)).contDiffAt, iteratedDeriv_polynomial]
  set Qk : ℝ[X] := derivative^[k] Q with hQk
  have hQkd : Qk.natDegree ≤ m :=
    (natDegree_iterate_derivative _ _).trans ((Nat.sub_le _ _).trans hQd)
  have hQk1 : derivative^[k + 1] Q = derivative Qk := Function.iterate_succ_apply' _ _ _
  have hIQ : ∫ s in (1 / 4 : ℝ)..3, |Qk.eval s| ≤ (C1 * M0 + 3) * Ta := by
    have h1 : ∫ s in (1 / 4 : ℝ)..3, |Qk.eval s|
        ≤ ∫ s in (1 / 4 : ℝ)..3, (|iteratedDeriv k u s| + Ta) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (Qk.continuous.abs.intervalIntegrable _ _) ((hint k).add intervalIntegrable_const)
        fun s hs => ?_
      have h2 := hcauchy k le_rfl (Nat.le_succ _) s hs
      rw [hdiff] at h2
      have h3 := abs_sub_abs_le_abs_sub (Qk.eval s) (iteratedDeriv k u s)
      rw [abs_sub_comm] at h3
      linarith
    rw [intervalIntegral.integral_add (hint k) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at h1
    nlinarith
  have h18 := interior_bernstein Qk m hQkd
  have hfin : ∫ s in (1 / 2 : ℝ)..2, |iteratedDeriv (k + 1) u s|
      ≤ ∫ s in (1 / 2 : ℝ)..2, (|(derivative Qk).eval s| + Ta) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_iteratedDeriv' hus _).abs.intervalIntegrable _ _)
      (((derivative Qk).continuous.abs.intervalIntegrable _ _).add intervalIntegrable_const)
      fun s hs => ?_
    have h2 := hcauchy (k + 1) (Nat.le_succ _) le_rfl s
      ⟨le_trans (by norm_num) hs.1, hs.2.trans (by norm_num)⟩
    rw [hdiff, hQk1] at h2
    have h3 := abs_sub_abs_le_abs_sub (iteratedDeriv (k + 1) u s) ((derivative Qk).eval s)
    linarith
  rw [intervalIntegral.integral_add ((derivative Qk).continuous.abs.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at hfin
  have hTρα : T ^ (ρ - α) = Tr * Ta := by
    rw [sub_eq_add_neg, Real.rpow_add hT0]
  rw [hTρα]
  have h19 : (60 : ℝ) * (m + 1) ≤ 60 * (C6 + 2) * Tr := by nlinarith
  have h20 : ∫ s in (1 / 2 : ℝ)..2, |(derivative Qk).eval s|
      ≤ 60 * (C6 + 2) * Tr * ((C1 * M0 + 3) * Ta) :=
    h18.trans (mul_le_mul h19 hIQ (intervalIntegral.integral_nonneg (by norm_num)
      fun _ _ => abs_nonneg _) (by positivity))
  have h21 : (2 - 1 / 2 : ℝ) * Ta ≤ 2 * (Tr * Ta) := by
    nlinarith [mul_le_mul_of_nonneg_right hTr1 hTa0.le]
  have h22 : C3 ≤ Cf := by rw [hC]; linarith
  have h23 := mul_le_mul_of_nonneg_right h22 (mul_nonneg (le_trans zero_le_one hTr1) hTa0.le)
  refine hfin.trans (le_trans (add_le_add h20 h21) (le_trans (le_of_eq ?_) h23))
  rw [hC3]; ring

end ErdosReddyRational
