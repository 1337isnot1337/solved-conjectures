import Conjectures.VolterraValues.Entire
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# One sequence, by elementary means

Section 6 of the written proof: an entire function of two variables that has no zeros in the
second variable for the parameters in a null sequence, and has a zero for the parameter `1`.
-/

open Set Metric Filter Topology

namespace VolterraValues

/-- Approximation by polynomials on a smaller disc. -/
lemma exists_polynomial_near {g : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hg : DifferentiableOn ℂ g (closedBall 0 (r + 1))) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Polynomial ℂ, ∀ u, ‖u‖ ≤ r → ‖q.eval u - g u‖ ≤ ε := by
  lift r to NNReal using hr
  have h1 := hg.hasFPowerSeriesOnBall (R := r + 1) (by positivity)
  have h2 := h1.tendstoUniformlyOn' (r' := r + 1 / 2) (by
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]; push_cast; linarith)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 h2 ε hε).exists
  refine ⟨∑ k ∈ Finset.range n, Polynomial.C ((cauchyPowerSeries g 0 (r + 1)).coeff k) *
    Polynomial.X ^ k, fun u hu => ?_⟩
  have h3 := hn u (mem_ball_zero_iff.2 (by push_cast; linarith))
  rw [dist_comm, dist_eq_norm, sub_zero, FormalMultilinearSeries.partialSum] at h3
  refine le_trans (le_of_eq ?_) h3.le
  congr 2
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul, mul_comm]
  simp

/-- The properties that are kept during the construction. The set `Z` contains the parameters
that have been treated. -/
structure Good (F : ℂ × ℂ → ℂ) (Z : Finset ℂ) : Prop where
  diff : Differentiable ℂ F
  at_zero : ∀ z, F (z, 0) = 1
  param_zero : ∀ u, F (0, u) = 1
  param_one : ∀ u, F (1, u) = 1 - u
  exp_form : ∀ w ∈ Z, ∃ q : Polynomial ℂ, ∀ u, F (w, u) = Complex.exp (q.eval u)
  zero_notMem : (0 : ℂ) ∉ Z
  one_notMem : (1 : ℂ) ∉ Z

/-- One step of the construction. -/
lemma Good.step {F : ℂ × ℂ → ℂ} {Z : Finset ℂ} (h : Good F Z) (n : ℕ) :
    ∃ (F' : ℂ × ℂ → ℂ) (w : ℂ), Good F' (insert w Z) ∧ w ∉ Z ∧ ‖w‖ < 1 / ((n : ℝ) + 1) ∧
      (∀ z ∈ Z, ∀ u, F' (z, u) = F (z, u)) ∧
      ∀ z u : ℂ, ‖z‖ ≤ n → ‖u‖ ≤ n → ‖F' (z, u) - F (z, u)‖ ≤ (1 / 2) ^ n := by
  -- the new point
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ u ∈ closedBall (0 : ℂ) (n + 1), ‖F (z, u) - 1‖ < 1 / 2 := by
    refine (isCompact_closedBall (0 : ℂ) _).eventually_forall_of_forall_eventually fun u _ => ?_
    have hc : ContinuousAt (fun p : ℂ × ℂ => ‖F p - 1‖) (0, u) :=
      (h.diff.continuous.sub continuous_const).norm.continuousAt
    exact hc.eventually_lt_const (by beta_reduce; rw [h.param_zero]; norm_num)
  have hfin : ∀ᶠ z in 𝓝 (0 : ℂ), z ∉ (insert 1 Z : Finset ℂ) := by
    refine (Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds ?_
    simp [h.zero_notMem]
  have hsmall : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < 1 / ((n : ℝ) + 1) := by
    have := ball_mem_nhds (0 : ℂ) (by positivity : 0 < 1 / ((n : ℝ) + 1))
    filter_upwards [this] with z hz using mem_ball_zero_iff.1 hz
  obtain ⟨w, ⟨⟨hw1, hw2⟩, hw3⟩, hw0⟩ : ∃ w, (((∀ u ∈ closedBall (0 : ℂ) (n + 1),
      ‖F (w, u) - 1‖ < 1 / 2) ∧ w ∉ (insert 1 Z : Finset ℂ)) ∧ ‖w‖ < 1 / ((n : ℝ) + 1)) ∧ w ≠ 0 := by
    have h1 := ((hnear.and hfin).and hsmall).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))
    exact (h1.and self_mem_nhdsWithin).exists
  have hw1' : w ≠ 1 := fun h => hw2 (h ▸ Finset.mem_insert_self _ _)
  have hwZ : w ∉ Z := fun h => hw2 (Finset.mem_insert_of_mem h)
  have hFw : Differentiable ℂ fun u => F (w, u) := h.diff.comp (by fun_prop)
  -- the logarithm and its polynomial approximation
  have hslit : ∀ u ∈ closedBall (0 : ℂ) (n + 1), F (w, u) ∈ Complex.slitPlane := fun u hu => by
    have := Complex.mem_slitPlane_of_norm_lt_one ((hw1 u hu).trans (by norm_num))
    rwa [add_sub_cancel] at this
  have hlog : DifferentiableOn ℂ (fun u => Complex.log (F (w, u))) (closedBall 0 (n + 1)) :=
    hFw.differentiableOn.clog hslit
  -- the interpolating factor
  set P : ℂ → ℂ := fun z => z * (z - 1) * ∏ a ∈ Z, (z - a) with hP
  have hPd : Differentiable ℂ P := by
    refine Differentiable.fun_mul (by fun_prop) ?_
    exact Differentiable.fun_finsetProd fun a _ => by fun_prop
  have hPw : P w ≠ 0 := mul_ne_zero (mul_ne_zero hw0 (sub_ne_zero.2 hw1'))
    (Finset.prod_ne_zero_iff.2 fun a ha => sub_ne_zero.2 fun h => hwZ (h ▸ ha))
  have hP0 : P 0 = 0 := by simp [hP]
  have hP1 : P 1 = 0 := by simp [hP]
  have hPZ : ∀ a ∈ Z, P a = 0 := fun a ha =>
    mul_eq_zero_of_right _ (Finset.prod_eq_zero ha (sub_self a))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) n).exists_bound_of_continuousOn
    (hPd.continuous.div_const (P w)).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self (Nat.cast_nonneg n)))
  set η := min 1 ((1 / 2) ^ n / (6 * (1 + M))) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : 6 * η * (1 + M) ≤ (1 / 2) ^ n := by
    have := min_le_right 1 ((1 / 2 : ℝ) ^ n / (6 * (1 + M)))
    rw [← hη, le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨q₀, hq₀⟩ := exists_polynomial_near (Nat.cast_nonneg n) hlog (half_pos hη0)
  set q := q₀ - Polynomial.C (q₀.eval 0) with hq
  have hq0 : q.eval 0 = 0 := by simp [hq]
  have hqn : ∀ u, ‖u‖ ≤ n → ‖q.eval u - Complex.log (F (w, u))‖ ≤ η := fun u hu => by
    have h1 := hq₀ u hu
    have h2 := hq₀ 0 (by rw [norm_zero]; exact Nat.cast_nonneg n)
    rw [h.at_zero, Complex.log_one, sub_zero] at h2
    calc _ = ‖(q₀.eval u - Complex.log (F (w, u))) - q₀.eval 0‖ := by
          rw [hq, Polynomial.eval_sub, Polynomial.eval_C]; congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
  have hexp : ∀ u, ‖u‖ ≤ n → ‖Complex.exp (q.eval u) - F (w, u)‖ ≤ 6 * η := fun u hu => by
    have hu' : u ∈ closedBall (0 : ℂ) (n + 1) := mem_closedBall_zero_iff.2 (by linarith)
    have h1 : Complex.exp (q.eval u) - F (w, u) =
        F (w, u) * (Complex.exp (q.eval u - Complex.log (F (w, u))) - 1) := by
      rw [Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero (hslit u hu')), mul_sub,
        mul_div_cancel₀ _ (Complex.slitPlane_ne_zero (hslit u hu')), mul_one]
    have h2 : ‖F (w, u)‖ ≤ 3 / 2 := by
      have := norm_add_le (F (w, u) - 1) 1
      rw [sub_add_cancel, norm_one] at this
      linarith [hw1 u hu']
    rw [h1, norm_mul]
    have h3 := Complex.norm_exp_sub_one_le ((hqn u hu).trans hη1)
    calc _ ≤ 3 / 2 * (2 * η) := mul_le_mul h2 (h3.trans (by linarith [hqn u hu])) (norm_nonneg _)
          (by norm_num)
      _ ≤ _ := by linarith
  refine ⟨fun p => F p + P p.1 / P w * (Complex.exp (q.eval p.2) - F (w, p.2)), w, ?_, hwZ, hw3,
    fun z hz u => by simp [hPZ z hz], fun z u hz hu => ?_⟩
  · have hold : ∀ z ∈ Z, ∀ u, F (z, u) + P z / P w * (Complex.exp (q.eval u) - F (w, u)) =
        F (z, u) := fun z hz u => by simp [hPZ z hz]
    refine ⟨?_, fun z => by simp [h.at_zero, hq0], fun u => by simp [h.param_zero, hP0],
      fun u => by simp [h.param_one, hP1], fun z hz => ?_, ?_, ?_⟩
    · refine h.diff.fun_add (Differentiable.fun_mul ?_ (Differentiable.fun_sub ?_ ?_))
      · simp only [div_eq_mul_inv]
        exact (hPd.comp differentiable_fst).mul_const _
      · exact (q.differentiable.comp differentiable_snd).cexp
      · exact hFw.comp differentiable_snd
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · exact ⟨q, fun u => by simp [div_self hPw]⟩
      · obtain ⟨q', hq'⟩ := h.exp_form z hz
        exact ⟨q', fun u => (hold z hz u).trans (hq' u)⟩
    · rw [Finset.mem_insert]
      rintro (h0 | h0)
      · exact hw0 h0.symm
      · exact h.zero_notMem h0
    · rw [Finset.mem_insert]
      rintro (h0 | h0)
      · exact hw1' h0.symm
      · exact h.one_notMem h0
  · beta_reduce
    rw [add_sub_cancel_left, norm_mul]
    have h1 := hM z (mem_closedBall_zero_iff.2 hz)
    calc _ ≤ M * (6 * η) := mul_le_mul h1 (hexp u hu) (norm_nonneg _) hM0
      _ ≤ _ := by nlinarith

/-- **Section 6.** There are an entire function `F (z, u)` and distinct `z_n ≠ 0` with `z_n → 0`
such that `F (z, 0) = 1`, `F (1, u) = 1 - u` and `F (z_n, u) = exp (p_n (u))` for polynomials
`p_n`. The proof uses neither potential theory nor several complex variables. -/
theorem elementary_family :
    ∃ (F : ℂ × ℂ → ℂ) (z : ℕ → ℂ), Differentiable ℂ F ∧ (∀ w, F (w, 0) = 1) ∧
      (∀ u, F (1, u) = 1 - u) ∧ Function.Injective z ∧ (∀ n, z n ≠ 0) ∧ Tendsto z atTop (𝓝 0) ∧
      ∀ n, ∃ p : Polynomial ℂ, ∀ u, F (z n, u) = Complex.exp (p.eval u) := by
  have h0 : Good (fun p => 1 - p.1 * p.2) ∅ :=
    ⟨by fun_prop, by simp, by simp, by simp, by simp, by simp, by simp⟩
  let S : Type := {s : (ℂ × ℂ → ℂ) × Finset ℂ // Good s.1 s.2}
  choose F' w hgood hwZ hwn hkeep hclose using
    fun (s : S) (n : ℕ) => Good.step s.2 n
  let seq : ℕ → S := fun n => Nat.rec ⟨(_, ∅), h0⟩
    (fun n s => ⟨(F' s n, insert (w s n) s.1.2), hgood s n⟩) n
  let f : ℕ → ℂ × ℂ → ℂ := fun n => (seq n).1.1
  let Z : ℕ → Finset ℂ := fun n => (seq n).1.2
  let z : ℕ → ℂ := fun n => w (seq n) n
  have hZs : ∀ n, Z (n + 1) = insert (z n) (Z n) := fun n => rfl
  have hZmono : Monotone Z := monotone_nat_of_le_succ fun n => by
    rw [hZs]; exact Finset.subset_insert _ _
  have hzZ : ∀ m n, m < n → z m ∈ Z n := fun m n hmn =>
    hZmono hmn (by rw [hZs]; exact Finset.mem_insert_self _ _)
  have hzn : ∀ n, z n ∉ Z n := fun n => hwZ (seq n) n
  obtain ⟨F, hF, hFlim⟩ := exists_limit (Ω := univ) isOpen_univ (f := f)
    (fun n => (seq n).2.diff.differentiableOn)
    (A := fun n => closedBall (0 : ℂ) n ×ˢ closedBall (0 : ℂ) n)
    (fun m n hmn => by
      have h : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact Set.prod_mono (closedBall_subset_closedBall h) (closedBall_subset_closedBall h))
    (fun x _ => by
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      refine ⟨n, prod_mem_nhds ?_ ?_⟩
      · exact mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2
          ((norm_fst_le x).trans_lt hn))) ball_subset_closedBall
      · exact mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2
          ((norm_snd_le x).trans_lt hn))) ball_subset_closedBall)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num) : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n)
    fun n x hx => hclose (seq n) n x.1 x.2 (mem_closedBall_zero_iff.1 hx.1)
      (mem_closedBall_zero_iff.1 hx.2)
  -- values that do not change any more are the values of the limit
  have hstab : ∀ (p : ℂ × ℂ) (c : ℂ) (n₀ : ℕ), (∀ n ≥ n₀, f n p = c) → F p = c := by
    intro p c n₀ hc
    have h1 : Tendsto (fun n : ℕ => ∑' k, (1 / 2 : ℝ) ^ (k + n)) atTop (𝓝 0) :=
      tendsto_sum_nat_add fun n : ℕ => (1 / 2 : ℝ) ^ n
    obtain ⟨n₁, hn₁⟩ := exists_nat_ge ‖p‖
    have h2 : ‖F p - c‖ ≤ 0 := by
      refine ge_of_tendsto h1 ?_
      filter_upwards [eventually_ge_atTop (n₀ + n₁)] with n hn
      have h3 : ‖p‖ ≤ n := hn₁.trans (by exact_mod_cast (by omega : n₁ ≤ n))
      have := hFlim n p ⟨mem_closedBall_zero_iff.2 ((norm_fst_le p).trans h3),
        mem_closedBall_zero_iff.2 ((norm_snd_le p).trans h3)⟩
      rwa [hc n (by omega)] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  refine ⟨F, z, differentiableOn_univ.1 hF, fun w => hstab _ _ 0 fun n _ => (seq n).2.at_zero w,
    fun u => hstab _ _ 0 fun n _ => (seq n).2.param_one u, fun m n hmn => ?_, fun n h => ?_, ?_,
    fun n => ?_⟩
  · rcases lt_trichotomy m n with h | h | h
    · exact absurd (hmn ▸ hzZ m n h) (hzn n)
    · exact h
    · exact absurd (hmn ▸ hzZ n m h) (hzn m)
  · exact (seq (n + 1)).2.zero_notMem (h ▸ hzZ n (n + 1) (Nat.lt_succ_self n))
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hwn (seq n) n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · obtain ⟨p, hp⟩ := (seq (n + 1)).2.exp_form (z n) (hzZ n (n + 1) (Nat.lt_succ_self n))
    refine ⟨p, fun u => hstab _ _ (n + 1) fun k hk => ?_⟩
    induction k, hk using Nat.le_induction with
    | base => exact hp u
    | succ k hk ih => exact (hkeep (seq k) k (z n) (hzZ n k hk) u).trans ih

end VolterraValues
