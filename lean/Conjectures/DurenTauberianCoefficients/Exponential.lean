import Conjectures.DurenTauberianCoefficients.Series
import Mathlib.Algebra.Order.Chebyshev

/-!
# The first Lebedev–Milin inequality

If `g` is analytic in the disc, `g(0) = 0` and `∑ n |gₙ|² ≤ E`, then the coefficients `Dₙ` of
`exp g` satisfy `∑ |Dₙ|² ≤ exp E`.
-/

namespace DurenTauberianCoefficients
open Metric Set Filter
open scoped Topology
noncomputable section

variable {g : ℂ → ℂ}

theorem exp_differentiableOn (hg : DifferentiableOn ℂ g (ball 0 1)) :
    DifferentiableOn ℂ (fun z => Complex.exp (g z)) (ball 0 1) := hg.cexp

/-- The recurrence for the coefficients of an exponential. -/
theorem coef_exp_succ (hg : DifferentiableOn ℂ g (ball 0 1)) (n : ℕ) :
    ((n : ℂ) + 1) * coef (fun z => Complex.exp (g z)) (n + 1) =
      ∑ k ∈ Finset.range (n + 1), ((k : ℂ) + 1) * coef g (k + 1) *
        coef (fun z => Complex.exp (g z)) (n - k) := by
  have h : EqOn (deriv fun z => Complex.exp (g z)) (fun z => deriv g z * Complex.exp (g z))
      (ball 0 1) := by
    intro z hz
    have := ((hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).cexp
    rw [this.deriv, mul_comm]
  have h1 := congrFun (coef_congr (deriv_differentiableOn (exp_differentiableOn hg)) h) n
  rw [coef_deriv, coef_mul (deriv_differentiableOn hg) (exp_differentiableOn hg)] at h1
  simpa only [coef_deriv] using h1

theorem coef_exp_zero (h0 : g 0 = 0) : coef (fun z => Complex.exp (g z)) 0 = 1 := by
  simp [coef_zero, h0]

/-- **The first Lebedev–Milin inequality.** -/
theorem sum_sq_coef_exp_le (hg : DifferentiableOn ℂ g (ball 0 1)) (h0 : g 0 = 0) {E : ℝ}
    (hE : ∀ N : ℕ, ∑ n ∈ Finset.range N, (n : ℝ) * ‖coef g n‖ ^ 2 ≤ E) (N : ℕ) :
    ∑ n ∈ Finset.range N, ‖coef (fun z => Complex.exp (g z)) n‖ ^ 2 ≤ Real.exp E := by
  set a : ℕ → ℝ := fun n => (n : ℝ) * ‖coef g n‖ ^ 2 with ha
  have ha0 (n : ℕ) : 0 ≤ a n := by positivity
  have hs : Summable a := summable_of_sum_range_le ha0 hE
  -- the comparison function
  let A : ℂ → ℂ := fun z => ∑' n, (a n : ℂ) * z ^ n
  have hA : Ser (fun n => (a n : ℂ)) A := by
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa using hz
    refine Summable.hasSum (Summable.of_norm_bounded hs fun n => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (ha0 n)]
    exact mul_le_of_le_one_right (ha0 n) (pow_le_one₀ (norm_nonneg _) hz'.le)
  have hA0 : A 0 = 0 := by
    have := congrFun hA.eq_coef 0
    rw [coef_zero] at this
    rw [← this]; simp [ha]
  have hAd := hA.differentiableOn
  have key : ∀ n : ℕ, ∃ t : ℝ, coef (fun z => Complex.exp (A z)) n = t ∧
      ‖coef (fun z => Complex.exp (g z)) n‖ ^ 2 ≤ t := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => exact ⟨1, by simp [coef_exp_zero hA0], by simp [coef_exp_zero h0]⟩
      | succ n =>
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have ih' : ∀ k, ∃ t : ℝ, k ≤ n → coef (fun z => Complex.exp (A z)) k = t ∧
            ‖coef (fun z => Complex.exp (g z)) k‖ ^ 2 ≤ t := fun k => by
          by_cases hk : k ≤ n
          · obtain ⟨t, ht⟩ := ih k (by omega)
            exact ⟨t, fun _ => ht⟩
          · exact ⟨0, fun h => absurd h hk⟩
        choose t ht using ih'
        refine ⟨(∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) * a (k + 1) * t (n - k)) / (n + 1),
          ?_, ?_⟩
        · have h1 := coef_exp_succ hAd n
          rw [← hA.eq_coef] at h1
          have hn' : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
          rw [← mul_right_inj' hn', h1]
          push_cast
          rw [mul_div_cancel₀ _ hn']
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [(ht (n - k) (Nat.sub_le _ _)).1]
        · rw [le_div_iff₀ hn]
          have h1 := congrArg norm (coef_exp_succ hg n)
          rw [norm_mul, show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by
            simpa using Complex.norm_natCast (n + 1)] at h1
          have h2 := h1.le.trans (norm_sum_le _ _)
          have h3 := pow_le_pow_left₀ (by positivity) h2 2
          have h4 := h3.trans (sq_sum_le_card_mul_sum_sq)
          have h5 : ∑ k ∈ Finset.range (n + 1), ‖((k : ℂ) + 1) * coef g (k + 1) *
              coef (fun z => Complex.exp (g z)) (n - k)‖ ^ 2 ≤
              ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) * a (k + 1) * t (n - k) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, norm_mul, show ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 by
              simpa using Complex.norm_natCast (k + 1)]
            have h6 := (ht (n - k) (Nat.sub_le _ _)).2
            calc _ = (((k : ℝ) + 1) * a (k + 1)) *
                  ‖coef (fun z => Complex.exp (g z)) (n - k)‖ ^ 2 := by
                  simp only [ha]; push_cast; ring
              _ ≤ _ := mul_le_mul_of_nonneg_left h6 (mul_nonneg (by positivity) (ha0 _))
          rw [Finset.card_range] at h4
          push_cast at h4
          have h7 := h4.trans (mul_le_mul_of_nonneg_left h5 hn.le)
          rw [mul_pow] at h7
          refine le_of_mul_le_mul_left ?_ hn
          linarith
  choose t ht1 ht2 using key
  have ht0 (n : ℕ) : 0 ≤ t n := (sq_nonneg _).trans (ht2 n)
  have hx : ∀ x : ℝ, 0 < x → x < 1 →
      ∑ n ∈ Finset.range N, ‖coef (fun z => Complex.exp (g z)) n‖ ^ 2 * x ^ n ≤ Real.exp E := by
    intro x hx0 hx1
    have hxb : (x : ℂ) ∈ ball (0 : ℂ) 1 := by simpa [abs_of_pos hx0] using hx1
    have h1 := hA x hxb
    have h1' : HasSum (fun n => ((a n * x ^ n : ℝ) : ℂ)) (A x) :=
      h1.congr_fun fun n => by push_cast; ring
    have hre := Complex.hasSum_re h1'
    simp only [Complex.ofReal_re] at hre
    have hAx : A x = ((A x).re : ℂ) := by
      have him := Complex.hasSum_im h1'
      simp only [Complex.ofReal_im] at him
      exact Complex.ext (by simp) (by simp [him.unique hasSum_zero])
    have hle : (A x).re ≤ E := by
      refine (hasSum_le (fun n => ?_) hre hs.hasSum).trans (hs.tsum_le_of_sum_range_le hE)
      exact mul_le_of_le_one_right (ha0 n) (pow_le_one₀ hx0.le hx1.le)
    have h2 := ser_coef (exp_differentiableOn hAd) x hxb
    have h3 : HasSum (fun n => t n * x ^ n) (Real.exp (A x).re) := by
      have := Complex.hasSum_re (h2.congr_fun (g := fun n => ((t n * x ^ n : ℝ) : ℂ))
        fun n => by rw [ht1]; push_cast; ring)
      rw [hAx, ← Complex.ofReal_exp] at this
      simpa only [Complex.ofReal_re] using this
    refine (Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (ht2 n)
      (pow_nonneg hx0.le n)).trans ?_
    exact (sum_le_hasSum _ (fun n _ => mul_nonneg (ht0 n) (pow_nonneg hx0.le n)) h3).trans
      (Real.exp_le_exp.2 hle)
  have hlim : Tendsto (fun x : ℝ => ∑ n ∈ Finset.range N,
      ‖coef (fun z => Complex.exp (g z)) n‖ ^ 2 * x ^ n) (𝓝[<] 1)
      (𝓝 (∑ n ∈ Finset.range N, ‖coef (fun z => Complex.exp (g z)) n‖ ^ 2)) := by
    refine tendsto_finsetSum _ fun n _ => ?_
    have hid : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hid.pow n).const_mul (‖coef (fun z => Complex.exp (g z)) n‖ ^ 2)
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)]
    with x h1 h2
  exact hx x h2 h1

/-- The same inequality without the constant term. -/
theorem sum_sq_coef_exp_sub_one_le (hg : DifferentiableOn ℂ g (ball 0 1)) (h0 : g 0 = 0) {E : ℝ}
    (hE : ∀ N : ℕ, ∑ n ∈ Finset.range N, (n : ℝ) * ‖coef g n‖ ^ 2 ≤ E) (N : ℕ) :
    ∑ n ∈ Finset.range N, ‖coef (fun z => Complex.exp (g z) - 1) n‖ ^ 2 ≤ Real.exp E - 1 := by
  have hs : Ser (fun n => coef (fun z => Complex.exp (g z)) n + (if n = 0 then -1 else 0))
      (fun z => Complex.exp (g z) - 1) := by
    have hc : Ser (fun n => if n = 0 then (-1 : ℂ) else 0) (fun _ => -1) := fun z _ => by
      have h5 := hasSum_single (f := fun n => (if n = 0 then (-1 : ℂ) else 0) * z ^ n) 0
        (fun n hn => by simp [hn])
      rwa [ite_eq_left rfl, pow_zero, mul_one] at h5
    exact (ser_coef (exp_differentiableOn hg)).add hc
  rw [← hs.eq_coef]
  have h1 := sum_sq_coef_exp_le hg h0 hE (N + 1)
  have h2 : ∑ n ∈ Finset.range N, ‖coef (fun z => Complex.exp (g z)) n +
      (if n = 0 then -1 else 0)‖ ^ 2 ≤ ∑ n ∈ Finset.range (N + 1),
      ‖coef (fun z => Complex.exp (g z)) n + (if n = 0 then -1 else 0)‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono N.le_succ) fun _ _ _ => by positivity
  refine h2.trans ?_
  rw [Finset.sum_range_succ'] at h1 ⊢
  simp only [coef_exp_zero h0] at h1 ⊢
  simp at h1 ⊢
  linarith

end
end DurenTauberianCoefficients
