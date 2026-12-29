import Conjectures.ErdosTuranConjugacyClassOrders.Sums
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# The mean of the total size

`∑_k k e^{-tk} / (1 - e^{-tk}) = b² t⁻² + O(t⁻¹)`.
-/

open Real Filter Topology

namespace ErdosTuranConjugacyClassOrders

/-- `q(u) = e^{-u} / (1 - e^{-u})²`. -/
noncomputable def qf (u : ℝ) : ℝ := exp (-u) / (1 - exp (-u)) ^ 2

lemma qf_eq {u : ℝ} (hu : 0 < u) : qf u = 1 / (2 * (Real.cosh u - 1)) := by
  have h1 : exp (-u) < 1 := exp_lt_one' (by linarith)
  have h2 : 1 < Real.cosh u := Real.one_lt_cosh.2 hu.ne'
  have h3 : exp u * exp (-u) = 1 := by rw [← Real.exp_add]; simp
  rw [qf, div_eq_div_iff (by have : 0 < 1 - exp (-u) := by linarith
                             positivity) (by linarith), Real.cosh_eq]
  linear_combination -h3 * (-1)

lemma qf_le {u : ℝ} (hu : 0 < u) : qf u ≤ 1 / u ^ 2 := by
  rw [qf_eq hu]
  have h : u ^ 2 ≤ 2 * (Real.cosh u - 1) := by
    have h1 := Real.self_le_sinh_iff.2 (by positivity : 0 ≤ u / 2)
    have h2 : Real.cosh u = 2 * Real.sinh (u / 2) ^ 2 + 1 := by
      have h3 := Real.cosh_two_mul (u / 2)
      have h4 := Real.cosh_sq (u / 2)
      rw [show 2 * (u / 2) = u by ring] at h3
      linarith
    rw [h2]
    nlinarith
  exact one_div_le_one_div_of_le (by positivity) h

lemma qf_nonneg (u : ℝ) : 0 ≤ qf u := by unfold qf; positivity

lemma qf_ge {u : ℝ} (hu : 0 < u) : 1 / u ^ 2 - qf u ≤ 4 / (1 + u) ^ 2 := by
  have hq := qf_nonneg u
  rcases le_or_gt 1 u with h | h
  · have : 1 / u ^ 2 ≤ 4 / (1 + u) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  · have h1 : (1 : ℝ) ≤ 4 / (1 + u) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    refine le_trans ?_ h1
    rw [qf_eq hu]
    have hc : 0 < 2 * (Real.cosh u - 1) := by linarith [Real.one_lt_cosh.2 hu.ne']
    have h2 := Real.cosh_le_exp_half_sq u
    have h3 : exp (u ^ 2 / 2) * (1 - u ^ 2 / 2) ≤ 1 := by
      have h4 := Real.add_one_le_exp (-(u ^ 2 / 2))
      have h5 : exp (u ^ 2 / 2) * exp (-(u ^ 2 / 2)) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [exp_pos (u ^ 2 / 2)]
    have h6 : 2 * (Real.cosh u - 1) * (1 - u ^ 2) ≤ u ^ 2 := by
      have hu2 : u ^ 2 < 1 := by nlinarith
      have h7 : Real.cosh u * (1 - u ^ 2 / 2) ≤ 1 := by nlinarith
      nlinarith [Real.one_lt_cosh.2 hu.ne', sq_nonneg u]
    have h8 : 1 / u ^ 2 ≤ 1 + 1 / (2 * (Real.cosh u - 1)) := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 / (2 * (Real.cosh u - 1)) * u ^ 2 = u ^ 2 / (2 * (Real.cosh u - 1)) := by ring
      rw [add_mul, this, one_mul]
      have h9 : 1 - u ^ 2 ≤ u ^ 2 / (2 * (Real.cosh u - 1)) := by
        rw [le_div_iff₀ hc]; linarith
      linarith
    linarith

section
variable {t : ℝ} (ht : 0 < t)
include ht

lemma summable_zeta : HasSum (fun j : ℕ => 1 / (t * (j + 1 : ℕ)) ^ 2) (bc ^ 2 / t ^ 2) := by
  have h := hasSum_zeta_two
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, sub_zero] at h
  rw [← bc_sq] at h
  convert h.mul_left (1 / t ^ 2) using 1
  · funext j; rw [mul_pow]; field_simp
  · ring

lemma summable_qf : Summable fun j : ℕ => qf (t * (j + 1 : ℕ)) :=
  Summable.of_nonneg_of_le (fun _ => qf_nonneg _) (fun j => qf_le (by positivity))
    (summable_zeta ht).summable

lemma sum_diff_le (N : ℕ) : ∑ j ∈ Finset.range N, 4 / (1 + t * (j + 1 : ℕ)) ^ 2 ≤ 4 / t := by
  have h : ∀ N : ℕ, ∑ j ∈ Finset.range N, 4 / (1 + t * (j + 1 : ℕ)) ^ 2 ≤
      4 / t * (1 - 1 / (1 + t * N)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have : 4 / (1 + t * (N + 1 : ℕ)) ^ 2 ≤
          4 / t * (1 / (1 + t * N) - 1 / (1 + t * (N + 1 : ℕ))) := by
        push_cast
        rw [show 4 / t * (1 / (1 + t * (N : ℝ)) - 1 / (1 + t * (N + 1))) =
          4 / ((1 + t * N) * (1 + t * (N + 1))) by field_simp; ring]
        gcongr 4 / ?_
        rw [sq]
        gcongr
        linarith
      linarith
  refine (h N).trans ?_
  have : 0 ≤ 1 / (1 + t * N) := by positivity
  calc _ ≤ 4 / t * 1 := by gcongr; linarith
    _ = _ := mul_one _

lemma tsum_qf_near : bc ^ 2 / t ^ 2 - 4 / t ≤ ∑' j : ℕ, qf (t * (j + 1 : ℕ)) ∧
    ∑' j : ℕ, qf (t * (j + 1 : ℕ)) ≤ bc ^ 2 / t ^ 2 := by
  have hz := summable_zeta ht
  constructor
  · have h := (hz.sub (summable_qf ht).hasSum)
    have h2 := h.tendsto_sum_nat
    have h3 : bc ^ 2 / t ^ 2 - ∑' j : ℕ, qf (t * (j + 1 : ℕ)) ≤ 4 / t :=
      le_of_tendsto' h2 fun N => (Finset.sum_le_sum fun j _ => qf_ge (by positivity)).trans
        (sum_diff_le ht N)
    linarith
  · rw [← hz.tsum_eq]
    exact (summable_qf ht).tsum_le_tsum (fun j => qf_le (by positivity)) hz.summable

/-- The mean of the total size as a double series. -/
lemma hasSum_mean : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) *
      (exp (-(t * (k + 1 : ℕ))) / (1 - exp (-(t * (k + 1 : ℕ))))))
    (∑' j : ℕ, qf (t * (j + 1 : ℕ))) := by
  set f : ℕ → ℕ → ℝ := fun j k => ((k + 1 : ℕ) : ℝ) * exp (-(t * (k + 1 : ℕ) * (j + 1 : ℕ)))
    with hf
  have hrow : ∀ j, HasSum (f j) (qf (t * (j + 1 : ℕ))) := fun j => by
    have hr : exp (-(t * (j + 1 : ℕ))) < 1 := exp_lt_one' (by
      have : 0 < t * (j + 1 : ℕ) := by positivity
      linarith)
    have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := exp (-(t * (j + 1 : ℕ))))
      (by rw [Real.norm_of_nonneg (exp_pos _).le]; exact hr)
    rw [← hasSum_nat_add_iff' 1] at h
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] at h
    refine h.congr_fun fun k => ?_
    simp only [hf]
    rw [← Real.exp_nat_mul]; congr 2; ring
  have hcol : ∀ k, HasSum (fun j => f j k) (((k + 1 : ℕ) : ℝ) *
      (exp (-(t * (k + 1 : ℕ))) / (1 - exp (-(t * (k + 1 : ℕ)))))) := fun k => by
    have hk : 0 < t * (k + 1 : ℕ) := by positivity
    have h := (summable_exp_mul hk).hasSum
    rw [tsum_exp_mul hk] at h
    refine (h.mul_left _).congr_fun fun j => ?_
    simp only [hf]; congr 2; ring
  have hs : Summable (Function.uncurry f) := by
    rw [summable_prod_of_nonneg (fun p => by simp only [Function.uncurry, hf]; positivity)]
    exact ⟨fun j => (hrow j).summable, by
      simp only [Function.uncurry]
      simp_rw [(hrow _).tsum_eq]; exact summable_qf ht⟩
  have h1 := hs.hasSum
  have hs' : Summable (Function.uncurry f ∘ Prod.swap) := (Equiv.prodComm ℕ ℕ).summable_iff.2 hs
  have h2 : HasSum (Function.uncurry f ∘ Prod.swap) (∑' p, Function.uncurry f p) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.2 h1
  have h3 := h2.prod_fiberwise (g := fun k => ((k + 1 : ℕ) : ℝ) *
      (exp (-(t * (k + 1 : ℕ))) / (1 - exp (-(t * (k + 1 : ℕ)))))) hcol
  have h4 := h1.prod_fiberwise hrow
  rw [h4.tsum_eq]
  exact h3

omit ht in
lemma meanS_Icc (N : ℕ) : meanS t (Finset.Icc 1 N) = ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) *
      (exp (-(t * (k + 1 : ℕ))) / (1 - exp (-(t * (k + 1 : ℕ))))) := by
  rw [meanS, Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k : ℕ => (k : ℝ) *
      (exp (-(t * k)) / (1 - exp (-(t * k))))) 0 N 1]
  congr 1

/-- For large `N` the mean of the sizes up to `N` is within `5/t` of `b²/t²`. -/
lemma eventually_mean_near : ∀ᶠ N : ℕ in atTop,
    |meanS t (Finset.Icc 1 N) - bc ^ 2 / t ^ 2| ≤ 5 / t := by
  have h := (hasSum_mean ht).tendsto_sum_nat
  obtain ⟨h1, h2⟩ := tsum_qf_near ht
  have h3 := h.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < 1 / t))
  filter_upwards [h3] with N hN
  rw [Real.dist_eq, abs_lt] at hN
  rw [meanS_Icc, abs_le]
  have e : 5 / t = 4 / t + 1 / t := by ring
  constructor <;> linarith [hN.1, hN.2]

end

end ErdosTuranConjugacyClassOrders
