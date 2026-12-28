import Conjectures.DurenTauberianCoefficients.Milin
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A form of Bazilevich's theorem

For `G` in the class `S` write `G = k · exp g`, where `k(z) = z/(1-z)²` is the Koebe function.
Milin's inequalities, summed in the sense of Abel, bound the energy `∑ n |gₙ|²` of `g` by
`4 log (1/a)`, where `a` is the limit of `(1-x)² |G(x)|` as `x → 1-`. With `g = 2 ∑ cₙ zⁿ` this is
`∑ n |cₙ|² ≤ log (1/a)`. Bazilevich's theorem has the constant `1/2` in front of the logarithm;
the constant does not matter for the application.
-/

namespace DurenTauberianCoefficients
open Metric Set Filter
open scoped Topology
noncomputable section

/-- The Koebe function. -/
def koebe (z : ℂ) : ℂ := z / (1 - z) ^ 2

theorem one_sub_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 - z ≠ 0 := by
  intro h
  rw [← sub_eq_zero.1 h] at hz
  simp at hz

theorem ofReal_mem_ball {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
  simpa [abs_of_nonneg h0] using h1

/-- Nonnegative second-order partial sums give a nonnegative Abel sum. -/
theorem abel_nonneg {b : ℕ → ℝ} {r : ℝ} (h0 : 0 < r) (h1 : r < 1)
    (hs : Summable fun n => ‖b n * r ^ n‖)
    (hb : ∀ n : ℕ, 0 ≤ ∑ j ∈ Finset.range n, ((n - j : ℕ) : ℝ) * b j) :
    0 ≤ ∑' n, b n * r ^ n := by
  have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg h0.le]
  have h2 := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have hm : Summable fun n : ℕ => ‖(n : ℝ) * r ^ n‖ := h2.summable.norm
  have h3 := hasSum_sum_range_mul_of_summable_norm hs hm
  have h4 : 0 ≤ (∑' n, b n * r ^ n) * ∑' n : ℕ, (n : ℝ) * r ^ n := by
    refine h3.nonneg fun n => ?_
    have : ∑ k ∈ Finset.range (n + 1), b k * r ^ k * (((n - k : ℕ) : ℝ) * r ^ (n - k)) =
        r ^ n * ∑ j ∈ Finset.range n, ((n - j : ℕ) : ℝ) * b j := by
      rw [Finset.sum_range_succ, Nat.sub_self, Finset.mul_sum]
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [show r ^ n = r ^ k * r ^ (n - k) by
        rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_range.1 hk).le]]
      ring
    rw [this]
    exact mul_nonneg (by positivity) (hb n)
  rw [h2.tsum_eq] at h4
  have h5 : 0 < r / (1 - r) ^ 2 := div_pos h0 (pow_pos (by linarith) 2)
  exact nonneg_of_mul_nonneg_left h4 h5

variable {G : ℂ → ℂ}

/-- The logarithm of `G/k` and the bound for its energy on the circle of radius `√r`. -/
theorem IsS.exists_koebe_log (h : IsS G) : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
    g 0 = 0 ∧ (∀ z ∈ ball (0 : ℂ) 1, G z = koebe z * Complex.exp (g z)) ∧
    ∀ r : ℝ, 0 < r → r < 1 → ∀ N : ℕ, ∑ n ∈ Finset.range N, (n : ℝ) * ‖coef g n‖ ^ 2 * r ^ n ≤
      4 * Real.log (r / ((1 - r) ^ 2 * ‖G r‖)) := by
  obtain ⟨L, hL, hL0, he, hm⟩ := h.exists_log
  have hg : Ser (fun n => coef L n + 2 * -(1 / (n : ℂ)))
      (fun z => L z + 2 * Complex.log (1 - z)) := (ser_coef hL).add (ser_log.const_mul 2)
  refine ⟨fun z => L z + 2 * Complex.log (1 - z), hg.differentiableOn, by simp [hL0],
    fun z hz => ?_, fun r h0 h1 N => ?_⟩
  · have h1 := one_sub_ne_zero hz
    rw [Complex.exp_add, two_mul (Complex.log _), Complex.exp_add, Complex.exp_log h1, koebe, he z hz]
    field_simp
  rw [← hg.eq_coef]
  have hr0 := Real.sqrt_nonneg r
  have hr1 : Real.sqrt r < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using h1
  have hrp : 0 < Real.sqrt r := Real.sqrt_pos.2 h0
  have hrr (n : ℕ) : Real.sqrt r ^ n * Real.sqrt r ^ n = r ^ n := by
    rw [← mul_pow, Real.mul_self_sqrt h0.le]
  -- summability of the energy series of `L`
  have hs1 : Summable fun n : ℕ => (n : ℝ) * ‖coef L n‖ ^ 2 * r ^ n := by
    rw [← summable_nat_add_iff 1]
    have a1 := (ser_coef (deriv_differentiableOn hL)).summable_norm hr0 hr1
    have a2 := (summable_nat_add_iff 1).2 ((ser_coef hL).summable_norm hr0 hr1)
    have a3 := ((a1.mul_of_nonneg a2 (fun n => by positivity) (fun n => by positivity)).comp_injective
      (i := fun n : ℕ => (n, n)) fun _ _ h => (Prod.ext_iff.1 h).1).mul_left (Real.sqrt r)
    refine (summable_congr fun n => ?_).1 a3
    simp only [Function.comp_apply]
    rw [coef_deriv, norm_mul, show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by
      simpa using Complex.norm_natCast (n + 1), ← hrr (n + 1)]
    push_cast; ring
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one (x := r) (by rwa [abs_of_pos h0])
  have hs2 : HasSum (fun n : ℕ => 1 / (n : ℝ) * r ^ n) (-Real.log (1 - r)) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [div_eq_inv_mul] using hlog
  have hs3 : HasSum (fun n : ℕ => (coef L n).re * r ^ n) (L r).re := by
    have := Complex.hasSum_re (ser_coef hL r (ofReal_mem_ball h0.le h1))
    refine this.congr_fun fun n => ?_
    rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
  -- the Abel sum of Milin's inequalities
  have hA : ∑' n : ℕ, (n : ℝ) * ‖coef L n‖ ^ 2 * r ^ n ≤ 4 * -Real.log (1 - r) := by
    set b : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) - ((j : ℝ) + 1) * ‖coef L (j + 1)‖ ^ 2 / 4
    have hsum : HasSum (fun n : ℕ => 1 / (n : ℝ) * r ^ n - (n : ℝ) * ‖coef L n‖ ^ 2 * r ^ n / 4)
        (-Real.log (1 - r) - (∑' n : ℕ, (n : ℝ) * ‖coef L n‖ ^ 2 * r ^ n) / 4) :=
      hs2.sub (hs1.hasSum.div_const 4)
    have hsum' : HasSum (fun n : ℕ => b n * r ^ n)
        ((-Real.log (1 - r) - (∑' n : ℕ, (n : ℝ) * ‖coef L n‖ ^ 2 * r ^ n) / 4) / r) := by
      rw [← hasSum_nat_add_iff' 1] at hsum
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, div_zero, zero_mul,
        zero_div, sub_zero] at hsum
      refine (hsum.div_const r).congr_fun fun n => ?_
      simp only [b]
      push_cast
      field_simp
      ring
    have h5 := abel_nonneg h0 h1 hsum'.summable.norm hm
    rw [hsum'.tsum_eq] at h5
    have := (le_div_iff₀ h0).1 h5
    linarith
  have hB : HasSum (fun n : ℕ => (n : ℝ) * ‖coef L n + 2 * -(1 / (n : ℂ))‖ ^ 2 * r ^ n)
      ((∑' n : ℕ, (n : ℝ) * ‖coef L n‖ ^ 2 * r ^ n) + 4 * -Real.log (1 - r) - 4 * (L r).re) := by
    refine ((hs1.hasSum.add (hs2.mul_left 4)).sub (hs3.mul_left 4)).congr_fun fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [coef_zero, hL0]
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have : ‖coef L n + 2 * -(1 / (n : ℂ))‖ ^ 2 =
        ‖coef L n‖ ^ 2 + 4 / (n : ℝ) ^ 2 - 4 / (n : ℝ) * (coef L n).re := by
      rw [show (2 : ℂ) * -(1 / (n : ℂ)) = ((-(2 / (n : ℝ)) : ℝ) : ℂ) by push_cast; ring,
        Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [this]
    field_simp
  refine (sum_le_hasSum _ (fun n _ => by positivity) hB).trans ?_
  have hG : ‖G r‖ = r * Real.exp (L r).re := by
    rw [he r (ofReal_mem_ball h0.le h1), norm_mul, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg h0.le]
  have h2 : 0 < 1 - r := by linarith
  have : Real.log (r / ((1 - r) ^ 2 * ‖G r‖)) = -2 * Real.log (1 - r) - (L r).re := by
    rw [hG, show r / ((1 - r) ^ 2 * (r * Real.exp (L r).re)) =
      ((1 - r) ^ 2)⁻¹ * (Real.exp (L r).re)⁻¹ by field_simp, Real.log_mul (by positivity)
      (by positivity), Real.log_inv, Real.log_inv, Real.log_exp, Real.log_pow]
    push_cast; ring
  rw [this]
  linarith

/-- **Bazilevich's theorem** with a larger constant: if `(1-x)² |G(x)| → a > 0`, then the energy
of `log (G/k)` is at most `4 log (1/a)`. -/
theorem IsS.exists_energy_le (h : IsS G) : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
    g 0 = 0 ∧ (∀ z ∈ ball (0 : ℂ) 1, G z = koebe z * Complex.exp (g z)) ∧
    ∀ a : ℝ, 0 < a → Tendsto (fun x : ℝ => (1 - x) ^ 2 * ‖G x‖) (𝓝[<] 1) (𝓝 a) →
      ∀ N : ℕ, ∑ n ∈ Finset.range N, (n : ℝ) * ‖coef g n‖ ^ 2 ≤ 4 * Real.log (1 / a) := by
  obtain ⟨g, hg, hg0, he, hE⟩ := h.exists_koebe_log
  refine ⟨g, hg, hg0, he, fun a ha hlim N => ?_⟩
  have hid : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun r : ℝ => 4 * Real.log (r / ((1 - r) ^ 2 * ‖G r‖))) (𝓝[<] 1)
      (𝓝 (4 * Real.log (1 / a))) :=
    ((hid.div hlim ha.ne').log (by positivity)).const_mul 4
  have hLim : Tendsto (fun r : ℝ => ∑ n ∈ Finset.range N, (n : ℝ) * ‖coef g n‖ ^ 2 * r ^ n)
      (𝓝[<] 1) (𝓝 (∑ n ∈ Finset.range N, (n : ℝ) * ‖coef g n‖ ^ 2)) := by
    refine tendsto_finsetSum _ fun n _ => ?_
    simpa using (hid.pow n).const_mul ((n : ℝ) * ‖coef g n‖ ^ 2)
  refine le_of_tendsto_of_tendsto hLim hR ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)]
    with r h1 h0
  exact hE r h0 h1 N

end
end DurenTauberianCoefficients
