import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Interpolation of a function on a disc by a polynomial

Let `p` be a polynomial without zeros on the circle `|ζ - q| = ρ` and let `g` be holomorphic on
the closed disc. The polynomial `I` below agrees with `g` at the zeros of `p` in the disc and
with `0` at the zeros of `p` outside the disc (Hermite's formula). If `p` is small on a set, `I`
is close there to `g` inside the disc and to `0` outside.
-/

open Set Metric Real Complex

namespace VolterraValues

/-- Hermite's formula defines a polynomial. -/
lemma exists_hermite (p : Polynomial ℂ) {q : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {g : ℂ → ℂ}
    (hg : ContinuousOn g (sphere q ρ)) (hp : ∀ ζ ∈ sphere q ρ, p.eval ζ ≠ 0) :
    ∃ I : Polynomial ℂ, ∀ z ∉ sphere q ρ, I.eval z = (2 * π * Complex.I : ℂ)⁻¹ •
      ∮ ζ in C(q, ρ), (ζ - z)⁻¹ • (g ζ - g ζ * p.eval z / p.eval ζ) := by
  have hpc : ContinuousOn (fun ζ => p.eval ζ) (sphere q ρ) := p.continuous.continuousOn
  have hci : ∀ i : ℕ, CircleIntegrable (fun ζ => g ζ / p.eval ζ * ζ ^ i) q ρ := fun i =>
    ((hg.div hpc hp).mul (by fun_prop)).circleIntegrable hρ.le
  have hcm : ∀ (a : ℂ) (i : ℕ),
      CircleIntegrable (fun ζ => a * (g ζ / p.eval ζ * ζ ^ i)) q ρ := fun a i =>
    (continuousOn_const.mul ((hg.div hpc hp).mul (by fun_prop))).circleIntegrable hρ.le
  refine ⟨Polynomial.C (2 * π * Complex.I : ℂ)⁻¹ * ∑ m ∈ Finset.range (p.natDegree + 1),
    ∑ i ∈ Finset.range m, Polynomial.C (p.coeff m * ∮ ζ in C(q, ρ), g ζ / p.eval ζ * ζ ^ i) *
      Polynomial.X ^ (m - 1 - i), fun z hz => ?_⟩
  rw [Polynomial.eval_mul, Polynomial.eval_C, smul_eq_mul]
  congr 1
  have h1 : ∀ ζ ∈ sphere q ρ, (ζ - z)⁻¹ • (g ζ - g ζ * p.eval z / p.eval ζ) =
      ∑ m ∈ Finset.range (p.natDegree + 1), ∑ i ∈ Finset.range m,
        (p.coeff m * z ^ (m - 1 - i)) * (g ζ / p.eval ζ * ζ ^ i) := by
    intro ζ hζ
    have hne : ζ - z ≠ 0 := sub_ne_zero.2 fun h => hz (h ▸ hζ)
    have h2 : p.eval ζ - p.eval z = (∑ m ∈ Finset.range (p.natDegree + 1),
        p.coeff m * ∑ i ∈ Finset.range m, ζ ^ i * z ^ (m - 1 - i)) * (ζ - z) := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_sub, mul_assoc, (Commute.all ζ z).geom_sum₂_mul]
    have h3 : g ζ - g ζ * p.eval z / p.eval ζ = g ζ / p.eval ζ * (p.eval ζ - p.eval z) := by
      field_simp [hp ζ hζ]
    rw [h3, h2, smul_eq_mul]
    rw [show (ζ - z)⁻¹ * (g ζ / p.eval ζ * ((∑ m ∈ Finset.range (p.natDegree + 1),
        p.coeff m * ∑ i ∈ Finset.range m, ζ ^ i * z ^ (m - 1 - i)) * (ζ - z))) =
        g ζ / p.eval ζ * ∑ m ∈ Finset.range (p.natDegree + 1),
        p.coeff m * ∑ i ∈ Finset.range m, ζ ^ i * z ^ (m - 1 - i) by field_simp]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [circleIntegral.integral_congr hρ.le h1, circleIntegral.integral_fun_sum fun m _ =>
    CircleIntegrable.fun_sum _ fun i _ => hcm _ i, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [circleIntegral.integral_fun_sum fun i _ => hcm _ i, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [circleIntegral.integral_const_mul]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- The interpolation polynomial and its three estimates: inside the disc, outside the disc, and
on a large disc. -/
theorem exists_interp (p : Polynomial ℂ) {q : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (closedBall q ρ)) {G m₀ L M : ℝ} (hG : ∀ ζ ∈ sphere q ρ, ‖g ζ‖ ≤ G)
    (hm₀ : 0 < m₀) (hp : ∀ ζ ∈ sphere q ρ, m₀ ≤ ‖p.eval ζ‖) (hL : ρ + 1 ≤ L)
    (hM : ∀ ζ ∈ sphere q L, ‖p.eval ζ‖ ≤ M) :
    ∃ I : Polynomial ℂ,
      (∀ z ∈ ball q ρ, ∀ d > 0, (∀ ζ ∈ sphere q ρ, d ≤ ‖ζ - z‖) →
        ‖I.eval z - g z‖ ≤ ρ * G * (‖p.eval z‖ / m₀) / d) ∧
      (∀ z ∉ closedBall q ρ, ∀ d > 0, (∀ ζ ∈ sphere q ρ, d ≤ ‖ζ - z‖) →
        ‖I.eval z‖ ≤ ρ * G * (‖p.eval z‖ / m₀) / d) ∧
      ∀ z ∈ closedBall q L, ‖I.eval z‖ ≤ ρ * G * (1 + M / m₀) := by
  have hG0 : 0 ≤ G := by
    refine (norm_nonneg _).trans (hG (q + ρ) ?_)
    simp [abs_of_pos hρ]
  have hp0 : ∀ ζ ∈ sphere q ρ, p.eval ζ ≠ 0 := fun ζ hζ =>
    norm_pos_iff.1 (hm₀.trans_le (hp ζ hζ))
  have hgs : ContinuousOn g (sphere q ρ) := hg.continuousOn.mono sphere_subset_closedBall
  have hgc : DiffContOnCl ℂ g (ball q ρ) :=
    (hg.mono closure_ball_subset_closedBall).diffContOnCl
  obtain ⟨I, hI⟩ := exists_hermite p hρ hgs hp0
  have hpc : ContinuousOn (fun ζ => p.eval ζ) (sphere q ρ) := p.continuous.continuousOn
  -- the remainder term
  have hrem : ∀ z ∉ sphere q ρ, ∀ d > 0, (∀ ζ ∈ sphere q ρ, d ≤ ‖ζ - z‖) →
      ‖(2 * π * Complex.I : ℂ)⁻¹ • ∮ ζ in C(q, ρ), (ζ - z)⁻¹ • (g ζ * p.eval z / p.eval ζ)‖ ≤
        ρ * G * (‖p.eval z‖ / m₀) / d := by
    intro z _ d hd hdz
    have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hρ.le
      (f := fun ζ => (ζ - z)⁻¹ • (g ζ * p.eval z / p.eval ζ)) (c := q)
      (C := d⁻¹ * (G * ‖p.eval z‖ / m₀)) fun ζ hζ => by
        rw [norm_smul, norm_inv, norm_div, norm_mul]
        refine mul_le_mul (inv_anti₀ hd (hdz ζ hζ)) ?_ (by positivity) (by positivity)
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (hG ζ hζ) (norm_nonneg _))
          hm₀ (hp ζ hζ)
    refine h.trans (le_of_eq ?_)
    field_simp
  have hsplit : ∀ z ∉ sphere q ρ, I.eval z =
      (2 * π * Complex.I : ℂ)⁻¹ • (∮ ζ in C(q, ρ), (ζ - z)⁻¹ • g ζ) -
      (2 * π * Complex.I : ℂ)⁻¹ • ∮ ζ in C(q, ρ), (ζ - z)⁻¹ • (g ζ * p.eval z / p.eval ζ) := by
    intro z hz
    have hinv : ContinuousOn (fun ζ => (ζ - z)⁻¹) (sphere q ρ) :=
      ContinuousOn.inv₀ (by fun_prop) fun ζ hζ => sub_ne_zero.2 fun h => hz (h ▸ hζ)
    have i1 : CircleIntegrable (fun ζ => (ζ - z)⁻¹ • g ζ) q ρ :=
      (hinv.smul hgs).circleIntegrable hρ.le
    have i2 : CircleIntegrable (fun ζ => (ζ - z)⁻¹ • (g ζ * p.eval z / p.eval ζ)) q ρ :=
      (hinv.smul ((hgs.mul continuousOn_const).div hpc hp0)).circleIntegrable hρ.le
    rw [hI z hz, ← smul_sub, ← circleIntegral.integral_sub i1 i2]
    simp only [smul_sub]
  refine ⟨I, fun z hz d hd hdz => ?_, fun z hz d hd hdz => ?_, fun z hz => ?_⟩
  · have hz' : z ∉ sphere q ρ := fun h => by
      rw [mem_ball, mem_sphere.1 h] at hz; exact lt_irrefl _ hz
    rw [hsplit z hz', hgc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz, sub_sub_cancel_left,
      norm_neg]
    exact hrem z hz' d hd hdz
  · have hz' : z ∉ sphere q ρ := fun h => hz (sphere_subset_closedBall h)
    have h0 : ∮ ζ in C(q, ρ), (ζ - z)⁻¹ • g ζ = 0 := by
      have hinv : DifferentiableOn ℂ (fun ζ => (ζ - z)⁻¹) (closedBall q ρ) :=
        DifferentiableOn.fun_inv (by fun_prop) fun ζ hζ => sub_ne_zero.2 fun h => hz (h ▸ hζ)
      exact DiffContOnCl.circleIntegral_eq_zero hρ.le
        ((hinv.smul hg).mono closure_ball_subset_closedBall).diffContOnCl
    rw [hsplit z hz', h0, smul_zero, zero_sub, norm_neg]
    exact hrem z hz' d hd hdz
  · refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball q L) isBounded_ball
      (f := fun z => I.eval z) I.differentiable.diffContOnCl (fun w hw => ?_)
      (by rwa [closure_ball _ (by linarith : L ≠ 0)])
    rw [frontier_ball _ (by linarith : L ≠ 0)] at hw
    have hwd : ∀ ζ ∈ sphere q ρ, 1 ≤ ‖ζ - w‖ := fun ζ hζ => by
      have h1 : dist w q = L := hw
      have h2 : dist ζ q = ρ := hζ
      have := dist_triangle_left w q ζ
      rw [← dist_eq_norm]
      linarith
    have hw' : w ∉ sphere q ρ := fun h => by
      have := hwd w h
      simp at this
      linarith
    rw [hI w hw']
    have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hρ.le
      (f := fun ζ => (ζ - w)⁻¹ • (g ζ - g ζ * p.eval w / p.eval ζ)) (c := q)
      (C := G * (1 + M / m₀)) fun ζ hζ => by
        have h1 : ‖(ζ - w)⁻¹‖ ≤ 1 := by
          rw [norm_inv]; exact inv_le_one_of_one_le₀ (hwd ζ hζ)
        have h2 : ‖g ζ - g ζ * p.eval w / p.eval ζ‖ ≤ G * (1 + M / m₀) := by
          refine (norm_sub_le _ _).trans ?_
          rw [mul_add, mul_one, norm_div, norm_mul, ← mul_div_assoc]
          exact add_le_add (hG ζ hζ) (div_le_div₀ (mul_nonneg hG0 ((norm_nonneg _).trans (hM w hw)))
            (mul_le_mul (hG ζ hζ) (hM w hw) (norm_nonneg _) hG0) hm₀ (hp ζ hζ))
        rw [norm_smul]
        exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (one_mul _).le
    rw [mul_assoc ρ]
    exact h

end VolterraValues
