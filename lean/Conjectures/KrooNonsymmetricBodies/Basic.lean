import Conjectures.KrooNonconvexPolytopes.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Homogeneous approximation: definitions, gauge identities and two polynomial inequalities

`HasHomogeneousApproximation S` says that every continuous function on `S` is a uniform limit of
sums `h n + g n` of homogeneous polynomials of degrees `n` and `n + 1`. For a convex body with the
origin in its interior, the values of such sums on the boundary are related to the gauge of the
body by the three identities of Section 2 of the written proof.
-/

open Filter Topology Set

namespace KrooNonsymmetricBodies

variable {d : ℕ}

/-- `f` is the uniform limit on `S` of sums `h k + g k`, where `h k` and `g k` are real homogeneous
polynomials in `d` variables of degrees `N k` and `N k + 1`. Only the values of `f` on `S`
matter. -/
def IsPairLimit (S : Set (Fin d → ℝ)) (N : ℕ → ℕ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ h g : ℕ → MvPolynomial (Fin d) ℝ,
    (∀ k, (h k).IsHomogeneous (N k)) ∧ (∀ k, (g k).IsHomogeneous (N k + 1)) ∧
    TendstoUniformlyOn (fun k x ↦ MvPolynomial.eval x (h k) + MvPolynomial.eval x (g k)) f atTop S

/-- The homogeneous approximation property of a set `S` in `ℝ ^ d`: for every continuous function
`f` on `S` there are homogeneous polynomials `h n` of degree `n` and `g n` of degree `n + 1` such
that `h n + g n` converges to `f` uniformly on `S` as `n → ∞`. -/
def HasHomogeneousApproximation (S : Set (Fin d → ℝ)) : Prop :=
  ∀ f : (Fin d → ℝ) → ℝ, ContinuousOn f S → IsPairLimit S (fun n ↦ n) f

/-! ## The gauge -/

section Gauge

variable {K : Set (Fin d → ℝ)}

lemma gauge_pos_of_ne (hK : IsCompact K) (h0 : (0 : Fin d → ℝ) ∈ interior K) {x : Fin d → ℝ}
    (hx : x ≠ 0) : 0 < gauge K x :=
  (gauge_pos (absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 h0))
    ((NormedSpace.isVonNBounded_iff ℝ).2 hK.isBounded)).2 hx

lemma mem_frontier_iff_gauge (hc : Convex ℝ K) (h0 : (0 : Fin d → ℝ) ∈ interior K)
    {x : Fin d → ℝ} : x ∈ frontier K ↔ gauge K x = 1 :=
  (gauge_eq_one_iff_mem_frontier hc (mem_interior_iff_mem_nhds.1 h0)).symm

lemma one_lt_gauge_iff (hc : Convex ℝ K) (hK : IsCompact K) (h0 : (0 : Fin d → ℝ) ∈ interior K)
    {x : Fin d → ℝ} : 1 < gauge K x ↔ x ∉ K := by
  rw [← not_le, gauge_le_one_iff_mem_closure hc (mem_interior_iff_mem_nhds.1 h0),
    hK.isClosed.closure_eq]

lemma inv_gauge_smul_mem_frontier (hc : Convex ℝ K) (hK : IsCompact K)
    (h0 : (0 : Fin d → ℝ) ∈ interior K) {x : Fin d → ℝ} (hx : x ≠ 0) :
    (gauge K x)⁻¹ • x ∈ frontier K := by
  have h := gauge_pos_of_ne hK h0 hx
  rw [mem_frontier_iff_gauge hc h0, gauge_smul_of_nonneg (inv_nonneg.2 h.le), smul_eq_mul,
    inv_mul_cancel₀ h.ne']

/-- A linear functional that is at most one on `K` is at most the gauge of `K`. -/
lemma le_gauge_of_le_one {K : Set (Fin d → ℝ)} (h0 : (0 : Fin d → ℝ) ∈ interior K)
    {l : (Fin d → ℝ) →L[ℝ] ℝ} (hl : ∀ x ∈ K, l x ≤ 1) (x : Fin d → ℝ) : l x ≤ gauge K x := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  obtain ⟨r, hr0, hrb, y, hy, rfl⟩ := exists_lt_of_gauge_lt
    (absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 h0)) hb
  simp only [map_smul, smul_eq_mul]
  nlinarith [hl y hy]

/-- Identity (1): `g(x) + p(x) h(x) = p(x) ^ (n + 1) F(x / p(x))`, where `p` is the gauge of `K` and
`F = h + g`. -/
lemma gauge_identity (hK : IsCompact K) (h0 : (0 : Fin d → ℝ) ∈ interior K) {x : Fin d → ℝ}
    (hx : x ≠ 0) {n : ℕ} {h g : MvPolynomial (Fin d) ℝ} (hh : h.IsHomogeneous n)
    (hg : g.IsHomogeneous (n + 1)) :
    MvPolynomial.eval x g + gauge K x * MvPolynomial.eval x h = gauge K x ^ (n + 1) *
      (MvPolynomial.eval ((gauge K x)⁻¹ • x) h + MvPolynomial.eval ((gauge K x)⁻¹ • x) g) := by
  have hp := (gauge_pos_of_ne hK h0 hx).ne'
  rw [KrooNonconvexPolytopes.eval_smul_homogeneous hh,
    KrooNonconvexPolytopes.eval_smul_homogeneous hg]
  have h1 : gauge K x ^ (n + 1) * (gauge K x)⁻¹ ^ (n + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hp, one_pow]
  have h2 : gauge K x ^ n * (gauge K x)⁻¹ ^ n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hp, one_pow]
  linear_combination (-(MvPolynomial.eval x g)) * h1 -
    gauge K x * MvPolynomial.eval x h * h2

lemma eval_neg_point {n : ℕ} {h : MvPolynomial (Fin d) ℝ} (hh : h.IsHomogeneous n) (x : Fin d → ℝ) :
    MvPolynomial.eval (-x) h = (-1) ^ n * MvPolynomial.eval x h := by
  rw [← KrooNonconvexPolytopes.eval_smul_homogeneous hh, neg_one_smul]

/-- Identity (2), which is identity (1) at the point `-x`. -/
lemma gauge_identity_neg (hK : IsCompact K) (h0 : (0 : Fin d → ℝ) ∈ interior K) {x : Fin d → ℝ}
    (hx : x ≠ 0) {n : ℕ} {h g : MvPolynomial (Fin d) ℝ} (hh : h.IsHomogeneous n)
    (hg : g.IsHomogeneous (n + 1)) :
    MvPolynomial.eval x g - gauge K (-x) * MvPolynomial.eval x h =
      (-1) ^ (n + 1) * gauge K (-x) ^ (n + 1) *
        (MvPolynomial.eval ((gauge K (-x))⁻¹ • -x) h +
          MvPolynomial.eval ((gauge K (-x))⁻¹ • -x) g) := by
  have h1 := gauge_identity hK h0 (neg_ne_zero.2 hx) hh hg
  rw [mul_assoc, ← h1, eval_neg_point hh, eval_neg_point hg]
  have h2 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  linear_combination (gauge K (-x) * MvPolynomial.eval x h - MvPolynomial.eval x g) * h2

/-- Identity (3), the difference of (1) and (2). -/
lemma gauge_identity_sub (hK : IsCompact K) (h0 : (0 : Fin d → ℝ) ∈ interior K) {x : Fin d → ℝ}
    (hx : x ≠ 0) {n : ℕ} {h g : MvPolynomial (Fin d) ℝ} (hh : h.IsHomogeneous n)
    (hg : g.IsHomogeneous (n + 1)) :
    (gauge K x + gauge K (-x)) * MvPolynomial.eval x h =
      gauge K x ^ (n + 1) *
        (MvPolynomial.eval ((gauge K x)⁻¹ • x) h + MvPolynomial.eval ((gauge K x)⁻¹ • x) g) +
      (-1) ^ n * gauge K (-x) ^ (n + 1) *
        (MvPolynomial.eval ((gauge K (-x))⁻¹ • -x) h +
          MvPolynomial.eval ((gauge K (-x))⁻¹ • -x) g) := by
  linear_combination gauge_identity hK h0 hx hh hg - gauge_identity_neg hK h0 hx hh hg

end Gauge

/-! ## Polynomials in one variable -/

open Polynomial

private lemma rescaled_bound {P : ℝ[X]} {m : ℕ} (hP : P.natDegree ≤ m) {M τ : ℝ} (hM : 0 < M)
    (hτ : 0 < τ) (hb : ∀ t, -τ ≤ t → t ≤ 0 → |P.eval t| ≤ M) :
    (C M⁻¹ * P.comp (C (τ / 2) * X - C (τ / 2))).degree ≤ m ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, |(C M⁻¹ * P.comp (C (τ / 2) * X - C (τ / 2))).eval x| ≤ 1 := by
  constructor
  · refine natDegree_le_iff_degree_le.1 ((natDegree_C_mul_le _ _).trans ?_)
    refine natDegree_comp_le.trans ?_
    have : (C (τ / 2) * X - C (τ / 2)).natDegree ≤ 1 :=
      (natDegree_sub_C).le.trans ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    calc _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ this
      _ ≤ m := by omega
  · intro x hx
    have h1 := hb (τ / 2 * x - τ / 2) (by nlinarith [hx.1]) (by nlinarith [hx.2])
    simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_X, abs_mul, abs_inv, abs_of_pos hM]
    rwa [inv_mul_le_one₀ hM]

private lemma one_add_sq_half_le_cosh {s : ℝ} (hs : 0 ≤ s) : 1 + s ^ 2 / 2 ≤ Real.cosh s := by
  have h1 : s / 2 ≤ Real.sinh (s / 2) := Real.self_le_sinh_iff.2 (by positivity)
  have h2 := Real.cosh_two_mul (s / 2)
  rw [Real.cosh_sq, mul_div_cancel₀ s two_ne_zero] at h2
  nlinarith

/-- Chebyshev's extremal inequality outside an interval, with an explicit exponential bound. -/
lemma abs_eval_le_exp {P : ℝ[X]} {m : ℕ} (hP : P.natDegree ≤ m) {M τ : ℝ} (hM : 0 < M)
    (hτ : 0 < τ) (hb : ∀ t, -τ ≤ t → t ≤ 0 → |P.eval t| ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    |P.eval t| ≤ M * Real.exp (m * (2 * √(t / τ))) := by
  set x : ℝ := 1 + 2 * t / τ with hx
  have hx1 : 1 ≤ x := by rw [hx]; have : 0 ≤ 2 * t / τ := by positivity
                         linarith
  have key : ∀ Q : ℝ[X], Q.natDegree ≤ m → (∀ t, -τ ≤ t → t ≤ 0 → |Q.eval t| ≤ M) →
      Q.eval t ≤ M * Real.exp (m * (2 * √(t / τ))) := by
    intro Q hQ hQb
    obtain ⟨h1, h2⟩ := rescaled_bound hQ hM hτ hQb
    have h3 := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) hx1 h1 h2
    simp only [Function.iterate_zero, id_eq, eval_mul, eval_C, eval_comp, eval_sub, eval_X] at h3
    have h4 : τ / 2 * x - τ / 2 = t := by rw [hx]; field_simp; ring
    rw [h4, inv_mul_le_iff₀ hM] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ hM.le)
    set s : ℝ := 2 * √(t / τ) with hs
    have hs0 : 0 ≤ s := by positivity
    have h5 : x ≤ Real.cosh s := by
      have h6 := one_add_sq_half_le_cosh hs0
      have h7 : s ^ 2 = 4 * (t / τ) := by rw [hs, mul_pow, Real.sq_sqrt (by positivity)]; norm_num
      have h8 : x = 1 + s ^ 2 / 2 := by rw [h7, hx]; ring
      rwa [h8]
    have h9 : x = Real.cosh (Real.arcosh x) := (Real.cosh_arcosh hx1).symm
    have h10 : Real.arcosh x ≤ s := by
      have h11 : 0 ≤ Real.arcosh x := Real.arcosh_nonneg hx1
      have := Real.cosh_le_cosh.1 (h9 ▸ h5)
      rwa [abs_of_nonneg h11, abs_of_nonneg hs0] at this
    rw [h9, Chebyshev.T_real_cosh]
    have h12 : 0 ≤ (m : ℝ) * Real.arcosh x := mul_nonneg m.cast_nonneg (Real.arcosh_nonneg hx1)
    calc Real.cosh (((m : ℤ) : ℝ) * Real.arcosh x) ≤ Real.exp (m * Real.arcosh x) := by
          rw [Real.cosh_eq]
          have : Real.exp (-(((m : ℤ) : ℝ) * Real.arcosh x)) ≤ Real.exp (m * Real.arcosh x) :=
            Real.exp_le_exp.2 (by push_cast; linarith)
          push_cast at this ⊢
          linarith
      _ ≤ Real.exp (m * s) := Real.exp_le_exp.2 (by gcongr)
  refine abs_le.2 ⟨?_, key P hP hb⟩
  have := key (-P) (by rwa [natDegree_neg]) (fun t h1 h2 ↦ by simpa using hb t h1 h2)
  rw [eval_neg] at this
  linarith

/-- Markov's inequality at an endpoint of an interval of length `s`. -/
lemma abs_derivative_eval_zero_le {P : ℝ[X]} {m : ℕ} (hP : P.natDegree ≤ m) {M s : ℝ}
    (hM : 0 < M) (hs : 0 < s) (hb : ∀ t, -s ≤ t → t ≤ 0 → |P.eval t| ≤ M) :
    |(derivative P).eval 0| ≤ 2 * m ^ 2 * M / s := by
  have key : ∀ Q : ℝ[X], Q.natDegree ≤ m → (∀ t, -s ≤ t → t ≤ 0 → |Q.eval t| ≤ M) →
      (derivative Q).eval 0 ≤ 2 * m ^ 2 * M / s := by
    intro Q hQ hQb
    obtain ⟨h1, h2⟩ := rescaled_bound hQ hM hs hQb
    have h3 := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 1) le_rfl h1 h2
    have h4 := Chebyshev.iterate_derivative_T_eval_one (R := ℝ) m 1
    simp only [Finset.range_one, Finset.prod_singleton] at h4
    norm_num at h4
    simp only [Function.iterate_one] at h3
    rw [h4] at h3
    simp only [derivative_mul, derivative_C, derivative_comp, derivative_sub, derivative_X,
      eval_mul, eval_add, eval_C, eval_comp, eval_sub, eval_X] at h3
    norm_num at h3
    rw [le_div_iff₀ hs]
    rw [inv_mul_le_iff₀ hM] at h3
    linarith
  refine abs_le.2 ⟨?_, key P hP hb⟩
  have := key (-P) (by rwa [natDegree_neg]) (fun t h1 h2 ↦ by simpa using hb t h1 h2)
  rw [derivative_neg, eval_neg] at this
  linarith

/-- The restriction of a polynomial to a line is a polynomial in one variable. -/
lemma exists_line_restriction {n : ℕ} {h : MvPolynomial (Fin d) ℝ} (hh : h.totalDegree ≤ n)
    (v w : Fin d → ℝ) : ∃ P : ℝ[X], P.natDegree ≤ n ∧
      ∀ t : ℝ, P.eval t = MvPolynomial.eval (v + t • w) h := by
  refine ⟨MvPolynomial.aeval (fun i ↦ C (w i) * X + C (v i)) h, ?_, fun t ↦ ?_⟩
  · simpa using MvPolynomial.aeval_natDegree_le (n := 1) h hh _ (fun i ↦ natDegree_linear_le)
  · clear hh
    induction h using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp only [map_add, eval_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, eval_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X, eval_add,
        eval_C, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

end KrooNonsymmetricBodies
