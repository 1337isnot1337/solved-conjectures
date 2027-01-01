import Conjectures.PythagoreanAverages.Phases
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Pythagorean averages: pretentious phases with finitely many values

A pretentious phase with finitely many values at the primes agrees with a Dirichlet character
outside a set of primes with finite reciprocal sum.  The archimedean twist is excluded by the
boundedness of `∑ cos (u log p) / p ^ σ` as `σ` decreases to `1` for `u ≠ 0`, which follows from
the nonvanishing of the zeta function on the line `Re s = 1`.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter Topology
open scoped ComplexConjugate

/-- The sum of `cos (u log p) / p ^ σ` over the primes. -/
def cosSum (σ u : ℝ) : ℝ := ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ) * Real.cos (u * Real.log p)

theorem summable_prime_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ) :=
  (Real.summable_nat_rpow.mpr (by linarith)).comp_injective Nat.Primes.coe_nat_injective

theorem summable_cosTerm {σ : ℝ} (hσ : 1 < σ) (u : ℝ) :
    Summable fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ) * Real.cos (u * Real.log p) := by
  refine (summable_prime_rpow hσ).of_norm_bounded fun p => ?_
  have h : 0 ≤ ((p : ℕ) : ℝ) ^ (-σ) := by positivity
  rw [norm_mul, Real.norm_of_nonneg h]
  exact mul_le_of_le_one_right h (Real.abs_cos_le_one _)

theorem prime_cpow {p : ℕ} (hp : 0 < p) (σ u : ℝ) :
    (p : ℂ) ^ (-((σ : ℂ) + u * Complex.I)) =
      (((p : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (-(u * Real.log p : ℝ) * Complex.I) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [neg_add, Complex.cpow_add _ _ hp', Complex.ofReal_cpow (Nat.cast_nonneg p)]
  congr 1
  · push_cast; rfl
  · rw [Complex.cpow_def_of_ne_zero hp', ← Complex.natCast_log]
    congr 1; push_cast; ring

/-- The cosine sums differ by a bounded amount from the logarithm of the zeta function. -/
theorem cosSum_sub_log_le {σ : ℝ} (hσ : 1 < σ) (u : ℝ) :
    |cosSum σ u - Real.log ‖riemannZeta (σ + u * Complex.I)‖| ≤
      ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
  set s : ℂ := σ + u * Complex.I
  have hs : 1 < s.re := by simpa [s] using hσ
  have hz : ∀ p : Nat.Primes, ‖((p : ℕ) : ℂ) ^ (-s)‖ = ((p : ℕ) : ℝ) ^ (-σ) := fun p => by
    rw [Complex.norm_natCast_cpow_of_pos p.2.pos]; simp [s]
  have hhalf : ∀ p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ) ≤ 1 / 2 := fun p => by
    have h2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
    calc ((p : ℕ) : ℝ) ^ (-σ) ≤ ((p : ℕ) : ℝ) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = ((p : ℕ) : ℝ)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos h2
  have hterm : ∀ p : Nat.Primes, ‖-Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s)) - ((p : ℕ) : ℂ) ^ (-s)‖ ≤
      ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
    intro p
    set z := ((p : ℕ) : ℂ) ^ (-s)
    have hz1 : ‖z‖ ≤ 1 / 2 := (hz p).trans_le (hhalf p)
    have h1 := Complex.norm_log_one_sub_inv_sub_self_le (z := z) (by linarith)
    have h2 : Complex.log (1 - z)⁻¹ = -Complex.log (1 - z) := by
      refine Complex.log_inv _ fun h => ?_
      have h3 : 0 < (1 - z).re := by
        rw [Complex.sub_re, Complex.one_re]
        linarith [(Complex.re_le_norm z)]
      have h4 : (1 - z).re ≤ 0 := by
        have h5 := (Complex.arg_eq_pi_iff.mp h).1
        exact h5.le
      linarith
    rw [h2] at h1
    refine h1.trans ?_
    have h3 : (1 - ‖z‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    have h4 : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 ≤ ‖z‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖z‖)]
    refine h4.trans ?_
    rw [hz p, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    have h5 : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.one_lt.le
    exact Real.rpow_le_rpow_of_exponent_le h5 (by push_cast; linarith)
  have hsz : Summable fun p : Nat.Primes => ((p : ℕ) : ℂ) ^ (-s) :=
    Summable.of_norm (by simpa only [hz] using summable_prime_rpow hσ)
  have hsq := summable_prime_rpow (show (1 : ℝ) < 2 by norm_num)
  have hsd := hsq.of_norm_bounded hterm
  have hsl : Summable fun p : Nat.Primes => -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s)) := by
    simpa using hsd.add hsz
  have h1 : Real.log ‖riemannZeta s‖ = (∑' p : Nat.Primes, -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s))).re := by
    rw [← riemannZeta_eulerProduct_exp_log hs, Complex.norm_exp, Real.log_exp]
  have h2 : cosSum σ u = (∑' p : Nat.Primes, ((p : ℕ) : ℂ) ^ (-s)).re := by
    rw [Complex.re_tsum hsz, cosSum]
    refine tsum_congr fun p => ?_
    rw [prime_cpow p.2.pos, Complex.re_ofReal_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re,
      Real.cos_neg]
  rw [h1, h2, ← Complex.sub_re, ← hsz.tsum_sub hsl]
  refine (Complex.abs_re_le_norm _).trans (tsum_of_norm_bounded hsq.hasSum fun p => ?_)
  rw [norm_sub_rev]; exact hterm p

/-- For `u ≠ 0` the cosine sums stay bounded as `σ` decreases to `1`. -/
theorem exists_cosSum_bound {u : ℝ} (hu : u ≠ 0) :
    ∃ C : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 2 → |cosSum σ u| ≤ C := by
  have hc : ContinuousOn (fun σ : ℝ => Real.log ‖riemannZeta (σ + u * Complex.I)‖)
      (Set.Icc 1 2) := by
    have h1 : ∀ σ : ℝ, 1 ≤ σ → riemannZeta (σ + u * Complex.I) ≠ 0 := fun σ hσ =>
      riemannZeta_ne_zero_of_one_le_re (by simpa using hσ)
    intro σ hσ
    have h2 : (σ : ℂ) + u * Complex.I ≠ 1 := fun h => hu (by simpa using congrArg Complex.im h)
    have h3 : ContinuousAt (fun σ : ℝ => riemannZeta (σ + u * Complex.I)) σ :=
      ContinuousAt.comp (f := fun σ : ℝ => (σ : ℂ) + u * Complex.I)
        (differentiableAt_riemannZeta h2).continuousAt (by fun_prop)
    exact (h3.norm.log (norm_ne_zero_iff.mpr (h1 σ hσ.1))).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) + C, fun σ h1 h2 => ?_⟩
  have h3 := hC σ ⟨h1.le, h2⟩
  rw [Real.norm_eq_abs] at h3
  have h4 := abs_add_le (cosSum σ u - Real.log ‖riemannZeta (σ + u * Complex.I)‖)
    (Real.log ‖riemannZeta (σ + u * Complex.I)‖)
  rw [sub_add_cancel] at h4
  linarith [cosSum_sub_log_le h1 u]

/-- The sums of `p ^ (-σ)` over the primes are unbounded as `σ` decreases to `1`. -/
theorem exists_cosSum_zero_gt (C : ℝ) : ∃ σ : ℝ, 1 < σ ∧ σ ≤ 2 ∧ C < cosSum σ 0 := by
  by_contra! hcon
  refine Nat.Primes.not_summable_one_div (summable_of_sum_le (c := C)
    (fun p => by positivity) fun s => ?_)
  have h1 : Tendsto (fun σ : ℝ => ∑ p ∈ s, ((p : ℕ) : ℝ) ^ (-σ)) (𝓝[>] 1)
      (𝓝 (∑ p ∈ s, ((p : ℕ) : ℝ) ^ (-(1 : ℝ)))) := by
    refine tendsto_finsetSum _ fun p _ => ?_
    have h2 : ((p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast p.2.ne_zero
    exact ((Real.continuousAt_const_rpow h2).comp continuousAt_neg).tendsto.mono_left
      nhdsWithin_le_nhds
  have h3 : ∑ p ∈ s, 1 / ((p : ℕ) : ℝ) = ∑ p ∈ s, ((p : ℕ) : ℝ) ^ (-(1 : ℝ)) :=
    sum_congr rfl fun p _ => by rw [Real.rpow_neg_one, one_div]
  rw [h3]
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioc_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with σ hσ
  refine le_trans ?_ (hcon σ hσ.1 hσ.2)
  rw [cosSum]
  simp only [zero_mul, Real.cos_zero, mul_one]
  exact (summable_prime_rpow hσ.1).sum_le_tsum s fun p _ => by positivity

open Polynomial in
theorem norm_sq_aeval (Q : ℝ[X]) (θ : ℝ) :
    ‖aeval (Complex.exp (θ * Complex.I)) Q‖ ^ 2 = ∑ j ∈ range (Q.natDegree + 1),
      ∑ k ∈ range (Q.natDegree + 1), Q.coeff j * Q.coeff k * Real.cos (((j : ℝ) - k) * θ) := by
  have h1 : aeval (Complex.exp (θ * Complex.I)) Q = ∑ j ∈ range (Q.natDegree + 1),
      (Q.coeff j : ℂ) * Complex.exp ((j * θ : ℝ) * Complex.I) := by
    rw [aeval_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [Complex.real_smul, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have h2 : ((‖aeval (Complex.exp (θ * Complex.I)) Q‖ ^ 2 : ℝ) : ℂ) =
      aeval (Complex.exp (θ * Complex.I)) Q * conj (aeval (Complex.exp (θ * Complex.I)) Q) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h3 := congrArg Complex.re h2
  rw [Complex.ofReal_re] at h3
  rw [h3, h1, map_sum, sum_mul_sum, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  have h4 : (Q.coeff j : ℂ) * Complex.exp ((j * θ : ℝ) * Complex.I) *
      conj ((Q.coeff k : ℂ) * Complex.exp ((k * θ : ℝ) * Complex.I)) =
      ((Q.coeff j * Q.coeff k : ℝ) : ℂ) *
        Complex.exp ((((j : ℝ) - k) * θ : ℝ) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    have : Complex.exp ((((j : ℝ) - k) * θ : ℝ) * Complex.I) =
        Complex.exp ((j * θ : ℝ) * Complex.I) * Complex.exp ((k * θ : ℝ) * -Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; push_cast; ring
  rw [h4, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

open Polynomial in
/-- For `t ≠ 0` and a monic real polynomial `Q`, the sums of `|Q(p^{it})|² / p ^ σ` over the
primes are unbounded as `σ` decreases to `1`. -/
theorem exists_trig_gt {t : ℝ} (ht : t ≠ 0) {Q : ℝ[X]} (hQ : Q.Monic) (C : ℝ) :
    ∃ σ : ℝ, 1 < σ ∧ C < ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ) *
      ‖aeval (Complex.exp ((t * Real.log p : ℝ) * Complex.I)) Q‖ ^ 2 := by
  set R := range (Q.natDegree + 1)
  have hb : ∀ y : ℕ × ℕ, ∃ K : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 2 → y.1 ≠ y.2 →
      -K ≤ Q.coeff y.1 * Q.coeff y.2 * cosSum σ (((y.1 : ℝ) - y.2) * t) := by
    intro y
    by_cases hy : y.1 = y.2
    · exact ⟨0, fun _ _ _ h => absurd hy h⟩
    · obtain ⟨K, hK⟩ := exists_cosSum_bound (u := ((y.1 : ℝ) - y.2) * t)
        (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hy)) ht)
      refine ⟨|Q.coeff y.1 * Q.coeff y.2| * K, fun σ h1 h2 _ => ?_⟩
      have h3 := mul_le_mul_of_nonneg_left (hK σ h1 h2) (abs_nonneg (Q.coeff y.1 * Q.coeff y.2))
      rw [← abs_mul] at h3
      exact (neg_le_neg h3).trans (neg_abs_le _)
  choose K hK using hb
  obtain ⟨σ, h1, h2, h3⟩ := exists_cosSum_zero_gt
    (max 0 (C + ∑ j ∈ R, ∑ k ∈ R, if j = k then 0 else K (j, k)))
  refine ⟨σ, h1, ?_⟩
  have h4 : ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ) *
      ‖aeval (Complex.exp ((t * Real.log p : ℝ) * Complex.I)) Q‖ ^ 2 =
      ∑ j ∈ R, ∑ k ∈ R, Q.coeff j * Q.coeff k * cosSum σ (((j : ℝ) - k) * t) := by
    simp only [norm_sq_aeval, mul_sum]
    have hsum : ∀ j k : ℕ, Summable fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ) *
        (Q.coeff j * Q.coeff k * Real.cos (((j : ℝ) - k) * (t * Real.log p))) := fun j k =>
      ((summable_cosTerm h1 (((j : ℝ) - k) * t)).mul_left (Q.coeff j * Q.coeff k)).congr
        fun p => by rw [mul_assoc (_ - _) t]; ring
    rw [Summable.tsum_finsetSum fun j _ => summable_sum fun k _ => hsum j k]
    refine sum_congr rfl fun j _ => ?_
    rw [Summable.tsum_finsetSum fun k _ => hsum j k]
    refine sum_congr rfl fun k _ => ?_
    rw [cosSum, ← tsum_mul_left]
    exact tsum_congr fun p => by rw [mul_assoc (_ - _) t]; ring
  rw [h4]
  have h5 : 0 < cosSum σ 0 := (le_max_left _ _).trans_lt h3
  have h6 : ∀ j ∈ R, ∑ k ∈ R, ((if j = k then Q.coeff j ^ 2 * cosSum σ 0 else 0) -
      if j = k then 0 else K (j, k)) ≤
      ∑ k ∈ R, Q.coeff j * Q.coeff k * cosSum σ (((j : ℝ) - k) * t) := by
    refine fun j _ => sum_le_sum fun k _ => ?_
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left rfl, ite_eq_left rfl, sub_self, zero_mul, sub_zero, sq]
    · rw [ite_eq_right hjk, ite_eq_right hjk, zero_sub]
      exact hK (j, k) σ h1 h2 hjk
  refine lt_of_lt_of_le ?_ (sum_le_sum h6)
  simp only [sum_sub_distrib]
  have h7 : ∑ j ∈ R, ∑ k ∈ R, (if j = k then Q.coeff j ^ 2 * cosSum σ 0 else 0) =
      ∑ j ∈ R, Q.coeff j ^ 2 * cosSum σ 0 :=
    sum_congr rfl fun j hj => by rw [sum_ite_eq, ite_eq_left hj]
  have h8 : cosSum σ 0 ≤ ∑ j ∈ R, Q.coeff j ^ 2 * cosSum σ 0 := by
    have := single_le_sum (f := fun j => Q.coeff j ^ 2 * cosSum σ 0) (s := R)
      (fun j _ => by positivity) (show Q.natDegree ∈ R from mem_range.mpr (Nat.lt_succ_self _))
    simpa [hQ.coeff_natDegree] using this
  rw [h7]
  linarith [(le_max_right 0 (C + ∑ j ∈ R, ∑ k ∈ R, if j = k then 0 else K (j, k))).trans_lt h3]

/-- The phase with the values of a Dirichlet character at the primes not dividing its modulus. -/
def NearChar (ξ : Phase) {k : ℕ} (χ : DirichletCharacter ℂ k) : Prop :=
  Summable fun p : Nat.Primes => (if phaseFun ξ p = χ ((p : ℕ) : ZMod k) then 0 else 1) /
    ((p : ℕ) : ℝ)

open Polynomial in
/-- **Pretentious phases with finitely many values.**  Such a phase agrees with a Dirichlet
character at all primes outside a set of finite reciprocal sum. -/
theorem nearChar_of_finite {ξ : Phase} (h : ξ ∈ pretSet)
    (hfin : (Set.range fun p : Nat.Primes => phaseFun ξ p).Finite) :
    ∃ (k : ℕ) (_ : NeZero k) (χ : DirichletCharacter ℂ k), NearChar ξ χ := by
  classical
  obtain ⟨k, hk, χ, t, hs⟩ := h
  refine ⟨k, hk, χ, ?_⟩
  have hbad : {p : Nat.Primes | χ ((p : ℕ) : ZMod k) = 0}.Finite := by
    refine Set.Finite.of_finite_image (f := fun p : Nat.Primes => (p : ℕ))
      ((Set.finite_Iic k).subset ?_) (Nat.Primes.coe_nat_injective.injOn)
    rintro _ ⟨p, hp, rfl⟩
    have h1 : ¬ IsUnit ((p : ℕ) : ZMod k) := fun h => by
      obtain ⟨u, hu⟩ := h
      have h2 := DirichletCharacter.unit_norm_eq_one χ u
      rw [hu, show χ ((p : ℕ) : ZMod k) = 0 from hp, norm_zero] at h2
      exact zero_ne_one h2
    rw [ZMod.isUnit_iff_coprime, p.2.coprime_iff_not_dvd, not_not] at h1
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hk.out) h1
  let w : Nat.Primes → ℂ := fun p => phaseFun ξ p * conj (χ ((p : ℕ) : ZMod k))
  have hwfin : (Set.range w).Finite := by
    refine ((hfin.prod (Set.finite_range fun a : ZMod k => χ a)).image
      fun y : ℂ × ℂ => y.1 * conj y.2).subset ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨(_, _), ⟨⟨p, rfl⟩, ⟨_, rfl⟩⟩, rfl⟩
  have hw1 : ∀ p : Nat.Primes, χ ((p : ℕ) : ZMod k) ≠ 0 → ‖w p‖ = 1 := by
    intro p hp
    have h1 := norm_twist_cases χ 0 p.2.pos
    simp only [twist, Complex.ofReal_zero, zero_mul, Complex.cpow_zero, mul_one] at h1
    rw [norm_mul, norm_phaseFun, one_mul, RCLike.norm_conj, h1.resolve_left hp]
  have hterm : ∀ p : Nat.Primes, distTerm (phaseFun ξ) (twist χ t) p =
      (1 - (w p * conj (Complex.exp ((t * Real.log p : ℝ) * Complex.I))).re) / ((p : ℕ) : ℝ) := by
    intro p
    have hp' : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
    have h1 : ((p : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) =
        Complex.exp ((t * Real.log p : ℝ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero hp', ← Complex.natCast_log]; congr 1; push_cast; ring
    rw [distTerm, twist, h1, map_mul]
    simp only [w, mul_assoc]
  have ht : t = 0 := by
    by_contra ht
    set V := hwfin.toFinset
    set Q : ℝ[X] := ∏ v ∈ V, (X ^ 2 - C (2 * v.re) * X + C 1) with hQ
    have hQm : Q.Monic := monic_prod_of_monic _ _ fun v _ => by monicity!
    have hfac : ∀ (z v : ℂ), ‖v‖ = 1 → ‖z‖ = 1 →
        ‖aeval z (X ^ 2 - C (2 * v.re) * X + C 1 : ℝ[X])‖ ≤ 2 * ‖z - v‖ := by
      intro z v hv hz
      have h1 : aeval z (X ^ 2 - C (2 * v.re) * X + C 1 : ℝ[X]) = (z - v) * (z - conj v) := by
        have h2 : v * conj v = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]; simp
        have h3 : v + conj v = ((2 * v.re : ℝ) : ℂ) := Complex.add_conj v
        simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one,
          Complex.coe_algebraMap]
        rw [Complex.ofReal_mul] at h3
        rw [← h3]
        linear_combination -h2
      rw [h1, norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      rw [RCLike.norm_conj, hz, hv]; norm_num
    obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ z v : ℂ, ‖z‖ = 1 → ‖v‖ = 1 → v ∈ V →
        ‖aeval z Q‖ ≤ K * ‖z - v‖ := by
      refine ⟨2 * ∏ v ∈ V, (2 + |2 * v.re|), by positivity, fun z v hz hv hvV => ?_⟩
      have hone : ∀ u ∈ V, ‖aeval z (X ^ 2 - C (2 * u.re) * X + C 1 : ℝ[X])‖ ≤ 2 + |2 * u.re| := by
        intro u _
        simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one,
          Complex.coe_algebraMap]
        refine (norm_add_le _ _).trans ?_
        have h1 := norm_sub_le (z ^ 2) ((((2 : ℝ) : ℂ) * (u.re : ℂ)) * z)
        rw [norm_pow, hz, norm_mul, hz, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_eq_abs] at h1
        rw [norm_one, ← Complex.ofReal_mul]; linarith
      have h1 : ∏ u ∈ V.erase v, (2 + |2 * u.re|) ≤ ∏ v ∈ V, (2 + |2 * v.re|) :=
        prod_le_prod_of_subset_of_one_le₀ (erase_subset _ _) (fun u _ => by positivity)
          fun u _ _ => by linarith [abs_nonneg (2 * u.re)]
      rw [hQ, map_prod, norm_prod, ← mul_prod_erase _ _ hvV]
      calc _ ≤ 2 * ‖z - v‖ * ∏ u ∈ V.erase v, (2 + |2 * u.re|) :=
            mul_le_mul (hfac z v hv hz) (prod_le_prod₀ (fun _ _ => norm_nonneg _)
              fun u hu => hone u (mem_of_mem_erase hu)) (prod_nonneg fun _ _ => norm_nonneg _)
              (by positivity)
        _ ≤ 2 * ‖z - v‖ * ∏ v ∈ V, (2 + |2 * v.re|) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    let e : Nat.Primes → ℂ := fun p => Complex.exp ((t * Real.log p : ℝ) * Complex.I)
    have he : ∀ p, ‖e p‖ = 1 := fun p => Complex.norm_exp_ofReal_mul_I _
    obtain ⟨K', hK'⟩ : ∃ K' : ℝ, ∀ p, ‖aeval (e p) Q‖ ^ 2 ≤ K' := by
      refine ⟨(∑ j ∈ range (Q.natDegree + 1), ‖Q.coeff j‖) ^ 2, fun p => ?_⟩
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [aeval_eq_sum_range]
      refine norm_sum_le_of_le _ fun j _ => ?_
      rw [norm_smul, norm_pow, he, one_pow, mul_one]
    have hsum : Summable fun p : Nat.Primes => ‖aeval (e p) Q‖ ^ 2 / ((p : ℕ) : ℝ) := by
      refine (Summable.of_norm_bounded_eventually (hs.mul_left (2 * K ^ 2)) ?_)
      filter_upwards [hbad.compl_mem_cofinite] with p hp
      have hwp := hw1 p hp
      rw [Real.norm_of_nonneg (by positivity), hterm, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (hK (e p) (w p) (he p) hwp (hwfin.mem_toFinset.mpr ⟨p, rfl⟩)) 2
      have h2 : ‖e p - w p‖ ^ 2 = 2 - 2 * (w p * conj (e p)).re := by
        rw [norm_sub_rev, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
          Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, he, hwp]; ring
      rw [mul_pow, h2] at h1
      refine h1.trans (le_of_eq ?_)
      change _ = 2 * K ^ 2 * (1 - (w p * conj (e p)).re)
      ring
    obtain ⟨σ, hσ, hgt⟩ := exists_trig_gt ht hQm
      (∑' p : Nat.Primes, ‖aeval (e p) Q‖ ^ 2 / ((p : ℕ) : ℝ))
    refine absurd hgt (not_lt.mpr (Summable.tsum_le_tsum (fun p => ?_) ?_ hsum))
    · rw [div_eq_inv_mul, ← Real.rpow_neg_one]
      have hp1 : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.one_lt.le
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)) (sq_nonneg _)
    · refine ((summable_prime_rpow hσ).mul_right K').of_norm_bounded fun p => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hK' p) (by positivity)
  subst ht
  have hVfin : ∃ δ : ℝ, 0 < δ ∧ ∀ p, ‖w p‖ = 1 → w p ≠ 1 → δ ≤ 1 - (w p).re := by
    have h1 : ((fun v : ℂ => 1 - v.re) '' {v ∈ Set.range w | ‖v‖ = 1 ∧ v ≠ 1}).Finite :=
      (hwfin.subset (Set.sep_subset _ _)).image _
    have h2 : ∀ v : ℂ, ‖v‖ = 1 → v ≠ 1 → 0 < 1 - v.re := by
      intro v hv hne
      refine lt_of_le_of_ne (by linarith [(Complex.re_le_norm v).trans_eq hv]) fun h => hne ?_
      have h3 : v.re = 1 := by linarith
      have h4 := Complex.normSq_eq_norm_sq v
      rw [Complex.normSq_apply, hv, h3] at h4
      exact Complex.ext h3 (by simpa using mul_self_eq_zero.mp (by linarith : v.im * v.im = 0))
    rcases Set.eq_empty_or_nonempty
      ((fun v : ℂ => 1 - v.re) '' {v ∈ Set.range w | ‖v‖ = 1 ∧ v ≠ 1}) with he | hne
    · refine ⟨1, one_pos, fun p h3 h4 => ?_⟩
      have : 1 - (w p).re ∈ (fun v : ℂ => 1 - v.re) '' {v ∈ Set.range w | ‖v‖ = 1 ∧ v ≠ 1} :=
        ⟨w p, ⟨⟨p, rfl⟩, h3, h4⟩, rfl⟩
      rw [he] at this; exact absurd this (Set.notMem_empty _)
    · obtain ⟨m, ⟨v, ⟨_, h3, h4⟩, rfl⟩, hmin⟩ := h1.exists_minimal hne
      refine ⟨1 - v.re, h2 v h3 h4, fun p h5 h6 => ?_⟩
      by_contra! hlt
      exact absurd (hmin (y := 1 - (w p).re) ⟨w p, ⟨⟨p, rfl⟩, h5, h6⟩, rfl⟩ hlt.le) (not_le.mpr hlt)
  obtain ⟨δ, hδ, hmin⟩ := hVfin
  refine Summable.of_norm_bounded_eventually (hs.mul_left δ⁻¹) ?_
  filter_upwards [hbad.compl_mem_cofinite] with p hp
  have hwp := hw1 p hp
  have e0 : Complex.exp (((0 : ℝ) * Real.log p : ℝ) * Complex.I) = 1 := by simp
  rw [Real.norm_of_nonneg (by positivity), hterm, e0, map_one, mul_one, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  split_ifs with h
  · exact mul_nonneg (by positivity) (by linarith [(Complex.re_le_norm (w p)).trans_eq hwp])
  · have h1 : w p ≠ 1 := fun h1 => h <| by
      have h2 := norm_twist_cases χ 0 p.2.pos
      simp only [twist, Complex.ofReal_zero, zero_mul, Complex.cpow_zero, mul_one] at h2
      have h3 : conj (χ ((p : ℕ) : ZMod k)) * χ ((p : ℕ) : ZMod k) = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h2.resolve_left hp]; simp
      calc phaseFun ξ p = phaseFun ξ p * (conj (χ ((p : ℕ) : ZMod k)) * χ ((p : ℕ) : ZMod k)) := by
            rw [h3, mul_one]
        _ = w p * χ ((p : ℕ) : ZMod k) := by simp only [w]; ring
        _ = _ := by rw [h1, one_mul]
    rw [inv_mul_eq_div, le_div_iff₀ hδ, one_mul]
    exact hmin p hwp h1

end PythagoreanAverages

end
