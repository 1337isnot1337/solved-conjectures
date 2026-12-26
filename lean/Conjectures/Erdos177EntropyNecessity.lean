import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Subadditive
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-!
# The entropy threshold for progression discrepancy: necessity

Let `g` be positive and nondecreasing on the positive integers and `X_C` the set of two-sided
sign sequences whose sums over every finite progression of difference `d` are at most `C * g d`
in absolute value. If `∑ 1 / g d ^ 2` diverges then the number of length `N` words that satisfy
these inequalities internally is eventually below `exp (h * N)` for every `h > 0`. Hence `X_C`
has zero entropy for every `C`, so positive entropy for some `C` implies summability. In the
divergent case every spectral measure of a stationary law on `X_C` is singular.

The proof differs from the written one in two places. Words are counted through linear prediction
and a binomial bound, without Shannon entropy or martingales. The arc estimate bounds the
Dirichlet kernel from below on each arc, without Fatou's lemma.

The converse (a convergent series gives positive entropy) is not formalized here.
-/

noncomputable section

open MeasureTheory Finset Filter Metric
open scoped Real Topology ENNReal InnerProductSpace ComplexConjugate

namespace Erdos177EntropyNecessity

/-! ## Reduced residues and exponential sums -/

/-- The reduced residues modulo `d`, as natural numbers below `d`. -/
def red (d : ℕ) : Finset ℕ := (range d).filter fun a => d.Coprime a

/-- The point `a / d` of the circle. -/
def pt (a d : ℕ) : UnitAddCircle := (((a : ℝ) / d : ℝ) : UnitAddCircle)

/-- The Ramanujan sum: the `n`th character summed over the reduced fractions of denominator `d`. -/
def ram (n : ℤ) (d : ℕ) : ℂ := ∑ a ∈ red d, fourier n (pt a d)

lemma sum_range_gcd {M : Type*} [AddCommMonoid M] (f : ℝ → M) {d : ℕ} (hd : 0 < d) :
    ∑ a ∈ range d, f ((a : ℝ) / d) = ∑ j ∈ d.divisors, ∑ a ∈ red j, f ((a : ℝ) / j) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij' (fun p _ => p.2 * (d / p.1))
    (fun a _ => ⟨d / d.gcd a, a / d.gcd a⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, b⟩ h
    simp only [mem_sigma, Nat.mem_divisors, red, mem_filter, mem_range] at h ⊢
    obtain ⟨⟨hj, -⟩, hb, -⟩ := h
    have : 0 < d / j := Nat.div_pos (Nat.le_of_dvd hd hj) (Nat.pos_of_dvd_of_pos hj hd)
    calc b * (d / j) < j * (d / j) := Nat.mul_lt_mul_of_pos_right hb this
      _ = d := Nat.mul_div_cancel' hj
  · intro a ha
    rw [mem_range] at ha
    have hg : 0 < d.gcd a := Nat.gcd_pos_of_pos_left _ hd
    simp only [mem_sigma, Nat.mem_divisors, red, mem_filter, mem_range]
    exact ⟨⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d a), hd.ne'⟩,
      Nat.div_lt_div_of_lt_of_dvd (Nat.gcd_dvd_left d a) ha, Nat.coprime_div_gcd_div_gcd hg⟩
  · rintro ⟨j, b⟩ h
    simp only [mem_sigma, Nat.mem_divisors, red, mem_filter, mem_range] at h
    obtain ⟨⟨⟨k, hk⟩, -⟩, -, hc⟩ := h
    have hj : 0 < j := Nat.pos_of_mul_pos_right (hk ▸ hd)
    have hk0 : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hd)
    have h1 : d / j = k := by rw [hk, Nat.mul_div_cancel_left _ hj]
    have h2 : d.gcd (b * k) = k := by rw [hk, Nat.gcd_mul_right, hc.gcd_eq_one, one_mul]
    simp only [h1, h2, Nat.mul_div_cancel _ hk0]
    rw [hk, Nat.mul_div_cancel _ hk0]
  · intro a _
    have h1 : d / (d / d.gcd a) = d.gcd a := Nat.div_div_self (Nat.gcd_dvd_left d a) hd.ne'
    simp only [h1]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_right d a)
  · rintro ⟨j, b⟩ h
    simp only [mem_sigma, Nat.mem_divisors] at h
    obtain ⟨⟨⟨k, hk⟩, -⟩, -⟩ := h
    have hj : 0 < j := Nat.pos_of_mul_pos_right (hk ▸ hd)
    have hk0 : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hd)
    have h1 : d / j = k := by rw [hk, Nat.mul_div_cancel_left _ hj]
    simp only [h1]
    congr 1
    rw [hk]
    push_cast
    have : (k : ℝ) ≠ 0 := by positivity
    rw [mul_div_mul_right _ _ this]

lemma fourier_pt (n : ℤ) (a d : ℕ) :
    fourier n (pt a d) = Complex.exp (2 * π * Complex.I * n / d) ^ a := by
  rw [pt, fourier_coe_apply, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma sum_fourier_range (n : ℤ) {d : ℕ} (hd : 0 < d) :
    ∑ a ∈ range d, fourier n (pt a d) = if (d : ℤ) ∣ n then (d : ℂ) else 0 := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 : Complex.exp (2 * π * Complex.I * n / d) = 1 ↔ (d : ℤ) ∣ n := by
    rw [Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have h2 : (n : ℂ) = d * k := by
        have h2pi : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
        field_simp at hk
        linear_combination hk
      exact_mod_cast h2
    · rintro ⟨k, rfl⟩
      exact ⟨k, by push_cast; field_simp⟩
  simp_rw [fourier_pt]
  split_ifs with h
  · simp [h1.2 h]
  · have hne : Complex.exp (2 * π * Complex.I * n / d) ≠ 1 := fun e => h (h1.1 e)
    have hpow : Complex.exp (2 * π * Complex.I * n / d) ^ d = 1 := by
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨n, by field_simp⟩
    rw [geom_sum_eq hne, hpow, sub_self, zero_div]

lemma ram_eq_moebius (n : ℤ) {d : ℕ} (hd : 0 < d) :
    ram n d = ∑ x ∈ d.divisorsAntidiagonal,
      (ArithmeticFunction.moebius x.1 : ℂ) * if (x.2 : ℤ) ∣ n then (x.2 : ℂ) else 0 := by
  refine ((ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℂ)
    (f := ram n) (g := fun j => if (j : ℤ) ∣ n then (j : ℂ) else 0)).1 ?_ d hd).symm
  intro m hm
  rw [← sum_fourier_range n hm]
  exact (sum_range_gcd (fun t : ℝ => fourier n (t : UnitAddCircle)) hm).symm

lemma norm_ram_le {n : ℤ} (hn : n ≠ 0) {d : ℕ} (hd : 0 < d) :
    ‖ram n d‖ ≤ ∑ j ∈ n.natAbs.divisors, (j : ℝ) := by
  rw [ram_eq_moebius n hd,
    Nat.sum_divisorsAntidiagonal'
      (fun i j => (ArithmeticFunction.moebius i : ℂ) * if (j : ℤ) ∣ n then (j : ℂ) else 0)]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ j ∈ d.divisors, ‖(ArithmeticFunction.moebius (d / j) : ℂ) *
      if (j : ℤ) ∣ n then (j : ℂ) else 0‖
      ≤ if j ∈ n.natAbs.divisors then (j : ℝ) else 0 := by
    intro j _
    by_cases h : (j : ℤ) ∣ n
    · have hj : j ∈ n.natAbs.divisors :=
        Nat.mem_divisors.2 ⟨Int.natCast_dvd.1 h, Int.natAbs_ne_zero.2 hn⟩
      rw [ite_eq_left h, ite_eq_left hj, norm_mul, Complex.norm_natCast, Complex.norm_intCast]
      refine mul_le_of_le_one_left (Nat.cast_nonneg _) ?_
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    · rw [ite_eq_right h, mul_zero, norm_zero]
      split_ifs <;> positivity
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_ite_mem]
  exact Finset.sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => by positivity

lemma ram_zero {d : ℕ} : ram 0 d = d.totient := by
  simp only [ram, fourier_zero, sum_const, nsmul_eq_mul, mul_one]
  rw [Nat.totient_eq_card_coprime]
  rfl

lemma sum_inv_sq_tail (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Ioc 1 n, (1 : ℝ) / i ^ 2 ≤ 2 / 3 - 1 / (n + 1 / 2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [sum_Ioc_succ_top hn]
    have h0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have key : (1 : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ 1 / (n + 1 / 2) - 1 / (n + 1 + 1 / 2) := by
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    linarith

lemma moebius_term (n : ℕ) {i : ℕ} (hi : 0 < i) :
    (ArithmeticFunction.moebius i : ℝ) * n / (i : ℝ) ^ 2 - 1 / i
      ≤ (ArithmeticFunction.moebius i : ℝ) / i * ((n / i : ℕ) : ℝ) := by
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have h1 : (((n / i : ℕ)) : ℝ) ≤ n / i := Nat.cast_div_le
  have h2 : (n : ℝ) / i - 1 ≤ ((n / i : ℕ) : ℝ) := by
    have h3 : n < i * (n / i + 1) := Nat.lt_mul_div_succ n hi
    have h4 : (n : ℝ) < i * (((n / i : ℕ) : ℝ) + 1) := by exact_mod_cast h3
    rw [sub_le_iff_le_add, div_le_iff₀ hi']
    linarith
  have hμ : |(ArithmeticFunction.moebius i : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have h5 : |(ArithmeticFunction.moebius i : ℝ) / i * (((n / i : ℕ) : ℝ) - n / i)| ≤ 1 / i := by
    rw [abs_mul, abs_div, abs_of_pos hi']
    have h6 : |(((n / i : ℕ) : ℝ) - n / i)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    calc |(ArithmeticFunction.moebius i : ℝ)| / i * |(((n / i : ℕ) : ℝ) - n / i)|
        ≤ 1 / i * 1 := by gcongr
      _ = 1 / i := mul_one _
  have h7 := (abs_le.1 h5).1
  have h8 : (ArithmeticFunction.moebius i : ℝ) / i * (((n / i : ℕ) : ℝ) - n / i)
      = (ArithmeticFunction.moebius i : ℝ) / i * ((n / i : ℕ) : ℝ) -
        (ArithmeticFunction.moebius i : ℝ) * n / (i : ℝ) ^ 2 := by
    field_simp
  linarith

/-- A lower bound for the mean of `φ d / d`. -/
lemma sum_totient_div (n : ℕ) :
    (n : ℝ) / 6 - 2 ≤ ∑ d ∈ Ioc 0 n, (d.totient : ℝ) / d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hphi : ∀ d ∈ Ioc 0 n, (d.totient : ℝ) / d
      = ∑ x ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℝ) / x.1 := by
    intro d hd
    rw [mem_Ioc] at hd
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.1.ne'
    have h := ram_eq_moebius 0 hd.1
    rw [ram_zero] at h
    simp only [dvd_zero, ite_true] at h
    have h' : (d.totient : ℝ)
        = ∑ x ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℝ) * x.2 := by
      exact_mod_cast h
    rw [h', Finset.sum_div]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have hx2 : (x.1 : ℝ) * x.2 = d := by exact_mod_cast hx.1
    have h1 : (x.1 : ℝ) ≠ 0 := left_ne_zero_of_mul (hx2 ▸ hd')
    rw [div_eq_div_iff hd' h1, ← hx2]
    ring
  have hsw : ∑ d ∈ Ioc 0 n, ∑ x ∈ d.divisorsAntidiagonal,
      (ArithmeticFunction.moebius x.1 : ℝ) / x.1
      = ∑ i ∈ Ioc 0 n, (ArithmeticFunction.moebius i : ℝ) / i * ((n / i : ℕ) : ℝ) := by
    let f : ArithmeticFunction ℝ := ⟨fun i => (ArithmeticFunction.moebius i : ℝ) / i, by simp⟩
    have h := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum f
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ) n
    have hz : ∀ j : ℕ, j ≠ 0 → (ArithmeticFunction.zeta : ArithmeticFunction ℝ) j = 1 := by
      intro j hj
      simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hj]
    have h1 : ∀ d ∈ Ioc 0 n, (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) d
        = ∑ x ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℝ) / x.1 := by
      intro d _
      rw [ArithmeticFunction.mul_apply]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Nat.mem_divisorsAntidiagonal] at hx
      rw [hz x.2 (right_ne_zero_of_mul (hx.1 ▸ hx.2)), mul_one]
      rfl
    rw [Finset.sum_congr rfl h1] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun j hj => hz j (mem_Ioc.1 hj).1.ne', sum_const, Nat.card_Ioc]
    simp [f]
  rw [Finset.sum_congr rfl hphi, hsw]
  refine le_trans ?_ (Finset.sum_le_sum fun i hi => moebius_term n (mem_Ioc.1 hi).1)
  rw [sum_sub_distrib]
  have h1 : ∑ i ∈ Ioc 0 n, (1 : ℝ) / i ≤ 1 + Real.log n := by
    have h := harmonic_le_one_add_log n
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    have hI : Icc 1 n = Ioc 0 n := by
      ext x
      simp only [mem_Icc, mem_Ioc]
      omega
    rw [hI] at h
    simpa only [one_div] using h
  have h2 : (n : ℝ) / 3 ≤ ∑ i ∈ Ioc 0 n, (ArithmeticFunction.moebius i : ℝ) * n / (i : ℝ) ^ 2 := by
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le 1) hn]
    have h01 : Ioc 0 1 = {1} := by decide
    rw [h01, sum_singleton]
    have h3 : -((n : ℝ) * ∑ i ∈ Ioc 1 n, (1 : ℝ) / i ^ 2)
        ≤ ∑ i ∈ Ioc 1 n, (ArithmeticFunction.moebius i : ℝ) * n / (i : ℝ) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hμ : (-1 : ℝ) ≤ ArithmeticFunction.moebius i := by
        exact_mod_cast (abs_le.1 (ArithmeticFunction.abs_moebius_le_one (n := i))).1
      rw [mul_one_div, ← neg_div]
      gcongr
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h4 := sum_inv_sq_tail n hn
    have h5 : ∑ i ∈ Ioc 1 n, (1 : ℝ) / i ^ 2 ≤ 2 / 3 :=
      h4.trans (sub_le_self _ (by positivity))
    have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, Nat.cast_one,
      one_pow, div_one]
    linarith
  have h3 : Real.log n ≤ n / 6 + 1 := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / 6 by positivity)
    rw [Real.log_div hn'.ne' (by norm_num)] at h4
    have h5 : Real.log 6 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h6 := Real.exp_one_gt_d9
      have h7 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      nlinarith
    linarith
  linarith

/-- Summation by parts against a nonincreasing weight. -/
lemma abel_lower (u b : ℕ → ℝ) (c K : ℝ) (hu : ∀ n, 1 ≤ n → 0 ≤ u n)
    (hanti : ∀ n, 1 ≤ n → u (n + 1) ≤ u n)
    (hb : ∀ n : ℕ, c * n - K ≤ ∑ d ∈ Ioc 0 n, b d) (Q : ℕ) (hQ : 1 ≤ Q) :
    c * (∑ d ∈ Ioc 0 Q, u d) - K * u 1 ≤ ∑ d ∈ Ioc 0 Q, u d * b d := by
  have key : c * (∑ d ∈ Ioc 0 Q, u d) - K * u 1 + u Q * ((∑ d ∈ Ioc 0 Q, b d) - c * Q + K)
      ≤ ∑ d ∈ Ioc 0 Q, u d * b d := by
    induction Q, hQ using Nat.le_induction with
    | base =>
      have h01 : Ioc 0 1 = {1} := by decide
      simp only [h01, sum_singleton, Nat.cast_one, mul_one]
      apply le_of_eq
      ring
    | succ n hn ih =>
      simp only [sum_Ioc_succ_top (Nat.zero_le n)]
      have h0 : 0 ≤ (∑ d ∈ Ioc 0 n, b d) - c * n + K := by linarith [hb n]
      have h1 := mul_le_mul_of_nonneg_right (hanti n hn) h0
      push_cast
      nlinarith
  have h0 : 0 ≤ (∑ d ∈ Ioc 0 Q, b d) - c * Q + K := by linarith [hb Q]
  have := mul_nonneg (hu Q hQ) h0
  linarith

/-! ## The arcs around reduced fractions -/

/-- The arc of radius `u / d` around `a / d`. -/
def arc (d : ℕ) (u : ℝ) (a : ℕ) : Set UnitAddCircle := closedBall (pt a d) (u / d)

/-- The indicator of the union of the arcs of denominator `d`. -/
def arcs (d : ℕ) (u : ℝ) (t : UnitAddCircle) : ℝ := ∑ a ∈ red d, (arc d u a).indicator 1 t

lemma norm_int_div {k : ℤ} {L : ℕ} (hL : 0 < L) (h : ¬ (L : ℤ) ∣ k) :
    1 / (L : ℝ) ≤ ‖((k / L : ℝ) : UnitAddCircle)‖ := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [UnitAddCircle.norm_eq]
  set r := round ((k : ℝ) / L)
  have h1 : (k : ℝ) / L - r = ((k - L * r : ℤ) : ℝ) / L := by
    push_cast
    field_simp
  rw [h1, abs_div, abs_of_pos hL']
  gcongr
  have h2 : k - L * r ≠ 0 := fun e => h ⟨r, by omega⟩
  exact_mod_cast Int.one_le_abs h2

lemma arc_disjoint {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : u < 1 / 2) :
    Set.Pairwise (red d : Set ℕ) (Function.onFun Disjoint (arc d u)) := by
  intro a ha a' ha' hne
  simp only [red, coe_filter, mem_range, Set.mem_ofPred_eq] at ha ha'
  rw [Function.onFun, Set.disjoint_left]
  intro t h1 h2
  rw [arc, mem_closedBall] at h1 h2
  have h3 : dist (pt a d) (pt a' d) ≤ u / d + u / d := by
    refine (dist_triangle _ t _).trans (add_le_add ?_ h2)
    rwa [dist_comm]
  have h4 : ¬ (d : ℤ) ∣ (a : ℤ) - a' := by
    rintro h
    have h5 := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
    omega
  have h6 := norm_int_div hd h4
  have h7 : dist (pt a d) (pt a' d) = ‖((((((a : ℤ) - a' : ℤ) : ℝ) / d : ℝ)) : UnitAddCircle)‖ := by
    rw [dist_eq_norm, pt, pt, ← AddCircle.coe_sub]
    congr 2
    push_cast
    ring
  have h8 : u / d + u / d < 1 / d := by
    rw [← add_div]
    have : (0 : ℝ) < d := by exact_mod_cast hd
    gcongr
    linarith
  push_cast at h6 h7
  linarith

lemma volume_real_arc {d : ℕ} (hd : 0 < d) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) (a : ℕ) :
    volume.real (arc d u a) = 2 * (u / d) := by
  have h1 : u / d ≤ u := div_le_self hu0 (by exact_mod_cast hd)
  have h0 : 0 ≤ u / d := by positivity
  rw [measureReal_def, arc, AddCircle.volume_closedBall, min_eq_right (by linarith),
    ENNReal.toReal_ofReal (by positivity)]

lemma card_small_residues (L : ℕ) (hL : 0 < L) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (((range L).filter fun z : ℕ => z ≠ 0 ∧ ‖(((z : ℝ) / L : ℝ) : UnitAddCircle)‖ ≤ ρ).card : ℝ)
      ≤ 2 * (L * ρ) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  set M := ⌊(L : ℝ) * ρ⌋₊
  have hsub : ((range L).filter fun z : ℕ => z ≠ 0 ∧ ‖(((z : ℝ) / L : ℝ) : UnitAddCircle)‖ ≤ ρ)
      ⊆ Ioc 0 M ∪ Ico (L - M) L := by
    intro z hz
    rw [mem_filter, mem_range, AddCircle.norm_eq' 1 one_pos] at hz
    obtain ⟨hzL, hz0, hz⟩ := hz
    simp only [inv_one, one_mul] at hz
    rw [mem_union, mem_Ioc, mem_Ico]
    set r := round ((z : ℝ) / L)
    have h1 : (z : ℝ) / L - r = (z - L * r) / L := by field_simp
    rw [h1, abs_div, abs_of_pos hL', div_le_iff₀ hL', mul_comm] at hz
    have h2 : (((z : ℤ) - L * r).natAbs : ℝ) ≤ L * ρ := by
      rw [Nat.cast_natAbs]
      push_cast
      rw [mul_comm (L : ℝ) (r : ℝ), mul_comm (L : ℝ) ρ]
      exact hz
    have h3 : ((z : ℤ) - L * r).natAbs ≤ M := Nat.le_floor h2
    rcases le_or_gt r 0 with hr | hr
    · left
      have h4 : 0 ≤ -((L : ℤ) * r) := by
        have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg L) hr
        omega
      omega
    · right
      have h4 : (L : ℤ) ≤ (L : ℤ) * r :=
        le_mul_of_one_le_right (Int.natCast_nonneg L) (by omega)
      omega
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Ioc, Nat.card_Ico] at h1
  have h2 : ((range L).filter fun z : ℕ => z ≠ 0 ∧
      ‖(((z : ℝ) / L : ℝ) : UnitAddCircle)‖ ≤ ρ).card ≤ 2 * M := by omega
  have h3 : (M : ℝ) ≤ L * ρ := Nat.floor_le (by positivity)
  have h4 : (((range L).filter fun z : ℕ => z ≠ 0 ∧
      ‖(((z : ℝ) / L : ℝ) : UnitAddCircle)‖ ≤ ρ).card : ℝ) ≤ 2 * M := by exact_mod_cast h2
  linarith

/-- The number of pairs of reduced centres of two different denominators within distance `ρ`. -/
lemma card_close_pairs {d b : ℕ} (hd : 0 < d) (hb : 0 < b) (hne : d ≠ b) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (((red d ×ˢ red b).filter fun p => dist (pt p.1 d) (pt p.2 b) ≤ ρ).card : ℝ)
      ≤ 2 * d * b * ρ := by
  set P := (red d ×ˢ red b).filter fun p => dist (pt p.1 d) (pt p.2 b) ≤ ρ with hP
  set g := d.gcd b with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  set d' := d / g with hd'
  set b' := b / g with hb'
  have hdd : g * d' = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d b)
  have hbb : g * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right d b)
  have hco : d'.Coprime b' := Nat.coprime_div_gcd_div_gcd hg0
  have hd'0 : 0 < d' := Nat.pos_of_mul_pos_left (hdd.symm ▸ hd)
  have hb'0 : 0 < b' := Nat.pos_of_mul_pos_left (hbb.symm ▸ hb)
  set L := d * b' with hL
  have hL0 : 0 < L := Nat.mul_pos hd hb'0
  have hLb : (L : ℤ) = b * d' := by
    have : d * b' = b * d' := by
      rw [← hdd, ← hbb]
      ring
    exact_mod_cast this
  let key : ℕ × ℕ → ℤ := fun p => (p.1 : ℤ) * b' - p.2 * d'
  let z : ℕ × ℕ → ℕ := fun p => (key p % (L : ℤ)).toNat
  have hmem : ∀ p ∈ P, (p.1 < d ∧ d.Coprime p.1) ∧ (p.2 < b ∧ b.Coprime p.2) ∧
      dist (pt p.1 d) (pt p.2 b) ≤ ρ := by
    intro p hp
    simp only [hP, mem_filter, mem_product, red, mem_range] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  have hzcast : ∀ p, (z p : ℤ) = key p % L := fun p =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hL0.ne'))
  have hz : ∀ p ∈ P, z p ∈ (range L).filter
      fun z : ℕ => z ≠ 0 ∧ ‖(((z : ℝ) / L : ℝ) : UnitAddCircle)‖ ≤ ρ := by
    intro p hp
    obtain ⟨⟨h1, c1⟩, ⟨h2, c2⟩, hdist⟩ := hmem p hp
    rw [mem_filter, mem_range]
    have hlt : z p < L := by
      have := Int.emod_lt_of_pos (key p) (show (0 : ℤ) < L by exact_mod_cast hL0)
      have := hzcast p
      omega
    refine ⟨hlt, fun h0 => ?_, ?_⟩
    · have h3 : (L : ℤ) ∣ key p := by
        refine Int.dvd_of_emod_eq_zero ?_
        rw [← hzcast, h0, Nat.cast_zero]
      have h4 : key p = 0 := by
        refine Int.eq_zero_of_abs_lt_dvd h3 ?_
        have hA : p.1 * b' < L := Nat.mul_lt_mul_of_pos_right h1 hb'0
        have hB : p.2 * d' < L := by
          have : p.2 * d' < b * d' := Nat.mul_lt_mul_of_pos_right h2 hd'0
          have : (L : ℤ) = ((b * d' : ℕ) : ℤ) := by exact_mod_cast hLb
          omega
        have hA' : (p.1 : ℤ) * b' < L := by exact_mod_cast hA
        have hB' : (p.2 : ℤ) * d' < L := by exact_mod_cast hB
        have : (0 : ℤ) ≤ (p.1 : ℤ) * b' := by positivity
        have : (0 : ℤ) ≤ (p.2 : ℤ) * d' := by positivity
        rw [abs_lt]
        constructor <;> simp only [key] <;> linarith
      have h5 : p.1 * b' = p.2 * d' := by
        have : (p.1 : ℤ) * b' = p.2 * d' := by simp only [key] at h4; omega
        exact_mod_cast this
      have h6 : p.1 * b = p.2 * d := by
        calc p.1 * b = g * (p.1 * b') := by rw [← hbb]; ring
          _ = p.2 * d := by rw [h5, ← hdd]; ring
      have h7 : d ∣ b := c1.dvd_of_dvd_mul_left ⟨p.2, by rw [h6, mul_comm]⟩
      have h8 : b ∣ d := c2.dvd_of_dvd_mul_left ⟨p.1, by rw [← h6, mul_comm]⟩
      exact hne (Nat.dvd_antisymm h7 h8)
    · have h3 : ((((z p : ℕ) : ℝ) / L : ℝ) : UnitAddCircle) = pt p.1 d - pt p.2 b := by
        have h4 : (z p : ℤ) = key p - L * (key p / L) := by
          rw [hzcast, Int.emod_def]
        have h5 : ((z p : ℕ) : ℝ) = (key p : ℝ) - L * ((key p / L : ℤ) : ℝ) := by
          exact_mod_cast h4
        have h6 : ((z p : ℕ) : ℝ) / L = (p.1 : ℝ) / d - (p.2 : ℝ) / b
            - ((key p / L : ℤ) : ℝ) := by
          have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL0.ne'
          have e1 : (p.1 : ℝ) / d = (p.1 : ℝ) * b' / L := by
            have : (b' : ℝ) ≠ 0 := by exact_mod_cast hb'0.ne'
            rw [hL]
            push_cast
            rw [mul_div_mul_right _ _ this]
          have e2 : (p.2 : ℝ) / b = (p.2 : ℝ) * d' / L := by
            have : (d' : ℝ) ≠ 0 := by exact_mod_cast hd'0.ne'
            have hLr' : (L : ℝ) = b * d' := by exact_mod_cast hLb
            rw [hLr', mul_div_mul_right _ _ this]
          rw [h5, e1, e2]
          simp only [key]
          push_cast
          field_simp
        have h7 : ((((key p / L : ℤ)) : ℝ) : UnitAddCircle) = 0 :=
          (AddCircle.coe_eq_zero_iff 1).2 ⟨key p / L, by simp⟩
        rw [h6, AddCircle.coe_sub, h7, sub_zero, AddCircle.coe_sub]
        rfl
      rw [h3, ← dist_eq_norm]
      exact hdist
  have hfib : ∀ w ∈ (range L).filter
      (fun z : ℕ => z ≠ 0 ∧ ‖(((z : ℝ) / L : ℝ) : UnitAddCircle)‖ ≤ ρ),
      (P.filter fun p => z p = w).card ≤ g := by
    intro w _
    have : (P.filter fun p => z p = w).card ≤ (range g).card := by
      refine card_le_card_of_injOn (fun p => p.1 / d') (fun p hp => ?_) (fun p hp q hq h => ?_)
      · simp only [coe_filter, Set.mem_ofPred_eq] at hp
        rw [coe_range, Set.mem_Iio]
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm, hdd]; exact (hmem p hp.1).1.1)
      · simp only [coe_filter, Set.mem_ofPred_eq] at hp hq
        have h1 : key p % (L : ℤ) = key q % L := by
          rw [← hzcast, ← hzcast, hp.2, hq.2]
        have h2 : (L : ℤ) ∣ key p - key q := Int.ModEq.dvd h1.symm
        have h3 : (d' : ℤ) ∣ ((p.1 : ℤ) - q.1) * b' := by
          have h4 : (d' : ℤ) ∣ key p - key q :=
            dvd_trans ⟨b, by rw [hLb, mul_comm]⟩ h2
          have h5 : ((p.1 : ℤ) - q.1) * b'
              = (key p - key q) + d' * ((p.2 : ℤ) - q.2) := by
            simp only [key]
            ring
          rw [h5]
          exact dvd_add h4 (dvd_mul_right _ _)
        have h6 : (d' : ℤ) ∣ (p.1 : ℤ) - q.1 := by
          refine Int.dvd_of_dvd_mul_left_of_gcd_one h3 ?_
          rw [Int.gcd_natCast_natCast]
          exact hco
        have h7 : p.1 = q.1 := by
          have h8 : q.1 % d' = p.1 % d' := (Nat.modEq_iff_dvd.2 h6)
          have h9 := Nat.div_add_mod p.1 d'
          have h10 := Nat.div_add_mod q.1 d'
          simp only at h
          rw [h, ← h8] at h9
          omega
        have h11 : (b : ℤ) ∣ (q.2 : ℤ) - p.2 := by
          have h12 : key p - key q = (d' : ℤ) * ((q.2 : ℤ) - p.2) := by
            simp only [key, h7]
            ring
          rw [h12, hLb, mul_comm (b : ℤ)] at h2
          exact Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hd'0.ne') h2
        have h13 : p.2 = q.2 := by
          have h14 := (hmem p hp.1).2.1.1
          have h15 := (hmem q hq.1).2.1.1
          have h16 := Int.eq_zero_of_abs_lt_dvd h11 (by rw [abs_lt]; omega)
          omega
        exact Prod.ext h7 h13
    simpa using this
  have h1 : P.card ≤ g * ((range L).filter
      fun z : ℕ => z ≠ 0 ∧ ‖(((z : ℝ) / L : ℝ) : UnitAddCircle)‖ ≤ ρ).card := by
    rw [card_eq_sum_card_fiberwise hz, mul_comm]
    exact sum_le_card_nsmul _ _ _ hfib
  have h2 := card_small_residues L hL0 ρ hρ
  have h3 : (P.card : ℝ) ≤ g * ((range L).filter
      fun z : ℕ => z ≠ 0 ∧ ‖(((z : ℝ) / L : ℝ) : UnitAddCircle)‖ ≤ ρ).card := by exact_mod_cast h1
  refine h3.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg g)).trans (le_of_eq ?_))
  have h4 : (g : ℝ) * L = d * b := by
    have : g * L = d * b := by
      rw [hL, ← hbb]
      ring
    exact_mod_cast this
  calc (g : ℝ) * (2 * (L * ρ)) = 2 * ((g : ℝ) * L) * ρ := by ring
    _ = 2 * d * b * ρ := by rw [h4]; ring

/-- Arcs of two different denominators are nearly independent. -/
lemma sum_inter_arc {d b : ℕ} (hd : 0 < d) (hb : 0 < b) (hne : d ≠ b) {u v : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2) :
    ∑ a ∈ red d, ∑ a' ∈ red b, volume.real (arc d u a ∩ arc b v a') ≤ 8 * u * v := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set r := u / d
  set s := v / b
  have hr : 0 ≤ r := by positivity
  have hs : 0 ≤ s := by positivity
  set m := min (2 * r) (2 * s)
  have hm : 0 ≤ m := le_min (by positivity) (by positivity)
  have h1 : ∀ p ∈ red d ×ˢ red b, volume.real (arc d u p.1 ∩ arc b v p.2)
      ≤ if dist (pt p.1 d) (pt p.2 b) ≤ r + s then m else 0 := by
    intro p _
    split_ifs with h
    · refine le_min ?_ ?_
      · exact (measureReal_mono Set.inter_subset_left).trans_eq (volume_real_arc hd hu0 hu _)
      · exact (measureReal_mono Set.inter_subset_right).trans_eq (volume_real_arc hb hv0 hv _)
    · have h2 : arc d u p.1 ∩ arc b v p.2 = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro t ⟨h3, h4⟩
        rw [arc, mem_closedBall] at h3 h4
        rw [dist_comm] at h3
        exact h ((dist_triangle _ t _).trans (add_le_add h3 h4))
      simp [h2]
  rw [← sum_product']
  refine (sum_le_sum h1).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (card_close_pairs hd hb hne (add_nonneg hr hs)) hm).trans ?_
  have h5 : (r + s) * m ≤ 4 * r * s := by
    have h6 := mul_le_mul_of_nonneg_left (min_le_right (2 * r) (2 * s)) hr
    have h7 := mul_le_mul_of_nonneg_left (min_le_left (2 * r) (2 * s)) hs
    change r * m ≤ r * (2 * s) at h6
    change s * m ≤ s * (2 * r) at h7
    linarith
  have h8 : (d : ℝ) * r = u := mul_div_cancel₀ _ hd'.ne'
  have h9 : (b : ℝ) * s = v := mul_div_cancel₀ _ hb'.ne'
  calc 2 * (d : ℝ) * b * (r + s) * m = 2 * d * b * ((r + s) * m) := by ring
    _ ≤ 2 * d * b * (4 * r * s) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = 8 * ((d : ℝ) * r) * ((b : ℝ) * s) := by ring
    _ = 8 * u * v := by rw [h8, h9]

lemma memLp_arcs (d : ℕ) (u : ℝ) : MemLp (fun t => (arcs d u t : ℂ)) 2 volume := by
  have h : (fun t => (arcs d u t : ℂ))
      = fun t => ∑ a ∈ red d, (arc d u a).indicator (fun _ => (1 : ℂ)) t := by
    ext t
    rw [arcs, Complex.ofReal_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : t ∈ arc d u a <;> simp [h]
  rw [h]
  exact memLp_finsetSum _ fun a _ => (memLp_const 1).indicator
    (measurableSet_closedBall.nullMeasurableSet : NullMeasurableSet (arc d u a) volume)

lemma integral_arcs_mul {f : UnitAddCircle → ℂ} (hf : Integrable f) (d : ℕ) (u : ℝ) :
    ∫ t, (arcs d u t : ℂ) * f t = ∑ a ∈ red d, ∫ t in arc d u a, f t := by
  have h : (fun t => (arcs d u t : ℂ) * f t)
      = fun t => ∑ a ∈ red d, (arc d u a).indicator f t := by
    ext t
    rw [arcs, Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : t ∈ arc d u a <;> simp [h]
  rw [h, integral_finsetSum _ fun a _ => hf.indicator (s := arc d u a) measurableSet_closedBall]
  exact sum_congr rfl fun a _ => integral_indicator measurableSet_closedBall

lemma fourier_add_point (n : ℤ) (x y : UnitAddCircle) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

lemma integrable_fourier (n : ℤ) : Integrable (fun t : UnitAddCircle => fourier n t) :=
  (map_continuous _).integrable_of_hasCompactSupport (.of_compactSpace _)

lemma integral_fourier_ball (n : ℤ) (c : UnitAddCircle) (r : ℝ) :
    ∫ t in closedBall c r, fourier n t
      = fourier n c * ∫ t in closedBall (0 : UnitAddCircle) r, fourier n t := by
  have h1 := (measurePreserving_add_left volume c).setIntegral_preimage_emb
    (measurableEmbedding_addLeft c) (fun t => fourier n t) (closedBall c r)
  have h2 : (fun t => c + t) ⁻¹' closedBall c r = closedBall (0 : UnitAddCircle) r := by
    ext t
    simp [mem_closedBall, dist_eq_norm]
  rw [h2] at h1
  rw [← h1, ← integral_const_mul]
  simp_rw [fourier_add_point]

lemma integral_arcs_fourier (n : ℤ) (d : ℕ) (u : ℝ) :
    ∫ t, (arcs d u t : ℂ) * fourier n t
      = ram n d * ∫ t in closedBall (0 : UnitAddCircle) (u / d), fourier n t := by
  rw [integral_arcs_mul (integrable_fourier n), ram, sum_mul]
  exact sum_congr rfl fun a _ => integral_fourier_ball n _ _

lemma norm_integral_fourier_ball (n : ℤ) {d : ℕ} (hd : 0 < d) {u : ℝ} (hu0 : 0 ≤ u)
    (hu : u ≤ 1 / 2) :
    ‖∫ t in closedBall (0 : UnitAddCircle) (u / d), fourier n t‖ ≤ 2 * (u / d) := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := closedBall (0 : UnitAddCircle) (u / d)) (f := fun t => fourier n t) (C := 1)
    (measure_lt_top _ _) fun t _ => (Circle.norm_coe _).le
  have h0 : arc d u 0 = closedBall (0 : UnitAddCircle) (u / d) := by
    simp [arc, pt]
  rw [← h0, volume_real_arc hd hu0 hu, one_mul] at h
  rwa [h0] at h

/-- The second moment of the sum of the arc indicators. -/
lemma integral_sq_sum_arcs (u : ℕ → ℝ) (Q : ℕ) (hu0 : ∀ d, 0 < d → 0 ≤ u d)
    (hu : ∀ d, 0 < d → u d ≤ 1 / 12) :
    ∫ t, (∑ d ∈ Ioc 0 Q, arcs d (u d) t) ^ 2
      ≤ 2 * (∑ d ∈ Ioc 0 Q, u d) + 8 * (∑ d ∈ Ioc 0 Q, u d) ^ 2 := by
  have hi : ∀ (s t : Set UnitAddCircle), MeasurableSet s → MeasurableSet t →
      Integrable (fun x => (s ∩ t).indicator (1 : UnitAddCircle → ℝ) x) :=
    fun s t hs ht => (integrable_const (1 : ℝ)).indicator (hs.inter ht)
  have h1 : ∀ t, (∑ d ∈ Ioc 0 Q, arcs d (u d) t) ^ 2
      = ∑ d ∈ Ioc 0 Q, ∑ b ∈ Ioc 0 Q, ∑ a ∈ red d, ∑ a' ∈ red b,
        (arc d (u d) a ∩ arc b (u b) a').indicator (1 : UnitAddCircle → ℝ) t := by
    intro t
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun d _ => sum_congr rfl fun b _ => ?_
    rw [arcs, arcs, sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
    rw [Set.inter_indicator_one, Pi.mul_apply]
  have hm : ∀ d a, MeasurableSet (arc d (u d) a) := fun d a => measurableSet_closedBall
  have h2 : ∫ t, (∑ d ∈ Ioc 0 Q, arcs d (u d) t) ^ 2
      = ∑ d ∈ Ioc 0 Q, ∑ b ∈ Ioc 0 Q, ∑ a ∈ red d, ∑ a' ∈ red b,
        volume.real (arc d (u d) a ∩ arc b (u b) a') := by
    simp_rw [h1]
    rw [integral_finsetSum _ fun d _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun a' _ =>
        hi _ _ (hm _ _) (hm _ _)]
    refine sum_congr rfl fun d _ => ?_
    rw [integral_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun a' _ =>
        hi _ _ (hm _ _) (hm _ _)]
    refine sum_congr rfl fun b _ => ?_
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun a' _ =>
        hi _ _ (hm _ _) (hm _ _)]
    refine sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun a' _ => hi _ _ (hm _ _) (hm _ _)]
    refine sum_congr rfl fun a' _ => ?_
    exact integral_indicator_one ((hm _ _).inter (hm _ _))
  rw [h2]
  have h3 : ∀ d ∈ Ioc 0 Q, ∀ b ∈ Ioc 0 Q,
      ∑ a ∈ red d, ∑ a' ∈ red b, volume.real (arc d (u d) a ∩ arc b (u b) a')
        ≤ (if d = b then 2 * u d else 0) + 8 * u d * u b := by
    intro d hd b hb
    have hd0 := (mem_Ioc.1 hd).1
    have hb0 := (mem_Ioc.1 hb).1
    have hud := hu d hd0
    split_ifs with h
    · subst h
      have h4 : ∀ a ∈ red d, ∑ a' ∈ red d, volume.real (arc d (u d) a ∩ arc d (u d) a')
          = 2 * (u d / d) := by
        intro a ha
        rw [sum_eq_single_of_mem a ha, Set.inter_self,
          volume_real_arc hd0 (hu0 d hd0) (by linarith)]
        intro a' ha' hne
        have := arc_disjoint hd0 (show u d < 1 / 2 by linarith) ha ha' hne.symm
        rw [Function.onFun, Set.disjoint_iff_inter_eq_empty] at this
        simp [this]
      rw [sum_congr rfl h4, sum_const, nsmul_eq_mul]
      have h5 : ((red d).card : ℝ) ≤ d := by
        have := card_filter_le (range d) fun a => d.Coprime a
        rw [card_range] at this
        exact_mod_cast this
      have h6 : 0 ≤ 2 * (u d / d) := by
        have := hu0 d hd0
        positivity
      have h7 := mul_le_mul_of_nonneg_right h5 h6
      have h8 : (d : ℝ) * (2 * (u d / d)) = 2 * u d := by
        have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
        field_simp
      have h9 : 0 ≤ 8 * u d * u d := by
        have := hu0 d hd0
        positivity
      linarith
    · rw [zero_add]
      exact sum_inter_arc hd0 hb0 h (hu0 d hd0) (by linarith) (hu0 b hb0)
        (by linarith [hu b hb0])
  refine (sum_le_sum fun d hd => sum_le_sum fun b hb => h3 d hd b hb).trans (le_of_eq ?_)
  simp only [sum_add_distrib, sum_ite_eq]
  rw [sum_ite_mem, inter_self, ← mul_sum, sq, sum_mul_sum, mul_sum (a := (8 : ℝ))]
  simp only [mul_sum, mul_assoc]

/-! ## The equidistribution lemma -/

/-- A sum of weighted indicators of the arcs can only have mass `O(d, u ^ 2 * g d ^ 2)` for
divergent `∑ 1 / g d ^ 2` if the weight vanishes. -/
theorem integral_eq_zero_of_arc_bound (g : ℕ → ℝ) (hg : ∀ d, 1 ≤ d → 0 < g d)
    (hmono : MonotoneOn g (Set.Ici 1))
    (hdiv : ¬ Summable fun d : ℕ => 1 / g (d + 1) ^ 2)
    (w : UnitAddCircle → ℝ) (hw : AEStronglyMeasurable w volume)
    (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∀ t, w t ≤ 1) (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ d, 1 ≤ d → ∀ u : ℝ, 0 < u → u ≤ 1 / 12 →
      ∑ a ∈ red d, ∫ t in arc d u a, w t ≤ K * g d ^ 2 * u ^ 2) :
    ∫ t, w t = 0 := by
  set I := ∫ t, w t with hI
  have hI0 : 0 ≤ I := integral_nonneg hw0
  set W : UnitAddCircle → ℂ := fun t => (w t : ℂ) with hW
  have hWm : MemLp W 2 volume := by
    refine MemLp.of_bound (Complex.continuous_ofReal.comp_aestronglyMeasurable hw) 1
      (ae_of_all _ fun t => ?_)
    rw [hW, Complex.norm_real, Real.norm_of_nonneg (hw0 t)]
    exact hw1 t
  have hhaar : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hWm' : MemLp W 2 AddCircle.haarAddCircle := hhaar ▸ hWm
  set c : ℤ → ℂ := fourierCoeff W with hc
  have hc0 : c 0 = (I : ℂ) := by
    rw [hc, fourierCoeff, hhaar, hI, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp [hW]
  -- it suffices to bound `I` by a multiple of `η`
  suffices h : ∀ η : ℝ, 0 < η → η ≤ g 1 ^ 2 / 12 → I / 3 ≤ K * η by
    by_contra hne
    have hIpos : 0 < I := lt_of_le_of_ne hI0 (Ne.symm hne)
    have hg1 := hg 1 le_rfl
    set η := min (g 1 ^ 2 / 12) (I / (6 * (K + 1)))
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    have h1 := h η hη (min_le_left _ _)
    have h2 : K * η ≤ (K + 1) * (I / (6 * (K + 1))) :=
      mul_le_mul (by linarith) (min_le_right _ _) hη.le (by linarith [hK])
    have h3 : (K + 1) * (I / (6 * (K + 1))) = I / 6 := by field_simp
    linarith
  intro η hη hηg
  set u : ℕ → ℝ := fun d => η / g d ^ 2 with hu
  have hu0 : ∀ d, 1 ≤ d → 0 < u d := fun d hd => by
    have := hg d hd
    exact div_pos hη (by positivity)
  have hganti : ∀ d e, 1 ≤ d → d ≤ e → u e ≤ u d := by
    intro d e hd hde
    have h1 := hg d hd
    have h2 := hmono (Set.mem_Ici.2 hd) (Set.mem_Ici.2 (hd.trans hde)) hde
    exact div_le_div_of_nonneg_left hη.le (by positivity) (pow_le_pow_left₀ h1.le h2 2)
  have hu12 : ∀ d, 1 ≤ d → u d ≤ 1 / 12 := by
    intro d hd
    refine (hganti 1 d le_rfl hd).trans ?_
    have h1 := hg 1 le_rfl
    rw [hu]
    dsimp only
    rw [div_le_iff₀ (by positivity)]
    linarith
  set S : ℕ → ℝ := fun Q => ∑ d ∈ Ioc 0 Q, u d with hS
  have hStop : Tendsto S atTop atTop := by
    have h1 : ¬ Summable fun d : ℕ => u (d + 1) := by
      intro h
      apply hdiv
      refine (h.mul_left η⁻¹).congr fun d => ?_
      rw [hu]
      dsimp only
      rw [← mul_div_assoc, inv_mul_cancel₀ hη.ne']
    rw [not_summable_iff_tendsto_nat_atTop_of_nonneg fun d => (hu0 _ (by omega)).le] at h1
    refine h1.congr fun Q => ?_
    induction Q with
    | zero => simp [hS]
    | succ n ih =>
      rw [sum_range_succ, ih]
      simp only [hS]
      rw [sum_Ioc_succ_top (Nat.zero_le n)]
  have hSpos : ∀ Q, 1 ≤ Q → 0 < S Q := fun Q hQ =>
    sum_pos (fun d hd => hu0 d (mem_Ioc.1 hd).1) ⟨1, mem_Ioc.2 ⟨one_pos, hQ⟩⟩
  -- the partial sums of `u d / d` are negligible
  have hT : Tendsto (fun Q => (∑ d ∈ Ioc 0 Q, u d / d) / S Q) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨D, hD⟩ := exists_nat_gt (2 / ε)
    have hD0 : 0 < D := by
      have : (0 : ℝ) < D := lt_trans (by positivity) hD
      exact_mod_cast this
    have h1 : ∀ Q, ∑ d ∈ Ioc 0 Q, u d / d ≤ S D + S Q / D := by
      intro Q
      have h2 : ∀ d ∈ Ioc 0 Q, u d / d ≤ (if d ∈ Ioc 0 D then u d else 0) + u d / D := by
        intro d hd
        have hd0 := (mem_Ioc.1 hd).1
        have hud := (hu0 d hd0).le
        have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd0
        split_ifs with h
        · have := div_le_self hud hdR
          have : 0 ≤ u d / D := by positivity
          linarith
        · rw [zero_add]
          have : D ≤ d := by
            rw [mem_Ioc] at h
            omega
          exact div_le_div_of_nonneg_left hud (by exact_mod_cast hD0) (by exact_mod_cast this)
      refine (sum_le_sum h2).trans ?_
      rw [sum_add_distrib, ← sum_div, sum_ite_mem]
      gcongr
      exact sum_le_sum_of_subset_of_nonneg inter_subset_right
        fun d hd _ => (hu0 d (mem_Ioc.1 hd).1).le
    obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.1
      ((hStop.eventually_gt_atTop (2 * S D / ε)).and (eventually_ge_atTop 1))
    refine ⟨Q₀, fun Q hQ => ?_⟩
    obtain ⟨h2, h3⟩ := hQ₀ Q hQ
    have hSQ := hSpos Q h3
    have h4 : 0 ≤ ∑ d ∈ Ioc 0 Q, u d / d :=
      sum_nonneg fun d hd => div_nonneg (hu0 d (mem_Ioc.1 hd).1).le (Nat.cast_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg h4 hSQ.le), div_lt_iff₀ hSQ]
    refine (h1 Q).trans_lt ?_
    have h5 : S D < ε / 2 * S Q := by
      rw [div_lt_iff₀ hε] at h2
      linarith
    have h6 : S Q / D < ε / 2 * S Q := by
      rw [div_lt_iff₀ (by exact_mod_cast hD0)]
      rw [div_lt_iff₀ hε] at hD
      nlinarith
    linarith
  -- approximation of the weight by its Fourier series
  set WL : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) := hWm'.toLp W with hWL
  have hcoeff : ∀ n, fourierCoeff WL n = c n := fun n =>
    congrFun (fourierCoeff_congr_ae hWm'.coeFn_toLp) n
  have happrox : ∀ δ : ℝ, 0 < δ → I / 3 - 4 * δ ≤ K * η := by
    intro δ hδ
    have hsum := hasSum_fourier_series_L2 WL
    have h1 : ∀ᶠ s : Finset ℤ in atTop,
        dist (∑ n ∈ s, fourierCoeff WL n • fourierLp 2 n) WL < δ :=
      Metric.tendsto_nhds.1 hsum δ hδ
    obtain ⟨s, hs, h0s⟩ := (h1.and (eventually_ge_atTop {0})).exists
    have h0s' : (0 : ℤ) ∈ s := h0s (mem_singleton_self 0)
    set p : UnitAddCircle → ℂ := fun t => ∑ n ∈ s, c n * fourier n t with hp
    have hpm : MemLp p 2 volume := by
      refine memLp_finsetSum _ fun n _ => ?_
      refine MemLp.of_bound (C := ‖c n‖) ?_ (ae_of_all _ fun t => ?_)
      · exact (continuous_const.mul (map_continuous _)).aestronglyMeasurable
      · rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
    have hdist : eLpNorm (W - p) 2 volume ≤ ENNReal.ofReal δ := by
      have h2 : ((∑ n ∈ s, fourierCoeff WL n • fourierLp 2 n :
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ)
          =ᵐ[AddCircle.haarAddCircle] p := by
        have h3 := Lp.coeFn_fun_finsetSum (μ := AddCircle.haarAddCircle (T := 1)) (p := 2) s
          (fun n : ℤ => fourierCoeff WL n • fourierLp (T := 1) 2 n)
        refine h3.trans ?_
        have h4 : ∀ᵐ t ∂(AddCircle.haarAddCircle (T := 1)), ∀ n ∈ s,
            (fourierCoeff WL n • fourierLp (T := 1) 2 n :
              Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t = c n * fourier n t := by
          rw [eventually_all_finset]
          intro n _
          filter_upwards [Lp.coeFn_smul (fourierCoeff WL n) (fourierLp (T := 1) 2 n),
            coeFn_fourierLp (T := 1) 2 n] with t ht ht'
          rw [ht, Pi.smul_apply, ht', smul_eq_mul, hcoeff]
        filter_upwards [h4] with t ht
        exact sum_congr rfl ht
      rw [dist_comm, Lp.dist_def] at hs
      have h5 := eLpNorm_congr_ae (p := 2) (hWm'.coeFn_toLp.sub h2)
      rw [h5, hhaar] at hs
      have h6 : eLpNorm (W - p) 2 volume ≠ ∞ := (hWm.sub hpm).eLpNorm_ne_top
      exact (ENNReal.le_ofReal_iff_toReal_le h6 hδ.le).2 hs.le
    -- the estimate at level `Q`
    set B := ∑ n ∈ s.erase 0, ‖c n‖ * (2 * ∑ j ∈ n.natAbs.divisors, (j : ℝ)) with hB
    have hQ : ∀ᶠ Q in atTop, I / 3 - 4 * δ ≤ K * η
        + (4 * I * u 1) / S Q + B * ((∑ d ∈ Ioc 0 Q, u d / d) / S Q) := by
      filter_upwards [hStop.eventually_ge_atTop 1, eventually_ge_atTop 1] with Q hS1 hQ1
      have hSQ := hSpos Q hQ1
      set F : UnitAddCircle → ℝ := fun t => ∑ d ∈ Ioc 0 Q, arcs d (u d) t with hF
      have hFm : MemLp (fun t => (F t : ℂ)) 2 volume := by
        have : (fun t => (F t : ℂ)) = fun t => ∑ d ∈ Ioc 0 Q, (arcs d (u d) t : ℂ) := by
          ext t
          rw [hF]
          dsimp only
          rw [Complex.ofReal_sum]
        rw [this]
        exact memLp_finsetSum _ fun d _ => memLp_arcs d (u d)
      have hmul : ∀ f : UnitAddCircle → ℂ, Integrable f → Integrable (fun t => (F t : ℂ) * f t) ∧
          ∫ t, (F t : ℂ) * f t = ∑ d ∈ Ioc 0 Q, ∫ t, (arcs d (u d) t : ℂ) * f t := by
        intro f hf
        have h1 : ∀ d, Integrable (fun t => (arcs d (u d) t : ℂ) * f t) := by
          intro d
          have h2 : (fun t => (arcs d (u d) t : ℂ) * f t)
              = fun t => ∑ a ∈ red d, (arc d (u d) a).indicator f t := by
            ext t
            rw [arcs, Complex.ofReal_sum, sum_mul]
            refine sum_congr rfl fun a _ => ?_
            by_cases h : t ∈ arc d (u d) a <;> simp [h]
          rw [h2]
          exact integrable_finsetSum _ fun a _ => hf.indicator measurableSet_closedBall
        have h3 : (fun t => (F t : ℂ) * f t)
            = fun t => ∑ d ∈ Ioc 0 Q, (arcs d (u d) t : ℂ) * f t := by
          ext t
          rw [hF]
          dsimp only
          rw [Complex.ofReal_sum, sum_mul]
        rw [h3]
        exact ⟨integrable_finsetSum _ fun d _ => h1 d, integral_finsetSum _ fun d _ => h1 d⟩
      have hWi : Integrable W volume := hWm.integrable one_le_two
      -- the mass of the weight on the arcs
      have hup : ‖∫ t, (F t : ℂ) * W t‖ ≤ K * η * S Q := by
        rw [(hmul W hWi).2, hS, mul_sum]
        refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
        have hd0 := (mem_Ioc.1 hd).1
        have h1 : ∫ t, (arcs d (u d) t : ℂ) * W t
            = ((∑ a ∈ red d, ∫ t in arc d (u d) a, w t : ℝ) : ℂ) := by
          rw [integral_arcs_mul hWi, Complex.ofReal_sum]
          exact sum_congr rfl fun a _ => integral_complex_ofReal
        rw [h1, Complex.norm_real, Real.norm_of_nonneg
          (sum_nonneg fun a _ => integral_nonneg hw0)]
        refine (hbound d hd0 (u d) (hu0 d hd0) (hu12 d hd0)).trans_eq ?_
        have := (hg d hd0).ne'
        rw [hu]
        dsimp only
        field_simp
      -- the main term
      have hmain : ∀ n : ℤ, ∫ t, (F t : ℂ) * fourier n t
          = ∑ d ∈ Ioc 0 Q, ∫ t, (arcs d (u d) t : ℂ) * fourier n t :=
        fun n => (hmul _ (integrable_fourier n)).2
      have hzero : (S Q / 3 - 4 * u 1) ≤ ∑ d ∈ Ioc 0 Q, u d * (2 * ((d.totient : ℝ) / d)) := by
        have h1 := abel_lower u (fun d => (d.totient : ℝ) / d) (1 / 6) 2
          (fun n hn => (hu0 n hn).le) (fun n hn => hganti n (n + 1) hn (by omega))
          (fun n => by
            have := sum_totient_div n
            linarith) Q hQ1
        have h2 : ∑ d ∈ Ioc 0 Q, u d * (2 * ((d.totient : ℝ) / d))
            = 2 * ∑ d ∈ Ioc 0 Q, u d * ((d.totient : ℝ) / d) := by
          rw [mul_sum]
          exact sum_congr rfl fun d _ => by ring
        rw [h2, hS]
        dsimp only
        linarith
      have hF0 : ∫ t, (F t : ℂ) * fourier 0 t
          = ((∑ d ∈ Ioc 0 Q, u d * (2 * ((d.totient : ℝ) / d)) : ℝ) : ℂ) := by
        rw [hmain, Complex.ofReal_sum]
        refine sum_congr rfl fun d hd => ?_
        have hd0 := (mem_Ioc.1 hd).1
        rw [integral_arcs_fourier, ram_zero]
        have h1 : ∫ t in closedBall (0 : UnitAddCircle) (u d / d), fourier 0 t
            = ((2 * (u d / d) : ℝ) : ℂ) := by
          have h0 : closedBall (0 : UnitAddCircle) (u d / d) = arc d (u d) 0 := by simp [arc, pt]
          simp_rw [fourier_zero]
          rw [setIntegral_const, h0,
            volume_real_arc hd0 (hu0 d hd0).le (by linarith [hu12 d hd0]), Complex.real_smul,
            mul_one]
        rw [h1]
        push_cast
        ring
      have hFn : ∀ n : ℤ, n ≠ 0 → ‖∫ t, (F t : ℂ) * fourier n t‖
          ≤ (2 * ∑ j ∈ n.natAbs.divisors, (j : ℝ)) * ∑ d ∈ Ioc 0 Q, u d / d := by
        intro n hn
        rw [hmain, mul_sum]
        refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
        have hd0 := (mem_Ioc.1 hd).1
        rw [integral_arcs_fourier, norm_mul]
        refine (mul_le_mul (norm_ram_le hn hd0) (norm_integral_fourier_ball n hd0 (hu0 d hd0).le
          (by linarith [hu12 d hd0])) (norm_nonneg _)
          (sum_nonneg fun _ _ => Nat.cast_nonneg _)).trans_eq ?_
        ring
      -- the error term
      have herr : ‖∫ t, (F t : ℂ) * (W - p) t‖ ≤ 4 * S Q * δ := by
        have h1 := MemLp.sub hWm hpm
        have h2 : ∫ t, (F t : ℂ) * (W - p) t
            = ⟪hFm.toLp _, h1.toLp _⟫_ℂ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hFm.coeFn_toLp, h1.coeFn_toLp] with t ht ht'
          rw [ht, ht', RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
        rw [h2]
        refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
        · have h3 : ‖hFm.toLp _‖ ^ 2 = ∫ t, F t ^ 2 := by
            rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re
              (L2.integrable_inner _ _)]
            refine integral_congr_ae ?_
            filter_upwards [hFm.coeFn_toLp] with t ht
            rw [ht, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
            rfl
          have h4 : ∫ t, F t ^ 2 ≤ 2 * S Q + 8 * S Q ^ 2 :=
            integral_sq_sum_arcs u Q (fun d hd => (hu0 d hd).le) (fun d hd => hu12 d hd)
          have h5 : 2 * S Q + 8 * S Q ^ 2 ≤ (4 * S Q) ^ 2 := by nlinarith
          exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (h3 ▸ h4.trans h5)
        · rw [Lp.norm_toLp]
          exact ENNReal.toReal_le_of_le_ofReal hδ.le hdist
      -- assembly
      have hdec : ∫ t, (F t : ℂ) * W t
          = (∑ n ∈ s, c n * ∫ t, (F t : ℂ) * fourier n t) + ∫ t, (F t : ℂ) * (W - p) t := by
        have h1 : ∫ t, (F t : ℂ) * p t = ∑ n ∈ s, c n * ∫ t, (F t : ℂ) * fourier n t := by
          have h2 : (fun t => (F t : ℂ) * p t)
              = fun t => ∑ n ∈ s, c n * ((F t : ℂ) * fourier n t) := by
            ext t
            rw [hp]
            dsimp only
            rw [mul_sum]
            exact sum_congr rfl fun n _ => by ring
          rw [h2, integral_finsetSum _ fun n _ =>
            ((hmul _ (integrable_fourier n)).1.const_mul _)]
          exact sum_congr rfl fun n _ => integral_const_mul _ _
        have h3 : Integrable p volume := hpm.integrable one_le_two
        rw [← h1, ← integral_add (hmul p h3).1 (hmul (W - p) (hWi.sub h3)).1]
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        simp only [Pi.sub_apply]
        ring
      rw [← add_sum_erase s _ h0s', hc0, hF0] at hdec
      set M := ∑ d ∈ Ioc 0 Q, u d * (2 * ((d.totient : ℝ) / d))
      set T := ∑ d ∈ Ioc 0 Q, u d / d with hTdef
      have hrest : ‖∑ n ∈ s.erase 0, c n * ∫ t, (F t : ℂ) * fourier n t‖ ≤ B * T := by
        rw [hB, sum_mul]
        refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
        rw [norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hFn n (ne_of_mem_erase hn)) (norm_nonneg _)
      have hfinal : I * M ≤ K * η * S Q + B * T + 4 * S Q * δ := by
        have h1 : ((I : ℂ) * (M : ℂ)) = (∫ t, (F t : ℂ) * W t)
            - (∑ n ∈ s.erase 0, c n * ∫ t, (F t : ℂ) * fourier n t)
            - ∫ t, (F t : ℂ) * (W - p) t := by
          rw [hdec]
          ring
        have h2 : ‖(I : ℂ) * (M : ℂ)‖ ≤ K * η * S Q + B * T + 4 * S Q * δ := by
          rw [h1]
          exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add hup hrest)) herr)
        rw [← Complex.ofReal_mul, Complex.norm_real] at h2
        exact (le_abs_self _).trans h2
      have h3 := (mul_le_mul_of_nonneg_left hzero hI0).trans hfinal
      have h4 : (I / 3 - 4 * δ) * S Q ≤ (K * η + 4 * I * u 1 / S Q + B * (T / S Q)) * S Q := by
        have h5 : (K * η + 4 * I * u 1 / S Q + B * (T / S Q)) * S Q
            = K * η * S Q + 4 * I * u 1 + B * T := by
          have := hSQ.ne'
          field_simp
        rw [h5]
        linarith
      exact le_of_mul_le_mul_right h4 hSQ
    have hlim : Tendsto (fun Q => K * η + (4 * I * u 1) / S Q
        + B * ((∑ d ∈ Ioc 0 Q, u d / d) / S Q)) atTop (𝓝 (K * η + 0 + B * 0)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hStop)).add (hT.const_mul B)
    have h2 := ge_of_tendsto hlim hQ
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have := happrox (ε / 4) (by positivity)
  linarith

/-- The Dirichlet kernel of the progression `0, d, ..., (m - 1) d`. -/
def ker (d m : ℕ) (t : UnitAddCircle) : ℂ := ∑ i ∈ range m, fourier ((i * d : ℕ) : ℤ) t

lemma continuous_ker (d m : ℕ) : Continuous (ker d m) :=
  continuous_finsetSum _ fun _ _ => map_continuous _

lemma le_norm_ker {d m a : ℕ} (hd : 0 < d) {u : ℝ} (hm : (m : ℝ) * u ≤ 1 / 6)
    {t : UnitAddCircle} (ht : t ∈ arc d u a) : (m : ℝ) / 2 ≤ ‖ker d m t‖ := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ)) t
  rw [arc, mem_closedBall, dist_eq_norm, pt, ← AddCircle.coe_sub, UnitAddCircle.norm_eq] at ht
  set r := round (s - a / d)
  set x := s - a / d - r with hx
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hxu : |x| * d ≤ u := (le_div_iff₀ hdR).1 ht
  have hterm : ∀ i ∈ range m,
      (1 : ℝ) / 2 ≤ (fourier ((i * d : ℕ) : ℤ) (s : UnitAddCircle)).re := by
    intro i hi
    have h1 : fourier ((i * d : ℕ) : ℤ) (s : UnitAddCircle)
        = Complex.exp (((2 * π * (i * d * x) : ℝ) : ℂ) * Complex.I) := by
      rw [fourier_coe_apply]
      have hs : s = x + a / d + r := by
        rw [hx]
        ring
      have h2 : 2 * (π : ℂ) * Complex.I * (((i * d : ℕ) : ℤ) : ℂ) * (s : ℂ) / ((1 : ℝ) : ℂ)
          = ((2 * π * (i * d * x) : ℝ) : ℂ) * Complex.I
            + ((i * a + i * d * r : ℤ) : ℂ) * (2 * π * Complex.I) := by
        rw [hs]
        have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
        push_cast
        field_simp
        ring
      rw [h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h1, Complex.exp_ofReal_mul_I_re, ← Real.cos_pi_div_three, ← Real.cos_abs (2 * π * _)]
    have h3 : |2 * π * (i * d * x)| ≤ π / 3 := by
      have hi' : (i : ℝ) ≤ m := by exact_mod_cast (mem_range.1 hi).le
      have h4 : (i : ℝ) * (|x| * d) ≤ 1 / 6 :=
        (mul_le_mul hi' hxu (by positivity) (Nat.cast_nonneg m)).trans hm
      have h5 : |2 * π * (i * d * x)| = 2 * π * (i * (|x| * d)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos,
          Nat.abs_cast, Nat.abs_cast]
        ring
      rw [h5]
      have h6 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 2 * π by positivity)
      linarith
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h3
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [ker, Complex.re_sum]
  refine le_trans (le_of_eq ?_) (sum_le_sum hterm)
  rw [sum_const, card_range, nsmul_eq_mul]
  ring

/-- A measure that integrates every Dirichlet kernel to at most `B ^ 2` is small on the arcs. -/
lemma sum_measure_arc_le (ρ : Measure UnitAddCircle) [IsFiniteMeasure ρ] {d : ℕ} (hd : 0 < d)
    {u B : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 12)
    (hB : ∀ m : ℕ, 1 ≤ m → ∫ t, ‖ker d m t‖ ^ 2 ∂ρ ≤ B ^ 2) :
    ∑ a ∈ red d, ρ.real (arc d u a) ≤ 576 * B ^ 2 * u ^ 2 := by
  set m := ⌊1 / (6 * u)⌋₊ with hm
  have h1 : 2 ≤ 1 / (6 * u) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hm1 : 1 ≤ m := Nat.le_floor (by push_cast; linarith)
  have hmu : (m : ℝ) * u ≤ 1 / 6 := by
    have h2 : (m : ℝ) ≤ 1 / (6 * u) := Nat.floor_le (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2 hu0.le
    have h4 : 1 / (6 * u) * u = 1 / 6 := by field_simp
    linarith
  have hml : 1 ≤ 12 * u * m := by
    have h2 : 1 / (6 * u) < m + 1 := Nat.lt_floor_add_one _
    have h3 : 1 < (m + 1) * (6 * u) := (div_lt_iff₀ (by positivity)).1 h2
    have h4 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    nlinarith
  have hi : Integrable (fun t => ‖ker d m t‖ ^ 2) ρ :=
    ((continuous_ker d m).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2 : ((m : ℝ) / 2) ^ 2 * ∑ a ∈ red d, ρ.real (arc d u a) ≤ B ^ 2 := by
    refine le_trans ?_ (hB m hm1)
    have hdisj := arc_disjoint hd (show u < 1 / 2 by linarith)
    have hmeas : ∀ a ∈ red d, MeasurableSet (arc d u a) := fun a _ => measurableSet_closedBall
    rw [← measureReal_biUnion_finset hdisj hmeas]
    have hU : MeasurableSet (⋃ a ∈ red d, arc d u a) := measurableSet_biUnion _ hmeas
    refine le_trans ?_ (setIntegral_le_integral (s := ⋃ a ∈ red d, arc d u a) hi
      (ae_of_all _ fun t => sq_nonneg _))
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hi.integrableOn hU
      fun t ht => ?_
    rw [Set.mem_iUnion₂] at ht
    obtain ⟨a, ha, ht⟩ := ht
    exact pow_le_pow_left₀ (by positivity) (le_norm_ker hd hmu ht) 2
  have h3 : 0 ≤ ∑ a ∈ red d, ρ.real (arc d u a) := sum_nonneg fun _ _ => measureReal_nonneg
  have h4 : 1 ≤ (12 * u * m) ^ 2 := one_le_pow₀ hml
  calc ∑ a ∈ red d, ρ.real (arc d u a)
      ≤ (12 * u * m) ^ 2 * ∑ a ∈ red d, ρ.real (arc d u a) := le_mul_of_one_le_left h3 h4
    _ = 576 * u ^ 2 * (((m : ℝ) / 2) ^ 2 * ∑ a ∈ red d, ρ.real (arc d u a)) := by ring
    _ ≤ 576 * u ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 576 * B ^ 2 * u ^ 2 := by ring

/-! ## Stationary laws on sign sequences -/

/-- The sign `+1` or `-1` encoded by a Boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sq_sgn (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]

lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> norm_num [sgn]

/-- The shift of a two-sided sequence by `k`. -/
def shift (k : ℤ) (x : ℤ → Bool) : ℤ → Bool := fun n => x (n + k)

lemma continuous_shift (k : ℤ) : Continuous (shift k) :=
  continuous_pi fun _ => continuous_apply _

lemma continuous_coord (n : ℤ) : Continuous fun x : ℤ → Bool => sgn (x n) :=
  (continuous_of_discreteTopology (f := sgn)).comp (continuous_apply n)

lemma preserving_shift {ν : Measure (ℤ → Bool)} (h : MeasurePreserving (shift 1) ν ν) (k : ℤ) :
    MeasurePreserving (shift k) ν ν := by
  have hcomp : ∀ i j : ℤ, shift i ∘ shift j = shift (i + j) := by
    intro i j
    ext x n
    simp [shift, add_assoc]
  have h0 : shift 0 = id := by
    ext x n
    simp [shift]
  have hneg : MeasurePreserving (shift (-1)) ν ν := by
    refine ⟨(continuous_shift _).measurable, ?_⟩
    conv_lhs => rw [← h.map_eq]
    rw [Measure.map_map (continuous_shift _).measurable h.measurable, hcomp]
    simp [h0]
  induction k using Int.induction_on with
  | zero => rw [h0]; exact MeasurePreserving.id ν
  | succ i ih =>
    have := h.comp ih
    rwa [hcomp, add_comm] at this
  | pred i ih =>
    have := hneg.comp ih
    rwa [hcomp, neg_add_eq_sub] at this

section Stationary

variable (ν : Measure (ℤ → Bool)) [IsProbabilityMeasure ν]

lemma memLp_coord (n : ℤ) : MemLp (fun x : ℤ → Bool => sgn (x n)) 2 ν :=
  MemLp.of_bound (continuous_coord n).aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_sgn])

/-- The `n`th coordinate as a vector of `L²`. -/
def coord (n : ℤ) : Lp ℝ 2 ν := (memLp_coord ν n).toLp _

/-- The closed linear span of the coordinates before time `n`. -/
def past (n : ℤ) : Submodule ℝ (Lp ℝ 2 ν) :=
  (Submodule.span ℝ (coord ν '' Set.Iio n)).topologicalClosure

instance (n : ℤ) : CompleteSpace (past ν n) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The linear innovation at time zero: the part of `X 0` orthogonal to the past. -/
def innov : Lp ℝ 2 ν := coord ν 0 - (past ν 0).starProjection (coord ν 0)

variable {ν} (hν : MeasurePreserving (shift 1) ν ν)

/-- The unitary shift on `L²`. -/
def U (k : ℤ) : Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 ν :=
  Lp.compMeasurePreservingₗᵢ ℝ (shift k) (preserving_shift hν k)

omit [IsProbabilityMeasure ν] in
lemma U_ae (k : ℤ) (f : Lp ℝ 2 ν) : U hν k f =ᵐ[ν] f ∘ shift k :=
  Lp.coeFn_compMeasurePreserving f (preserving_shift hν k)

lemma U_coord (k n : ℤ) : U hν k (coord ν n) = coord ν (n + k) := by
  refine Lp.ext ?_
  have h1 := (preserving_shift hν k).quasiMeasurePreserving.ae_eq_comp
    (memLp_coord ν n).coeFn_toLp
  filter_upwards [U_ae hν k (coord ν n), h1, (memLp_coord ν (n + k)).coeFn_toLp] with x hx hx' hx''
  rw [hx]
  exact hx'.trans hx''.symm

omit [IsProbabilityMeasure ν] in
lemma U_add (i j : ℤ) (f : Lp ℝ 2 ν) : U hν i (U hν j f) = U hν (i + j) f := by
  refine Lp.ext ?_
  have h1 := (preserving_shift hν i).quasiMeasurePreserving.ae_eq_comp (U_ae hν j f)
  filter_upwards [U_ae hν i (U hν j f), h1, U_ae hν (i + j) f] with x hx hx' hx''
  have h : shift j (shift i x) = shift (i + j) x := by
    funext n
    simp only [shift]
    congr 1
    ring
  rw [hx, hx', hx'', Function.comp_apply, Function.comp_apply, Function.comp_apply, h]

omit [IsProbabilityMeasure ν] in
lemma U_zero (f : Lp ℝ 2 ν) : U hν 0 f = f := by
  refine Lp.ext ((U_ae hν 0 _).trans (ae_of_all _ fun x => ?_))
  have : shift 0 x = x := by
    funext n
    simp [shift]
  simp only [Function.comp_apply, this]

lemma U_past (k n : ℤ) {f : Lp ℝ 2 ν} (hf : f ∈ past ν n) : U hν k f ∈ past ν (n + k) := by
  have h : past ν n ≤ (past ν (n + k)).comap (U hν k).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩
      change U hν k (coord ν m) ∈ past ν (n + k)
      rw [U_coord]
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨m + k, ?_, rfl⟩)
      rw [Set.mem_Iio] at hm ⊢
      omega
    · exact (Submodule.isClosed_topologicalClosure _).preimage (U hν k).continuous
  exact h hf

lemma innov_orthogonal : ∀ f ∈ past ν 0, ⟪f, innov ν⟫_ℝ = 0 := fun f hf => by
  rw [real_inner_comm]
  exact (past ν 0).starProjection_inner_eq_zero _ f hf

lemma innov_mem_past : innov ν ∈ past ν 1 := by
  have hmono : past ν 0 ≤ past ν 1 :=
    Submodule.topologicalClosure_mono
      (Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio zero_le_one)))
  refine sub_mem (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, ?_, rfl⟩))
    (hmono (Submodule.starProjection_apply_mem _ _))
  exact zero_lt_one' ℤ

lemma innov_orthonormal (h : innov ν ≠ 0) :
    Orthonormal ℝ fun n : ℤ => U hν n (‖innov ν‖⁻¹ • innov ν) := by
  set e := ‖innov ν‖⁻¹ • innov ν with he
  have hnorm : ‖e‖ = 1 := norm_smul_inv_norm h
  have hlt : ∀ i j : ℤ, i < j → ⟪U hν i e, U hν j e⟫_ℝ = 0 := by
    intro i j hij
    have h1 : U hν j e = U hν j (U hν 0 e) := by rw [U_zero]
    have h2 : U hν i e = U hν j (U hν (i - j) e) := by
      rw [U_add]
      congr 2
      ring_nf
    rw [h2, h1, (U hν j).inner_map_map, U_zero]
    have h3 : U hν (i - j) e ∈ past ν 0 := by
      have h4 : e ∈ past ν 1 := Submodule.smul_mem _ _ innov_mem_past
      have h5 := U_past hν (i - j) 1 h4
      refine Submodule.topologicalClosure_mono (Submodule.span_mono (Set.image_mono
        (Set.Iio_subset_Iio (show 1 + (i - j) ≤ 0 by omega)))) h5
    rw [he, inner_smul_right, innov_orthogonal _ (he ▸ h3), mul_zero]
  refine ⟨fun n => by rw [(U hν n).norm_map, hnorm], fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact hlt i j h'
  · rw [real_inner_comm]
    exact hlt j i h'

/-- A stationary law with `E (∑ X_{jd}) ^ 2 ≤ (C g d) ^ 2` and divergent `∑ 1 / g d ^ 2` is
linearly deterministic. -/
theorem innov_eq_zero (g : ℕ → ℝ) (hg : ∀ d, 1 ≤ d → 0 < g d) (hmono : MonotoneOn g (Set.Ici 1))
    (hdiv : ¬ Summable fun d : ℕ => 1 / g (d + 1) ^ 2) (C : ℝ)
    (hmom : ∀ d m : ℕ, 1 ≤ d → 1 ≤ m →
      ‖∑ i ∈ range m, coord ν ((i * d : ℕ) : ℤ)‖ ^ 2 ≤ (C * g d) ^ 2)
    (hν : MeasurePreserving (shift 1) ν ν) : innov ν = 0 := by
  by_contra hne
  set e := ‖innov ν‖⁻¹ • innov ν with he
  have hon := innov_orthonormal hν hne
  rw [← he] at hon
  have hhaar : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  -- the coefficients of the moving average
  set α : ℤ → ℂ := fun n => ((⟪U hν n e, coord ν 0⟫_ℝ : ℝ) : ℂ) with hα
  have hsq : Summable fun n => ‖α n‖ ^ 2 := by
    refine (hon.inner_products_summable (coord ν 0)).congr fun n => ?_
    rw [hα]
    dsimp only
    rw [Complex.norm_real]
  have hmem : Memℓp α 2 := by
    refine memℓp_gen ?_
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsq
  set A : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) := fourierBasis.repr.symm ⟨α, hmem⟩ with hA
  have hAc : ∀ n, fourierCoeff A n = α n := by
    intro n
    rw [← fourierBasis_repr, hA, LinearIsometryEquiv.apply_symm_apply]
  have hAm : MemLp A 2 volume := by
    rw [← hhaar]
    exact Lp.memLp A
  have hGm : ∀ d m : ℕ, MemLp (fun t => ker d m t * A t) 2 volume := by
    intro d m
    refine hAm.of_le_mul (c := m)
      ((continuous_ker d m).aestronglyMeasurable.mul hAm.aestronglyMeasurable)
      (ae_of_all _ fun t => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (le_of_eq ?_)) (norm_nonneg _)
    simp only [fourier_apply, Circle.norm_coe, sum_const, card_range, nsmul_eq_mul, mul_one]
  have hBessel : ∀ d m : ℕ, 1 ≤ d → 1 ≤ m →
      ∫ t, ‖ker d m t * A t‖ ^ 2 ≤ (C * g d) ^ 2 := by
    intro d m hd hm
    set Y := ∑ i ∈ range m, coord ν ((i * d : ℕ) : ℤ) with hY
    have hG' : MemLp (fun t => ker d m t * A t) 2 AddCircle.haarAddCircle := by
      have h := hGm d m
      rwa [← hhaar] at h
    set G := hG'.toLp _ with hG
    have hcoeff : ∀ n, fourierCoeff G n = ((⟪U hν n e, Y⟫_ℝ : ℝ) : ℂ) := by
      intro n
      rw [congrFun (fourierCoeff_congr_ae hG'.coeFn_toLp) n]
      have hAi : Integrable A (AddCircle.haarAddCircle (T := 1)) :=
        (Lp.memLp A).integrable one_le_two
      have h1 : (fun t => ker d m t * A t)
          = fun t => ∑ i ∈ range m, fourier ((i * d : ℕ) : ℤ) t * A t := by
        ext t
        rw [ker, sum_mul]
      have h2 : ∀ k : ℤ, fourierCoeff (fun t => fourier k t * A t) n = fourierCoeff A (n - k) := by
        intro k
        unfold fourierCoeff
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        simp only [smul_eq_mul]
        rw [← mul_assoc, ← fourier_add, show -n + k = -(n - k) by ring]
      have h3 : fourierCoeff (fun t => ∑ i ∈ range m, fourier ((i * d : ℕ) : ℤ) t * A t) n
          = ∑ i ∈ range m, fourierCoeff (fun t => fourier ((i * d : ℕ) : ℤ) t * A t) n := by
        have h4 := congrFun (fourierCoeff.sum (T := 1) (range m)
          (fun i t => fourier ((i * d : ℕ) : ℤ) t * A t)
          (fun i _ => hAi.bdd_mul (c := 1) (map_continuous _).aestronglyMeasurable
            (ae_of_all _ fun t => by rw [fourier_apply, Circle.norm_coe]))) n
        rw [Finset.sum_apply] at h4
        rw [← h4]
        congr 1
        funext t
        rw [Finset.sum_apply]
      rw [h1, h3, hY, inner_sum, Complex.ofReal_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [h2, hAc, hα]
      dsimp only
      congr 1
      set k : ℤ := ((i * d : ℕ) : ℤ)
      have h5 : U hν n e = U hν k (U hν (n - k) e) := by
        rw [U_add]
        congr 2
        ring_nf
      have h6 : coord ν k = U hν k (coord ν 0) := by rw [U_coord, zero_add]
      rw [h5, h6, (U hν k).inner_map_map]
    have h1 := hasSum_sq_fourierCoeff G
    simp only [hcoeff, Complex.norm_real] at h1
    have h2 : ∫ t, ‖G t‖ ^ 2 ∂AddCircle.haarAddCircle = ∫ t, ‖ker d m t * A t‖ ^ 2 := by
      rw [← hhaar]
      refine integral_congr_ae ?_
      filter_upwards [hG'.coeFn_toLp] with t ht
      rw [hG, ht]
    rw [← h2, ← h1.tsum_eq]
    refine (hon.tsum_inner_products_le Y).trans ?_
    exact hmom d m hd hm
  set w : UnitAddCircle → ℝ := fun t => min (‖A t‖ ^ 2) 1 with hw
  have hwm : AEStronglyMeasurable w volume :=
    (hAm.aestronglyMeasurable.norm.pow 2).inf aestronglyMeasurable_const
  have hw0 : ∀ t, 0 ≤ w t := fun t => le_min (sq_nonneg _) zero_le_one
  have hw1 : ∀ t, w t ≤ 1 := fun t => min_le_right _ _
  have hwi : Integrable w volume :=
    Integrable.of_bound hwm 1 (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (hw0 t)]
      exact hw1 t)
  have hzero : ∫ t, w t = 0 := by
    refine integral_eq_zero_of_arc_bound g hg hmono hdiv w hwm hw0 hw1 (576 * C ^ 2)
      (by positivity) fun d hd u hu0 hu => ?_
    set ρ := volume.withDensity fun t => ENNReal.ofReal (w t) with hρ
    have : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_ofReal hwi.2
    have hρint : ∀ f : UnitAddCircle → ℝ, ∫ t, f t ∂ρ = ∫ t, w t * f t := by
      intro f
      rw [hρ, integral_withDensity_eq_integral_toReal_smul₀ hwm.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [ENNReal.toReal_ofReal (hw0 t), smul_eq_mul]
    have harc : ∀ a, ρ.real (arc d u a) = ∫ t in arc d u a, w t := by
      intro a
      have hm : MeasurableSet (arc d u a) := measurableSet_closedBall
      rw [← integral_indicator_one hm, hρint, ← integral_indicator hm]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      by_cases h : t ∈ arc d u a <;> simp [h]
    simp_rw [← harc]
    refine (sum_measure_arc_le ρ (B := C * g d) (by omega) hu0 hu fun m hm => ?_).trans_eq
      (by ring)
    rw [hρint]
    refine le_trans ?_ (hBessel d m hd hm)
    refine integral_mono_of_nonneg (ae_of_all _ fun t => mul_nonneg (hw0 t) (sq_nonneg _))
      ((hGm d m).integrable_norm_pow two_ne_zero) (ae_of_all _ fun t => ?_)
    simp only [norm_mul, mul_pow]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
  have hw00 : ∀ᵐ t ∂volume, w t = 0 := (integral_eq_zero_iff_of_nonneg hw0 hwi).1 hzero
  have hA0 : ∀ᵐ t ∂(AddCircle.haarAddCircle (T := 1)), A t = 0 := by
    rw [show ae (AddCircle.haarAddCircle (T := 1)) = ae volume from congrArg _ hhaar]
    filter_upwards [hw00] with t ht
    by_contra h
    have : 0 < w t := lt_min (by positivity) one_pos
    exact this.ne' ht
  have h0 : α 0 = 0 := by
    rw [← hAc, fourierCoeff]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hA0] with t ht
    simp [ht]
  simp only [hα, U_zero, Complex.ofReal_eq_zero] at h0
  have h1 : coord ν 0 = innov ν + (past ν 0).starProjection (coord ν 0) := by
    rw [innov, sub_add_cancel]
  have h2 : ⟪innov ν, (past ν 0).starProjection (coord ν 0)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact innov_orthogonal _ (Submodule.starProjection_apply_mem _ _)
  rw [h1, he, inner_smul_left, inner_add_right, h2, add_zero,
    real_inner_self_eq_norm_sq] at h0
  simp only [conj_trivial, mul_eq_zero, inv_eq_zero, sq_eq_zero_iff, or_self] at h0
  exact hne (norm_eq_zero.1 h0)

end Stationary

/-! ## Words, prediction and counting -/

/-- A finite word all of whose internal progression sums obey the bound `C * g d`. -/
def Internal (C : ℝ) (g : ℕ → ℝ) (N : ℕ) (w : Fin N → Bool) : Prop :=
  ∀ a m d : ℕ, 1 ≤ d → 1 ≤ m → ∀ h : ∀ j : Fin m, a + j.val * d < N,
    |∑ j : Fin m, sgn (w ⟨a + j.val * d, h j⟩)| ≤ C * g d

open Classical in
/-- The set of internally admissible words of length `N`. -/
def internalWords (C : ℝ) (g : ℕ → ℝ) (N : ℕ) : Finset (Fin N → Bool) :=
  univ.filter (Internal C g N)

/-- The number of words with at most `k` prediction errors. -/
lemma card_few_errors (N L k : ℕ) (f : (ℕ → Bool) → Bool)
    (hf : ∀ x y : ℕ → Bool, (∀ i < L, x i = y i) → f x = f y)
    (ext : (Fin N → Bool) → ℕ → Bool) (hext : ∀ w (i : Fin N), ext w i = w i)
    (W : Finset (Fin N → Bool))
    (hW : ∀ w ∈ W, ((Ico L N).filter
      fun s => ext w s ≠ f fun i => ext w (s - (i + 1))).card ≤ k) :
    W.card ≤ 2 ^ L * ∑ i ∈ range (k + 1), N.choose i := by
  let E : (Fin N → Bool) → Finset ℕ := fun w =>
    (Ico L N).filter fun s => ext w s ≠ f fun i => ext w (s - (i + 1))
  let code : (Fin N → Bool) → (Fin L → Bool) × Finset ℕ := fun w => (fun i => ext w i, E w)
  let T : Finset (Finset ℕ) := (range (k + 1)).biUnion fun i => (range N).powersetCard i
  have hmaps : Set.MapsTo code W ((univ : Finset (Fin L → Bool)) ×ˢ T : Finset _) := by
    intro w hw
    rw [mem_coe, mem_product]
    refine ⟨mem_univ _, mem_biUnion.2 ⟨(E w).card, ?_, ?_⟩⟩
    · exact mem_range.2 (Nat.lt_succ_of_le (hW w hw))
    · refine mem_powersetCard.2 ⟨fun s hs => ?_, rfl⟩
      exact mem_range.2 (mem_Ico.1 (mem_filter.1 hs).1).2
  have hinj : Set.InjOn code W := by
    intro v _ w _ h
    have h1 : ∀ i < L, ext v i = ext w i := fun i hi => congrFun (congrArg Prod.fst h) ⟨i, hi⟩
    have h2 : E v = E w := congrArg Prod.snd h
    have h3 : ∀ s, s < N → ext v s = ext w s := by
      intro s
      induction s using Nat.strong_induction_on with
      | _ s ih =>
        intro hs
        rcases lt_or_ge s L with hL | hL
        · exact h1 s hL
        have h4 : f (fun i => ext v (s - (i + 1))) = f fun i => ext w (s - (i + 1)) :=
          hf _ _ fun i hi => ih _ (by omega) (by omega)
        have h5 : s ∈ E v ↔ s ∈ E w := by rw [h2]
        simp only [E, mem_filter, mem_Ico, hL, hs, and_self, true_and, h4] at h5
        revert h5
        cases ext v s <;> cases ext w s <;> cases f (fun i => ext w (s - (i + 1))) <;> simp
    funext i
    rw [← hext v i, ← hext w i]
    exact h3 i i.2
  refine (card_le_card_of_injOn code hmaps hinj).trans ?_
  rw [card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  refine Nat.mul_le_mul_left _ (card_biUnion_le.trans (le_of_eq ?_))
  simp only [card_powersetCard, card_range]

lemma sum_choose_le (N k : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∑ i ∈ range (k + 1), (N.choose i : ℝ) ≤ (1 + t) ^ N / t ^ k := by
  rw [le_div_iff₀ (by positivity), sum_mul]
  have h1 : ∑ i ∈ range (k + 1), (N.choose i : ℝ) * t ^ k
      ≤ ∑ i ∈ range (k + 1), t ^ i * N.choose i := by
    refine sum_le_sum fun i hi => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one ht0.le ht1 (Nat.lt_succ_iff.1 (mem_range.1 hi))) (Nat.cast_nonneg _)
  refine h1.trans ?_
  have h2 : (1 + t) ^ N = ∑ i ∈ range (N + 1), t ^ i * N.choose i := by
    rw [add_comm, add_pow]
    simp
  have h3 : ∑ i ∈ range (k + 1), t ^ i * N.choose i
      = ∑ i ∈ (range (k + 1)).filter (· ∈ range (N + 1)), t ^ i * N.choose i := by
    refine (sum_filter_of_ne fun i _ h => ?_).symm
    rw [mem_range]
    by_contra h'
    exact h (by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp)
  rw [h2, h3]
  exact sum_le_sum_of_subset_of_nonneg (fun i hi => (mem_filter.1 hi).2)
    fun _ _ _ => by positivity

/-- A finite word extended by `true` to a sequence and read from the origin `s`. -/
def place {N : ℕ} (w : Fin N → Bool) (s : ℕ) : ℤ → Bool := fun n =>
  if h : 0 ≤ n + s ∧ (n + s).toNat < N then w ⟨(n + s).toNat, h.2⟩ else true

lemma place_apply {N : ℕ} (w : Fin N → Bool) (s : ℕ) (n : ℤ) (k : ℕ) (hk : n + s = k)
    (hkN : k < N) : place w s n = w ⟨k, hkN⟩ := by
  have h : 0 ≤ n + s ∧ (n + s).toNat < N := by omega
  rw [place, dite_eq_left h]
  congr 1
  exact Fin.ext (show (n + s).toNat = k by omega)

/-- The law of a uniform word of `W` seen from a uniform origin. -/
def law {N : ℕ} (W : Finset (Fin N → Bool)) : Measure (ℤ → Bool) :=
  ((W.card * N : ℕ) : ℝ≥0∞)⁻¹ • ∑ p ∈ W ×ˢ range N, Measure.dirac (place p.1 p.2)

lemma law_prob {N : ℕ} {W : Finset (Fin N → Bool)} (hW : W.Nonempty) (hN : 0 < N) :
    IsProbabilityMeasure (law W) := by
  constructor
  have h : W.card * N ≠ 0 := Nat.mul_ne_zero (card_ne_zero.2 hW) hN.ne'
  rw [law, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [measure_univ, sum_const, card_product, card_range, nsmul_eq_mul, mul_one,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast h) (ENNReal.natCast_ne_top _)

lemma integral_law {N : ℕ} (W : Finset (Fin N → Bool)) (f : (ℤ → Bool) → ℝ) :
    ∫ x, f x ∂law W = ((W.card * N : ℕ) : ℝ)⁻¹ * ∑ w ∈ W, ∑ s ∈ range N, f (place w s) := by
  rw [law, integral_smul_measure, integral_finsetSum_measure
    fun p _ => integrable_dirac (by simp)]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  rw [sum_product]

lemma average_le {N : ℕ} {W : Finset (Fin N → Bool)} (hW : W.Nonempty) (hN : 0 < N)
    (f : (ℤ → Bool) → ℝ) (c : ℝ) (h : ∀ w ∈ W, ∑ s ∈ range N, f (place w s) ≤ c * N) :
    ∫ x, f x ∂law W ≤ c := by
  have h0 : (0 : ℝ) < ((W.card * N : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hW.card_pos hN
  rw [integral_law, inv_mul_le_iff₀ h0]
  refine (sum_le_sum h).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul]
  push_cast
  ring

/-- Invariance under the shift, up to a boundary term. -/
lemma integral_law_shift {N : ℕ} {W : Finset (Fin N → Bool)} (hW : W.Nonempty) (hN : 0 < N)
    (f : (ℤ → Bool) → ℝ) (M : ℝ) (hf : ∀ x, |f x| ≤ M) :
    |(∫ x, f (shift 1 x) ∂law W) - ∫ x, f x ∂law W| ≤ 2 * M / N := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf fun _ => true)
  have h0 : (0 : ℝ) < ((W.card * N : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hW.card_pos hN
  have hsh : ∀ (w : Fin N → Bool) (s : ℕ), shift 1 (place w s) = place w (s + 1) := by
    intro w s
    funext n
    have : n + 1 + (s : ℤ) = n + ((s + 1 : ℕ) : ℤ) := by push_cast; ring
    simp only [shift, place, this]
  have h1 : ∀ w ∈ W, |∑ s ∈ range N, f (shift 1 (place w s))
      - ∑ s ∈ range N, f (place w s)| ≤ 2 * M := by
    intro w _
    simp_rw [hsh]
    rw [← sum_sub_distrib, sum_range_sub (fun s => f (place w s))]
    have h2 := abs_sub (f (place w N)) (f (place w 0))
    have h3 := hf (place w N)
    have h4 := hf (place w 0)
    linarith
  rw [integral_law, integral_law, ← mul_sub, ← sum_sub_distrib, abs_mul,
    abs_of_pos (inv_pos.2 h0), inv_mul_le_iff₀ h0]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h1).trans (le_of_eq ?_))
  have : (N : ℝ) ≠ 0 := by positivity
  rw [sum_const, nsmul_eq_mul]
  push_cast
  field_simp

/-- Progression second moments of a uniform internally admissible word at a uniform origin. -/
lemma integral_law_moment {C : ℝ} {g : ℕ → ℝ} {N : ℕ} {W : Finset (Fin N → Bool)}
    (hWne : W.Nonempty) (hN : 0 < N) (hW : ∀ w ∈ W, Internal C g N w)
    (d m : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) :
    ∫ x, (∑ i ∈ range m, sgn (x ((i * d : ℕ) : ℤ))) ^ 2 ∂law W
      ≤ (C * g d) ^ 2 + (m : ℝ) ^ 2 * (m * d : ℕ) / N := by
  refine average_le hWne hN _ _ fun w hw => ?_
  set bad := (range N).filter fun s => ¬ s + m * d ≤ N
  have hbad : bad.card ≤ m * d := by
    have : bad ⊆ Ico (N - m * d) N := by
      intro s hs
      rw [mem_filter, mem_range] at hs
      rw [mem_Ico]
      omega
    refine (card_le_card this).trans ?_
    rw [Nat.card_Ico]
    omega
  have h1 : ∀ s ∈ range N, (∑ i ∈ range m, sgn (place w s ((i * d : ℕ) : ℤ))) ^ 2
      ≤ (C * g d) ^ 2 + if s ∈ bad then (m : ℝ) ^ 2 else 0 := by
    intro s hs
    by_cases hsb : s ∈ bad
    · rw [ite_eq_left hsb]
      have h2 : |∑ i ∈ range m, sgn (place w s ((i * d : ℕ) : ℤ))| ≤ m := by
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp [abs_sgn]
      have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      rw [sq_abs] at h3
      have := sq_nonneg (C * g d)
      linarith
    · rw [ite_eq_right hsb, add_zero]
      have h2 : s + m * d ≤ N := by
        by_contra h
        exact hsb (mem_filter.2 ⟨hs, h⟩)
      have h3 : ∀ j : Fin m, s + j.val * d < N := by
        intro j
        have h4 : (j.val + 1) * d ≤ m * d := Nat.mul_le_mul_right _ j.2
        rw [Nat.add_mul, one_mul] at h4
        omega
      have h4 : ∑ i ∈ range m, sgn (place w s ((i * d : ℕ) : ℤ))
          = ∑ j : Fin m, sgn (w ⟨s + j.val * d, h3 j⟩) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine sum_congr rfl fun j _ => ?_
        rw [place_apply w s _ (s + j.val * d) (by push_cast; ring) (h3 j)]
      rw [h4]
      have h5 := pow_le_pow_left₀ (abs_nonneg _) (hW w hw s m d hd hm h3) 2
      rwa [sq_abs] at h5
  refine (sum_le_sum h1).trans ?_
  have hNR : (N : ℝ) ≠ 0 := by positivity
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_ite_mem, sum_const,
    nsmul_eq_mul]
  have h2 : (((range N) ∩ bad).card : ℝ) ≤ (m * d : ℕ) := by
    exact_mod_cast (card_le_card inter_subset_right).trans hbad
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (m : ℝ))
  have h4 : ((C * g d) ^ 2 + (m : ℝ) ^ 2 * (m * d : ℕ) / N) * N
      = N * (C * g d) ^ 2 + (m * d : ℕ) * (m : ℝ) ^ 2 := by
    field_simp
  rw [h4]
  linarith

/-- If `∑ 1 / g d ^ 2` diverges, the internally admissible words grow subexponentially. -/
theorem card_internalWords_lt_exp (g : ℕ → ℝ) (hg : ∀ d, 1 ≤ d → 0 < g d)
    (hmono : MonotoneOn g (Set.Ici 1)) (hdiv : ¬ Summable fun d : ℕ => 1 / g (d + 1) ^ 2)
    (C h : ℝ) (hh : 0 < h) :
    ∀ᶠ N : ℕ in atTop, ((internalWords C g N).card : ℝ) < Real.exp (h * N) := by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨φ, hφ, hbig⟩ := extraction_of_frequently_atTop
    (hcon.and_eventually (eventually_gt_atTop 0))
  set W : ∀ k, Finset (Fin (φ k) → Bool) := fun k => internalWords C g (φ k) with hWdef
  have hN : ∀ k, 0 < φ k := fun k => (hbig k).2
  have hcard : ∀ k, Real.exp (h * φ k) ≤ (W k).card := fun k => not_lt.1 (hbig k).1
  have hne : ∀ k, (W k).Nonempty := by
    intro k
    rw [← card_pos]
    have : (0 : ℝ) < (W k).card := (Real.exp_pos _).trans_le (hcard k)
    exact_mod_cast this
  have hint : ∀ k, ∀ w ∈ W k, Internal C g (φ k) w := by
    intro k w hw
    simp only [hWdef, internalWords, mem_filter] at hw
    exact hw.2
  -- a weak limit of the laws
  let P : ℕ → ProbabilityMeasure (ℤ → Bool) := fun k => ⟨law (W k), law_prob (hne k) (hN k)⟩
  obtain ⟨Pinf, ψ, hψ, hlim⟩ := CompactSpace.tendsto_subseq P
  set ν : Measure (ℤ → Bool) := (Pinf : Measure (ℤ → Bool)) with hνdef
  have hψtop : Tendsto (fun k => φ (ψ k)) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hinvN : ∀ c : ℝ, Tendsto (fun k => c / (φ (ψ k) : ℝ)) atTop (𝓝 0) := fun c =>
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hψtop)
  have hconv : ∀ f : (ℤ → Bool) → ℝ, Continuous f →
      Tendsto (fun k => ∫ x, f x ∂law (W (ψ k))) atTop (𝓝 (∫ x, f x ∂ν)) := by
    intro f hf
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim
      (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)
  -- the limit is stationary
  have hstat : MeasurePreserving (shift 1) ν ν := by
    refine ⟨(continuous_shift 1).measurable, ?_⟩
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map (continuous_shift 1).aemeasurable f.continuous.aestronglyMeasurable]
    have h1 := (hconv _ (f.continuous.comp (continuous_shift 1))).sub (hconv _ f.continuous)
    have h2 : Tendsto (fun k => (∫ x, f (shift 1 x) ∂law (W (ψ k)))
        - ∫ x, f x ∂law (W (ψ k))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_) (hinvN (2 * ‖f‖))
      exact integral_law_shift (hne _) (hN _) f ‖f‖ fun x => f.norm_coe_le_norm x
    exact sub_eq_zero.1 (tendsto_nhds_unique h1 h2)
  -- the second moments of the progressions
  have hmom : ∀ d m : ℕ, 1 ≤ d → 1 ≤ m →
      ‖∑ i ∈ range m, coord ν ((i * d : ℕ) : ℤ)‖ ^ 2 ≤ (C * g d) ^ 2 := by
    intro d m hd hm
    set f : (ℤ → Bool) → ℝ := fun x => (∑ i ∈ range m, sgn (x ((i * d : ℕ) : ℤ))) ^ 2 with hf
    have hfc : Continuous f := (continuous_finsetSum _ fun i _ => continuous_coord _).pow 2
    have h1 : ‖∑ i ∈ range m, coord ν ((i * d : ℕ) : ℤ)‖ ^ 2 = ∫ x, f x ∂ν := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      have h2 : ∀ᵐ x ∂ν, ∀ i ∈ range m,
          coord ν ((i * d : ℕ) : ℤ) x = sgn (x ((i * d : ℕ) : ℤ)) := by
        rw [eventually_all_finset]
        intro i _
        exact (memLp_coord ν _).coeFn_toLp
      filter_upwards [h2, Lp.coeFn_fun_finsetSum (range m) (fun i => coord ν ((i * d : ℕ) : ℤ))]
        with x hx hx'
      rw [hx', sum_congr rfl hx, hf]
      simp [sq]
    rw [h1]
    have h3 : Tendsto (fun k => (C * g d) ^ 2 + (m : ℝ) ^ 2 * (m * d : ℕ) / (φ (ψ k) : ℝ)) atTop
        (𝓝 ((C * g d) ^ 2 + 0)) := tendsto_const_nhds.add (hinvN _)
    rw [add_zero] at h3
    exact le_of_tendsto_of_tendsto' (hconv f hfc) h3 fun k =>
      integral_law_moment (hne _) (hN _) (hint _) d m hd hm
  have hdet := innov_eq_zero g hg hmono hdiv C hmom hstat
  -- hence the present is predicted by finitely much of the past
  set t : ℝ := min (h / 4) 1 with ht
  have ht0 : 0 < t := lt_min (by positivity) one_pos
  have hlog : 0 ≤ -Real.log t := neg_nonneg.2 (Real.log_nonpos ht0.le (min_le_right _ _))
  set ε : ℝ := h / (8 * (-Real.log t + 1)) with hε
  have hε0 : 0 < ε := div_pos hh (by linarith)
  have hX0 : coord ν 0 ∈ past ν 0 := by
    rw [innov, sub_eq_zero] at hdet
    rw [hdet]
    exact Submodule.starProjection_apply_mem _ _
  have hclos : coord ν 0 ∈ closure (Submodule.span ℝ (coord ν '' Set.Iio 0) : Set (Lp ℝ 2 ν)) := by
    rwa [← Submodule.topologicalClosure_coe]
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.1 hclos (Real.sqrt ε) (Real.sqrt_pos.2 hε0)
  obtain ⟨c, hc, hcy⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1 hy
  rw [Finsupp.mem_supported] at hc
  set L : ℕ := c.support.sup Int.natAbs with hL
  set f : (ℕ → Bool) → Bool := fun p =>
    decide (0 ≤ ∑ n ∈ c.support, c n * sgn (p (n.natAbs - 1))) with hfdef
  have hfL : ∀ x y : ℕ → Bool, (∀ i < L, x i = y i) → f x = f y := by
    intro x y hxy
    have h1 : ∑ n ∈ c.support, c n * sgn (x (n.natAbs - 1))
        = ∑ n ∈ c.support, c n * sgn (y (n.natAbs - 1)) := by
      refine sum_congr rfl fun n hn => ?_
      have h2 : n < 0 := hc (mem_coe.2 hn)
      have h3 : n.natAbs ≤ L := le_sup (f := Int.natAbs) hn
      rw [hxy _ (by omega)]
    simp only [hfdef, h1]
  set err : (ℤ → Bool) → ℝ := fun x =>
    if x 0 = f (fun i => x (-((i : ℤ) + 1))) then 0 else 1 with herr
  have herrc : Continuous err := by
    have h1 : Continuous fun x : ℤ → Bool => f (fun i => x (-((i : ℤ) + 1))) := by
      have h2 : (fun x : ℤ → Bool => f (fun i => x (-((i : ℤ) + 1))))
          = (fun q : c.support → Bool =>
              decide (0 ≤ ∑ n : c.support, c n * sgn (q n)))
            ∘ fun x n => x (-(((n : ℤ).natAbs - 1 : ℕ) + 1 : ℤ)) := by
        funext x
        simp only [hfdef, Function.comp_apply]
        rw [← sum_coe_sort c.support]
      rw [h2]
      exact continuous_of_discreteTopology.comp (continuous_pi fun _ => continuous_apply _)
    have h3 : err = (fun q : Bool × Bool => if q.1 = q.2 then (0 : ℝ) else 1)
        ∘ fun x => (x 0, f (fun i => x (-((i : ℤ) + 1)))) := rfl
    rw [h3]
    exact continuous_of_discreteTopology.comp ((continuous_apply 0).prodMk h1)
  have herrν : ∫ x, err x ∂ν < ε := by
    set D := coord ν 0 - y with hD
    have h1 : ‖D‖ ^ 2 < ε := by
      rw [dist_eq_norm] at hdist
      have h2 := pow_lt_pow_left₀ hdist (norm_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt hε0.le] at h2
    have h2 : ‖D‖ ^ 2 = ∫ x, D x ^ 2 ∂ν := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun x => by simp [sq])
    have h3 : ∀ᵐ x ∂ν, y x = ∑ n ∈ c.support, c n * sgn (x n) := by
      have h4 : y = ∑ n ∈ c.support, c n • coord ν n := by
        rw [← hcy, Finsupp.linearCombination_apply]
        rfl
      have h5 : ∀ᵐ x ∂ν, ∀ n ∈ c.support, (c n • coord ν n : Lp ℝ 2 ν) x = c n * sgn (x n) := by
        rw [eventually_all_finset]
        intro n _
        filter_upwards [Lp.coeFn_smul (c n) (coord ν n), (memLp_coord ν n).coeFn_toLp]
          with x hx hx'
        rw [hx, Pi.smul_apply, smul_eq_mul]
        exact congrArg (c n * ·) hx'
      filter_upwards [h5, Lp.coeFn_fun_finsetSum c.support (fun n => c n • coord ν n)] with x hx hx'
      rw [h4, hx', sum_congr rfl hx]
    have h6 : ∀ᵐ x ∂ν, err x ≤ D x ^ 2 := by
      filter_upwards [h3, Lp.coeFn_sub (coord ν 0) y, (memLp_coord ν 0).coeFn_toLp]
        with x hx hx' hx0
      have h7 : D x = sgn (x 0) - ∑ n ∈ c.support, c n * sgn (x n) := by
        rw [hD, hx', Pi.sub_apply, hx]
        exact congrArg (· - _) hx0
      have h8 : f (fun i => x (-((i : ℤ) + 1)))
          = decide (0 ≤ ∑ n ∈ c.support, c n * sgn (x n)) := by
        have h9 : ∑ n ∈ c.support, c n * sgn (x (-(((n.natAbs - 1 : ℕ) : ℤ) + 1)))
            = ∑ n ∈ c.support, c n * sgn (x n) := by
          refine sum_congr rfl fun n hn => ?_
          have h10 : n < 0 := hc (mem_coe.2 hn)
          have h11 : -(((n.natAbs - 1 : ℕ) : ℤ) + 1) = n := by omega
          rw [h11]
        simp only [hfdef, h9]
      rw [herr]
      dsimp only
      split_ifs with h12
      · exact sq_nonneg _
      rw [h8] at h12
      rw [h7]
      set z := ∑ n ∈ c.support, c n * sgn (x n)
      by_cases hz : 0 ≤ z
      · have h13 : x 0 = false := by
          simpa [hz] using h12
        rw [h13]
        simp only [sgn, Bool.false_eq_true, ite_false]
        nlinarith
      · have h13 : x 0 = true := by
          simpa [hz] using h12
        rw [h13]
        simp only [sgn, ite_true]
        nlinarith
    refine lt_of_le_of_lt (integral_mono_ae ?_ (Lp.memLp D).integrable_sq h6) (h2 ▸ h1)
    exact herrc.integrable_of_hasCompactSupport (.of_compactSpace _)
  -- and so there are few words
  have hfew : ∀ᶠ k in atTop, ∫ x, err x ∂law (W (ψ k)) < ε :=
    (hconv err herrc).eventually_lt_const herrν
  have hcount : ∀ᶠ k in atTop, Real.exp (h * φ (ψ k))
      ≤ 2 ^ (L + 1) * Real.exp (h / 2 * φ (ψ k)) := by
    filter_upwards [hfew] with k hk
    set N := φ (ψ k)
    set V := W (ψ k) with hV
    have hNpos : 0 < N := hN _
    let ext : (Fin N → Bool) → ℕ → Bool := fun w s => place w s 0
    have hext : ∀ w (i : Fin N), ext w i = w i := fun w i =>
      place_apply w i 0 i (by simp) i.2
    let E : (Fin N → Bool) → Finset ℕ := fun w =>
      (Ico L N).filter fun s => ext w s ≠ f fun i => ext w (s - (i + 1))
    have hE : ∀ w, ((E w).card : ℝ) ≤ ∑ s ∈ range N, err (place w s) := by
      intro w
      have h1 : ∀ s ∈ E w, err (place w s) = 1 := by
        intro s hs
        rw [mem_filter, mem_Ico] at hs
        have h2 : f (fun i => place w s (-((i : ℤ) + 1)))
            = f fun i => ext w (s - (i + 1)) := by
          refine hfL (fun i => place w s (-((i : ℤ) + 1))) (fun i => ext w (s - (i + 1)))
            fun i hi => ?_
          have h3 : -((i : ℤ) + 1) + s = 0 + ((s - (i + 1) : ℕ) : ℤ) := by omega
          simp only [ext, place, h3]
        rw [herr]
        dsimp only
        rw [ite_eq_right]
        rw [h2]
        exact hs.2
      have h4 : ∑ s ∈ E w, err (place w s) = (E w).card := by
        rw [sum_congr rfl h1]
        simp
      rw [← h4]
      refine sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun s _ _ => ?_
      · exact mem_range.2 (mem_Ico.1 (mem_filter.1 hs).1).2
      · rw [herr]
        dsimp only
        split_ifs <;> norm_num
    have htot : ∑ w ∈ V, ((E w).card : ℝ) ≤ ε * (V.card * N) := by
      have h1 : (0 : ℝ) < ((V.card * N : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (hne (ψ k)).card_pos hNpos
      rw [integral_law, inv_mul_lt_iff₀ h1] at hk
      refine (sum_le_sum fun w _ => hE w).trans (hk.le.trans (le_of_eq ?_))
      push_cast
      ring
    set K := ⌊2 * ε * N⌋₊ with hK
    set G := V.filter fun w => (E w).card ≤ K with hG
    have hGbig : (V.card : ℝ) ≤ 2 * G.card := by
      set Bd := V.filter fun w => ¬ (E w).card ≤ K with hBd
      have h1 : (G.card : ℝ) + Bd.card = V.card := by
        exact_mod_cast card_filter_add_card_filter_not (s := V) fun w => (E w).card ≤ K
      have h2 : (Bd.card : ℝ) * (2 * ε * N) ≤ ∑ w ∈ V, ((E w).card : ℝ) := by
        have h3 : ∀ w ∈ Bd, 2 * ε * N ≤ ((E w).card : ℝ) := by
          intro w hw
          rw [hBd, mem_filter, not_le, hK] at hw
          exact ((Nat.floor_lt (by positivity)).1 hw.2).le
        have h4 := card_nsmul_le_sum Bd (fun w => ((E w).card : ℝ)) _ h3
        rw [nsmul_eq_mul] at h4
        exact h4.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ => Nat.cast_nonneg _)
      have h5 : 0 < ε * N := mul_pos hε0 (by exact_mod_cast hNpos)
      have h6 : (Bd.card : ℝ) * 2 ≤ V.card := by
        refine le_of_mul_le_mul_right ?_ h5
        calc (Bd.card : ℝ) * 2 * (ε * N) = Bd.card * (2 * ε * N) := by ring
          _ ≤ ε * (V.card * N) := h2.trans htot
          _ = V.card * (ε * N) := by ring
      linarith
    have hGcard := card_few_errors N L K f hfL ext hext G fun w hw => (mem_filter.1 hw).2
    have h1 : (G.card : ℝ) ≤ 2 ^ L * ((1 + t) ^ N / t ^ K) := by
      have h2 : (G.card : ℝ) ≤ 2 ^ L * ∑ i ∈ range (K + 1), (N.choose i : ℝ) := by
        exact_mod_cast hGcard
      exact h2.trans (mul_le_mul_of_nonneg_left (sum_choose_le N K ht0 (min_le_right _ _))
        (by positivity))
    have h3 : (1 + t) ^ N / t ^ K ≤ Real.exp (h / 2 * N) := by
      have h4 : (1 + t) ^ N ≤ Real.exp (t * N) := by
        rw [mul_comm, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp t]) N
      have h5 : (t ^ K)⁻¹ = Real.exp ((K : ℝ) * -Real.log t) := by
        rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log ht0, inv_pow]
      rw [div_eq_mul_inv, h5]
      refine (mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      have h6 : (K : ℝ) ≤ 2 * ε * N := Nat.floor_le (by positivity)
      have h7 : 2 * ε * -Real.log t ≤ h / 4 := by
        have h8 : ε * (8 * (-Real.log t + 1)) = h := by
          rw [hε]
          exact div_mul_cancel₀ _ (by linarith : (8 * (-Real.log t + 1)) ≠ 0)
        nlinarith
      have h9 := mul_le_mul_of_nonneg_right h6 hlog
      have h10 := mul_le_mul_of_nonneg_right h7 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
      have h11 := mul_le_mul_of_nonneg_right (min_le_left (h / 4) 1)
        (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
      rw [← ht] at h11
      nlinarith
    calc Real.exp (h * N) ≤ V.card := hcard _
      _ ≤ 2 * G.card := hGbig
      _ ≤ 2 * (2 ^ L * Real.exp (h / 2 * N)) := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = 2 ^ (L + 1) * Real.exp (h / 2 * N) := by ring
  have hgrow : Tendsto (fun k => Real.exp (h / 2 * φ (ψ k))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_natCast_atTop_atTop.comp hψtop).const_mul_atTop (by positivity))
  obtain ⟨k, hk1, hk2⟩ := (hcount.and (hgrow.eventually_gt_atTop (2 ^ (L + 1)))).exists
  have h1 : Real.exp (h * φ (ψ k))
      = Real.exp (h / 2 * φ (ψ k)) * Real.exp (h / 2 * φ (ψ k)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h1] at hk1
  exact absurd hk1 (not_le.2 (mul_lt_mul_of_pos_right hk2 (Real.exp_pos _)))

/-! ## The entropy of the two-sided system -/

/-- A two-sided sign sequence all of whose progression sums obey the bound `C * g d`. -/
def Admissible (C : ℝ) (g : ℕ → ℝ) (x : ℤ → Bool) : Prop :=
  ∀ (a : ℤ) (m d : ℕ), 1 ≤ m → 1 ≤ d → |∑ j ∈ range m, sgn (x (a + j * d))| ≤ C * g d

open Classical in
/-- The length `N` words occurring in the admissible sequences. -/
def factors (C : ℝ) (g : ℕ → ℝ) (N : ℕ) : Finset (Fin N → Bool) :=
  univ.filter fun w => ∃ x, Admissible C g x ∧ ∀ i : Fin N, x i = w i

lemma factors_subset (C : ℝ) (g : ℕ → ℝ) (N : ℕ) : factors C g N ⊆ internalWords C g N := by
  intro w hw
  simp only [factors, internalWords, mem_filter, mem_univ, true_and] at hw ⊢
  obtain ⟨x, hx, hxw⟩ := hw
  intro a m d hd hm h
  have h1 : ∑ j : Fin m, sgn (w ⟨a + j.val * d, h j⟩)
      = ∑ j ∈ range m, sgn (x ((a : ℤ) + j * d)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [← hxw ⟨_, h j⟩]
    push_cast
    rfl
  rw [h1]
  exact hx a m d hm hd

lemma admissible_shift {C : ℝ} {g : ℕ → ℝ} {x : ℤ → Bool} (hx : Admissible C g x) (k : ℤ) :
    Admissible C g (shift k x) := by
  intro a m d hm hd
  have h := hx (a + k) m d hm hd
  simp only [shift, add_right_comm a _ k]
  exact h

lemma card_factors_add (C : ℝ) (g : ℕ → ℝ) (M N : ℕ) :
    (factors C g (M + N)).card ≤ (factors C g M).card * (factors C g N).card := by
  rw [← card_product]
  refine card_le_card_of_injOn
    (fun w => (fun i => w (Fin.castAdd N i), fun i => w (Fin.natAdd M i))) (fun w hw => ?_)
    (fun v _ w _ h => ?_)
  · simp only [factors, coe_product, Set.mem_prod, coe_filter, mem_univ, true_and,
      Set.mem_ofPred_eq] at hw ⊢
    obtain ⟨x, hx, hxw⟩ := hw
    refine ⟨⟨x, hx, fun i => ?_⟩, shift M x, admissible_shift hx M, fun i => ?_⟩
    · simpa using hxw (Fin.castAdd N i)
    · have := hxw (Fin.natAdd M i)
      simpa [shift, add_comm] using this
  · rw [Prod.mk.injEq] at h
    funext i
    induction i using Fin.addCases with
    | left i => exact congrFun h.1 i
    | right i => exact congrFun h.2 i

/-- The entropy of `X_C` exists: `log p_C N / N` converges. -/
theorem entropy_limit_exists (C : ℝ) (g : ℕ → ℝ) :
    ∃ H : ℝ, Tendsto (fun N : ℕ => Real.log (factors C g N).card / N) atTop (𝓝 H) := by
  by_cases hne : ∃ x, Admissible C g x
  · obtain ⟨x, hx⟩ := hne
    have hpos : ∀ N, 0 < (factors C g N).card := by
      intro N
      refine card_pos.2 ⟨fun i => x i, ?_⟩
      simp only [factors, mem_filter, mem_univ, true_and]
      exact ⟨x, hx, fun _ => rfl⟩
    have hsub : Subadditive fun N => Real.log (factors C g N).card := by
      intro M N
      have h1 : ∀ n, (0 : ℝ) < (factors C g n).card := fun n => by exact_mod_cast hpos n
      rw [← Real.log_mul (h1 M).ne' (h1 N).ne']
      exact Real.log_le_log (h1 _) (by exact_mod_cast card_factors_add C g M N)
    refine ⟨_, hsub.tendsto_lim ⟨0, ?_⟩⟩
    rintro _ ⟨N, rfl⟩
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  · classical
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards with N
    have : factors C g N = ∅ := by
      rw [factors, filter_eq_empty_iff]
      exact fun w _ ⟨x, hx, _⟩ => hne ⟨x, hx⟩
    simp [this]

/-- If `∑ 1 / g d ^ 2` diverges then `X_C` has zero entropy, for every `C`. -/
theorem entropy_zero_of_not_summable (g : ℕ → ℝ) (hg : ∀ d, 1 ≤ d → 0 < g d)
    (hmono : MonotoneOn g (Set.Ici 1)) (hdiv : ¬ Summable fun d : ℕ => 1 / g (d + 1) ^ 2)
    (C : ℝ) :
    Tendsto (fun N : ℕ => Real.log (factors C g N).card / N) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [card_internalWords_lt_exp g hg hmono hdiv C (ε / 2) (by positivity),
    eventually_gt_atTop 0] with N hN hN0
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have h0 : 0 ≤ Real.log (factors C g N).card / N :=
    div_nonneg (Real.log_natCast_nonneg _) hN'.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0, div_lt_iff₀ hN']
  rcases Nat.eq_zero_or_pos (factors C g N).card with h | h
  · rw [h]
    simpa using mul_pos hε hN'
  have h1 : ((factors C g N).card : ℝ) < Real.exp (ε / 2 * N) := by
    refine lt_of_le_of_lt ?_ hN
    exact_mod_cast card_le_card (factors_subset C g N)
  have h2 := Real.log_lt_log (by exact_mod_cast h) h1
  rw [Real.log_exp] at h2
  have := mul_pos hε hN'
  linarith

/-- **Necessity.** Positive entropy of `X_C` for some `C` forces `∑ 1 / g d ^ 2 < ∞`. -/
theorem summable_of_positive_entropy (g : ℕ → ℝ) (hg : ∀ d, 1 ≤ d → 0 < g d)
    (hmono : MonotoneOn g (Set.Ici 1))
    (hpos : ∃ C H : ℝ, 0 < H ∧
      Tendsto (fun N : ℕ => Real.log (factors C g N).card / N) atTop (𝓝 H)) :
    Summable fun d : ℕ => 1 / g (d + 1) ^ 2 := by
  obtain ⟨C, H, hH, hlim⟩ := hpos
  by_contra hdiv
  exact hH.ne' (tendsto_nhds_unique hlim (entropy_zero_of_not_summable g hg hmono hdiv C))

/-! ## The spectral measure -/

/-- `μ` is the spectral measure of the coordinate process of the law `ν`. -/
def IsSpectralMeasure (ν : Measure (ℤ → Bool)) (μ : Measure UnitAddCircle) : Prop :=
  ∀ n : ℤ, ∫ t, fourier n t ∂μ = ((∫ x, sgn (x 0) * sgn (x n) ∂ν : ℝ) : ℂ)

lemma integral_coord_mul {ν : Measure (ℤ → Bool)} (hν : MeasurePreserving (shift 1) ν ν)
    (i j : ℤ) : ∫ x, sgn (x i) * sgn (x j) ∂ν = ∫ x, sgn (x 0) * sgn (x (j - i)) ∂ν := by
  have h := preserving_shift hν i
  have hc : Continuous fun x : ℤ → Bool => sgn (x 0) * sgn (x (j - i)) :=
    (continuous_coord _).mul (continuous_coord _)
  conv_rhs => rw [← h.map_eq]
  rw [integral_map h.aemeasurable hc.aestronglyMeasurable]
  simp [shift]

/-- In the divergent case every spectral measure of a stationary law on `X_C` is singular. -/
theorem spectralMeasure_mutuallySingular (g : ℕ → ℝ) (hg : ∀ d, 1 ≤ d → 0 < g d)
    (hmono : MonotoneOn g (Set.Ici 1)) (hdiv : ¬ Summable fun d : ℕ => 1 / g (d + 1) ^ 2)
    (C : ℝ) (ν : Measure (ℤ → Bool)) [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (shift 1) ν ν) (hsupp : ∀ᵐ x ∂ν, Admissible C g x)
    (μ : Measure UnitAddCircle) [IsFiniteMeasure μ] (hμ : IsSpectralMeasure ν μ) :
    μ ⟂ₘ (volume : Measure UnitAddCircle) := by
  set w : UnitAddCircle → ℝ := fun t => (min (μ.rnDeriv volume t) 1).toReal with hw
  have hwm : Measurable w := ((Measure.measurable_rnDeriv _ _).min measurable_const).ennreal_toReal
  have hw0 : ∀ t, 0 ≤ w t := fun t => ENNReal.toReal_nonneg
  have hw1 : ∀ t, w t ≤ 1 := fun t => by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right (μ.rnDeriv volume t) 1)
    simpa using this
  have hwi : Integrable w volume :=
    Integrable.of_bound hwm.aestronglyMeasurable 1 (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (hw0 t)]
      exact hw1 t)
  have hmom : ∀ d m : ℕ, 1 ≤ d → 1 ≤ m → ∫ t, ‖ker d m t‖ ^ 2 ∂μ ≤ (C * g d) ^ 2 := by
    intro d m hd hm
    set k : ℕ → ℤ := fun i => ((i * d : ℕ) : ℤ) with hk
    have hcoord : ∀ i j : ℤ, Integrable (fun x : ℤ → Bool => sgn (x i) * sgn (x j)) ν :=
      fun i j => ((continuous_coord _).mul
        (continuous_coord _)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have h1 : ((∫ t, ‖ker d m t‖ ^ 2 ∂μ : ℝ) : ℂ)
        = ((∫ x, (∑ i ∈ range m, sgn (x (k i))) ^ 2 ∂ν : ℝ) : ℂ) := by
      have h2 : ∀ t, ((‖ker d m t‖ ^ 2 : ℝ) : ℂ)
          = ∑ i ∈ range m, ∑ j ∈ range m, fourier (k j - k i) t := by
        intro t
        rw [Complex.ofReal_pow, ← Complex.conj_mul', ker, map_sum, sum_mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [← fourier_neg, ← fourier_add, neg_add_eq_sub]
      have h3 : ∀ n : ℤ, Integrable (fun t : UnitAddCircle => fourier n t) μ := fun n =>
        (map_continuous _).integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [← integral_complex_ofReal]
      simp_rw [h2]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h3 _]
      have h4 : ∫ x, (∑ i ∈ range m, sgn (x (k i))) ^ 2 ∂ν
          = ∑ i ∈ range m, ∑ j ∈ range m, ∫ x, sgn (x (k i)) * sgn (x (k j)) ∂ν := by
        simp_rw [sq, sum_mul_sum]
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hcoord _ _]
        exact sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hcoord _ _
      rw [h4, Complex.ofReal_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => h3 _, Complex.ofReal_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [hμ, integral_coord_mul hν (k i) (k j)]
    rw [Complex.ofReal_inj] at h1
    rw [h1]
    have h5 : ∀ᵐ x ∂ν, (∑ i ∈ range m, sgn (x (k i))) ^ 2 ≤ (C * g d) ^ 2 := by
      filter_upwards [hsupp] with x hx
      have h6 := hx 0 m d hm hd
      simp only [zero_add] at h6
      have h7 : |∑ i ∈ range m, sgn (x (k i))| ≤ C * g d := by
        simpa only [hk, Nat.cast_mul] using h6
      have h8 := pow_le_pow_left₀ (abs_nonneg _) h7 2
      rwa [sq_abs] at h8
    have h9 := integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
      (integrable_const ((C * g d) ^ 2)) h5
    simpa using h9
  have hzero : ∫ t, w t = 0 := by
    refine integral_eq_zero_of_arc_bound g hg hmono hdiv w hwm.aestronglyMeasurable hw0 hw1
      (576 * C ^ 2) (by positivity) fun d hd u hu0 hu => ?_
    refine le_trans (sum_le_sum fun a _ => ?_) ((sum_measure_arc_le μ (B := C * g d) (by omega)
      hu0 hu fun m hm => hmom d m hd hm).trans_eq (by ring))
    have h1 : ∫⁻ t in arc d u a, min (μ.rnDeriv volume t) 1 ≤ μ (arc d u a) :=
      (lintegral_mono fun t => min_le_left _ _).trans (Measure.setLIntegral_rnDeriv_le _)
    have h2 : ∫ t in arc d u a, w t
        = (∫⁻ t in arc d u a, min (μ.rnDeriv volume t) 1).toReal := by
      refine integral_toReal ((Measure.measurable_rnDeriv _ _).min measurable_const).aemeasurable
        (ae_of_all _ fun t => ?_)
      exact (min_le_right _ _).trans_lt ENNReal.one_lt_top
    rw [h2]
    exact ENNReal.toReal_mono (measure_ne_top _ _) h1
  have h1 : ∀ᵐ t ∂volume, w t = 0 := (integral_eq_zero_iff_of_nonneg hw0 hwi).1 hzero
  refine (Measure.rnDeriv_eq_zero μ volume).1 ?_
  filter_upwards [h1] with t ht
  rw [hw] at ht
  dsimp only at ht
  rcases (ENNReal.toReal_eq_zero_iff _).1 ht with h | h
  · rcases min_eq_iff.1 h with h' | h'
    · exact h'.1
    · exact absurd h'.1 one_ne_zero
  · exact absurd h (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))

/-- Every stationary law has a spectral measure.  This does not show that a stationary
law on the admissible sequences exists in the divergent case. -/
theorem exists_isSpectralMeasure (ν : Measure (ℤ → Bool)) [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (shift 1) ν ν) :
    ∃ μ : Measure UnitAddCircle, IsProbabilityMeasure μ ∧ IsSpectralMeasure ν μ := by
  set r : ℤ → ℝ := fun n => ∫ x, sgn (x 0) * sgn (x n) ∂ν with hr
  have hr0 : r 0 = 1 := by
    have : ∀ x : ℤ → Bool, sgn (x 0) * sgn (x 0) = 1 := fun x => by rw [← sq, sq_sgn]
    simp [hr, this]
  set q : ℕ → UnitAddCircle → ℝ := fun N t =>
    (∫ x, ‖∑ i ∈ range N, (sgn (x i) : ℂ) * fourier (i : ℤ) t‖ ^ 2 ∂ν) / N with hq
  have hq0 : ∀ N t, 0 ≤ q N t := fun N t =>
    div_nonneg (integral_nonneg fun x => sq_nonneg _) (Nat.cast_nonneg _)
  have hcoord : ∀ i j : ℤ, Integrable (fun x : ℤ → Bool => sgn (x i) * sgn (x j)) ν :=
    fun i j => ((continuous_coord _).mul
      (continuous_coord _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hqc : ∀ N t, (q N t : ℂ)
      = (∑ i ∈ range N, ∑ j ∈ range N, (r (j - i) : ℂ) * fourier ((j : ℤ) - i) t) / N := by
    intro N t
    have h1 : ∀ x : ℤ → Bool, ((‖∑ i ∈ range N, (sgn (x i) : ℂ) * fourier (i : ℤ) t‖ ^ 2 : ℝ) : ℂ)
        = ∑ i ∈ range N, ∑ j ∈ range N,
          ((sgn (x i) * sgn (x j) : ℝ) : ℂ) * fourier ((j : ℤ) - i) t := by
      intro x
      rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← fourier_neg, sub_eq_neg_add, fourier_add]
      push_cast
      ring
    have h2 : ∀ i j : ℕ, Integrable
        (fun x : ℤ → Bool => ((sgn (x i) * sgn (x j) : ℝ) : ℂ) * fourier ((j : ℤ) - i) t) ν :=
      fun i j => (hcoord _ _).ofReal.mul_const _
    rw [hq]
    dsimp only
    rw [Complex.ofReal_div, ← integral_complex_ofReal, Complex.ofReal_natCast]
    congr 1
    simp_rw [h1]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h2 i j]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => h2 i j]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, integral_complex_ofReal, integral_coord_mul hν (i : ℤ) j]
  have hqcont : ∀ N, Continuous (q N) := by
    intro N
    have h1 : q N = fun t =>
        ((∑ i ∈ range N, ∑ j ∈ range N, (r (j - i) : ℂ) * fourier ((j : ℤ) - i) t) / N).re := by
      funext t
      rw [← hqc, Complex.ofReal_re]
    rw [h1]
    exact Complex.continuous_re.comp ((continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => continuous_const.mul (map_continuous _)).div_const _)
  set ρ : ℕ → Measure UnitAddCircle := fun N =>
    volume.withDensity fun t => ENNReal.ofReal (q (N + 1) t) with hρ
  have hρint : ∀ (N : ℕ) (f : UnitAddCircle → ℂ),
      ∫ t, f t ∂ρ N = ∫ t, (q (N + 1) t : ℂ) * f t := by
    intro N f
    rw [hρ]
    dsimp only
    rw [integral_withDensity_eq_integral_toReal_smul
      (hqcont _).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [ENNReal.toReal_ofReal (hq0 _ _), Complex.real_smul]
  have hfour : ∀ n : ℤ, ∫ t : UnitAddCircle, fourier n t = if n = 0 then 1 else 0 := by
    intro n
    split_ifs with h
    · subst h
      simp [measureReal_def]
    · have h1 := integral_add_right_eq_self (μ := volume) (fun t : UnitAddCircle => fourier n t)
        (((1 / 2 / n : ℝ)) : UnitAddCircle)
      have h2 : ∀ t : UnitAddCircle,
          fourier n (t + (((1 : ℝ) / 2 / n : ℝ) : UnitAddCircle)) = -fourier n t :=
        fun t => fourier_add_half_inv_index h one_pos t
      rw [integral_congr_ae (ae_of_all _ h2), integral_neg] at h1
      exact CharZero.neg_eq_self_iff.1 h1
  -- the Fourier coefficients of the approximants
  have hco : ∀ (N : ℕ) (n : ℤ), n.natAbs ≤ N + 1 →
      ∫ t, fourier n t ∂ρ N = (r (-n) : ℂ) * (((N + 1 - n.natAbs : ℕ) : ℂ) / (N + 1 : ℕ)) := by
    intro N n hn
    set M := N + 1 with hM
    have hint : ∀ i j : ℕ, Integrable (fun t : UnitAddCircle =>
        (r (j - i) : ℂ) * fourier ((j : ℤ) - i + n) t) := fun i j =>
      (integrable_fourier _).const_mul _
    have h1 : ∫ t, fourier n t ∂ρ N
        = (∑ i ∈ range M, ∑ j ∈ range M,
          ∫ t : UnitAddCircle, (r (j - i) : ℂ) * fourier ((j : ℤ) - i + n) t) / M := by
      rw [hρint]
      have h2 : ∀ t : UnitAddCircle, (q M t : ℂ) * fourier n t
          = (∑ i ∈ range M, ∑ j ∈ range M,
            (r (j - i) : ℂ) * fourier ((j : ℤ) - i + n) t) / M := by
        intro t
        rw [hqc, div_mul_eq_mul_div, sum_mul]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_assoc, ← fourier_add]
      rw [integral_congr_ae (ae_of_all _ h2), integral_div,
        integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
      congr 1
      exact sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hint i j
    have h3 : ∀ i j : ℕ, ∫ t : UnitAddCircle, (r (j - i) : ℂ) * fourier ((j : ℤ) - i + n) t
        = if (j : ℤ) = i - n then (r (-n) : ℂ) else 0 := by
      intro i j
      rw [integral_const_mul, hfour]
      have h4 : (j : ℤ) - i + n = 0 ↔ (j : ℤ) = i - n := by omega
      by_cases h5 : (j : ℤ) = i - n
      · have h6 : (j : ℤ) - i = -n := by omega
        rw [ite_eq_left (h4.2 h5), ite_eq_left h5, mul_one, h6]
      · rw [ite_eq_right (fun e => h5 (h4.1 e)), ite_eq_right h5, mul_zero]
    have h7 : ∀ i ∈ range M, ∑ j ∈ range M, (if (j : ℤ) = i - n then (r (-n) : ℂ) else 0)
        = if 0 ≤ (i : ℤ) - n ∧ (i : ℤ) - n < M then (r (-n) : ℂ) else 0 := by
      intro i _
      split_ifs with h
      · rw [sum_eq_single_of_mem ((i : ℤ) - n).toNat (mem_range.2 (by omega))]
        · rw [ite_eq_left (by omega)]
        · intro j _ hj
          rw [ite_eq_right (by omega)]
      · refine sum_eq_zero fun j hj => ?_
        rw [mem_range] at hj
        rw [ite_eq_right (by omega)]
    have h8 : ((range M).filter fun i : ℕ => 0 ≤ (i : ℤ) - n ∧ (i : ℤ) - n < M).card
        = M - n.natAbs := by
      have h9 : ((range M).filter fun i : ℕ => 0 ≤ (i : ℤ) - n ∧ (i : ℤ) - n < M)
          = Ico n.toNat (M - (-n).toNat) := by
        ext i
        simp only [mem_filter, mem_range, mem_Ico]
        omega
      rw [h9, Nat.card_Ico]
      omega
    rw [h1]
    simp_rw [h3]
    rw [sum_congr rfl h7, ← sum_filter, sum_const, h8, nsmul_eq_mul]
    ring
  have hprob : ∀ N, IsProbabilityMeasure (ρ N) := by
    intro N
    have : IsFiniteMeasure (ρ N) := by
      rw [hρ]
      exact isFiniteMeasure_withDensity_ofReal
        ((hqcont _).integrable_of_hasCompactSupport (.of_compactSpace _)).2
    have h1 := hco N 0 (by simp)
    simp only [fourier_zero, integral_const, Complex.real_smul, mul_one, neg_zero, hr0,
      Complex.ofReal_one, one_mul, Int.natAbs_zero, Nat.sub_zero] at h1
    rw [div_self (by exact_mod_cast Nat.succ_ne_zero N), Complex.ofReal_eq_one] at h1
    constructor
    rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h1
    exact h1
  let P : ℕ → ProbabilityMeasure UnitAddCircle := fun N => ⟨ρ N, hprob N⟩
  obtain ⟨Pinf, ψ, hψ, hlim⟩ := CompactSpace.tendsto_subseq P
  refine ⟨(Pinf : Measure UnitAddCircle), inferInstance, fun n => ?_⟩
  have h1 : Tendsto (fun k => ∫ t, fourier n t ∂ρ (ψ k)) atTop
      (𝓝 (∫ t, fourier n t ∂(Pinf : Measure UnitAddCircle))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hlim
      (BoundedContinuousFunction.mkOfCompact (fourier n))
  have h2 : Tendsto (fun k => ∫ t, fourier n t ∂ρ (ψ k)) atTop (𝓝 (r (-n) : ℂ)) := by
    have h3 : Tendsto (fun k => (r (-n) : ℂ)
        * (1 - (n.natAbs : ℂ) / ((ψ k + 1 : ℕ) : ℂ))) atTop (𝓝 ((r (-n) : ℂ) * (1 - 0))) := by
      refine tendsto_const_nhds.mul (tendsto_const_nhds.sub ?_)
      exact (tendsto_const_div_atTop_nhds_zero_nat (n.natAbs : ℂ)).comp
        ((tendsto_add_atTop_nat 1).comp hψ.tendsto_atTop)
    rw [sub_zero, mul_one] at h3
    refine h3.congr' ?_
    filter_upwards [hψ.tendsto_atTop.eventually_ge_atTop n.natAbs] with k hk
    have h4 : n.natAbs ≤ ψ k + 1 := by omega
    have h5 : ((ψ k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    rw [hco _ n h4, Nat.cast_sub h4, sub_div, div_self h5]
  have h5 : r (-n) = r n := by
    rw [hr]
    dsimp only
    have h6 := integral_coord_mul hν n 0
    rw [zero_sub] at h6
    rw [← h6]
    simp_rw [mul_comm]
  rw [tendsto_nhds_unique h1 h2, h5]

end Erdos177EntropyNecessity
