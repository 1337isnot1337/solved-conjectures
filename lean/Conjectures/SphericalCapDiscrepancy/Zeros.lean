import Conjectures.SphericalCapDiscrepancy.Monomials
import Conjectures.SphericalCapDiscrepancy.Phases
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Counting zeros

A polynomial dominated on a circle by one of its terms `m z^k` has `k` zeros inside.
The domination comes from the maximum modulus principle applied to the blocks of
high and of low powers.
-/

namespace SphericalCapDiscrepancy

open Real Polynomial Set MeasureTheory

variable {n : ℕ}

lemma circleIntegral_sum_inv (s : Multiset ℂ) {r : ℝ} (hr : 0 < r) (h : ∀ a ∈ s, ‖a‖ ≠ r) :
    CircleIntegrable (fun z => (s.map fun a => (z - a)⁻¹).sum) 0 r ∧
      (∮ z in C(0, r), (s.map fun a => (z - a)⁻¹).sum)
        = 2 * π * Complex.I * (s.filter fun a => ‖a‖ < r).card := by
  induction s using Multiset.induction with
  | empty => simp [circleIntegral]
  | cons a s ih =>
    obtain ⟨i, e⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have ha := h a (Multiset.mem_cons_self _ _)
    have ne : ∀ z ∈ Metric.sphere (0 : ℂ) r, z - a ≠ 0 := by
      intro z hz hza
      rw [sub_eq_zero.1 hza, mem_sphere_zero_iff_norm] at hz
      exact ha hz
    have ia : CircleIntegrable (fun z => (z - a)⁻¹) 0 r :=
      (ContinuousOn.inv₀ (by fun_prop) ne).circleIntegrable hr.le
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine ⟨ia.add i, ?_⟩
    rw [circleIntegral.integral_add ia i, e, Multiset.filter_cons]
    rcases lt_or_gt_of_ne ha with h' | h'
    · rw [circleIntegral.integral_sub_inv_of_mem_ball (by rwa [mem_ball_zero_iff]), ite_eq_left h',
        Multiset.card_add, Multiset.card_singleton]
      push_cast
      ring
    · have zero : (∮ z in C(0, r), (z - a)⁻¹) = 0 := by
        have ne' : ∀ z ∈ Metric.closedBall (0 : ℂ) r, z - a ≠ 0 := by
          intro z hz hza
          rw [sub_eq_zero.1 hza, mem_closedBall_zero_iff] at hz
          exact absurd h' (not_lt.2 hz)
        refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le
          countable_empty (ContinuousOn.inv₀ (by fun_prop) ne') fun z hz => ?_
        exact (differentiableAt_id.sub_const a).inv
          (ne' z (Metric.ball_subset_closedBall hz.1))
      rw [zero, ite_eq_right (not_lt.2 h'.le), zero_add, zero_add]

/-- A polynomial close to `m z^k` on a circle has `k` roots inside. -/
lemma card_roots_of_dominant (Z : ℂ[X]) (m : ℂ) (k : ℕ) {r : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖Z.eval z - m * z ^ k‖ < ‖m‖ * r ^ k) :
    (Z.roots.filter fun a => ‖a‖ < r).card = k := by
  have rmem : (r : ℂ) ∈ Metric.sphere (0 : ℂ) r := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have m0 : m ≠ 0 := by
    intro hm
    have := h r rmem
    rw [hm] at this
    simp only [zero_mul, sub_zero, norm_zero] at this
    exact absurd this (not_lt.2 (norm_nonneg _))
  have z0 : ∀ z ∈ Metric.sphere (0 : ℂ) r, z ≠ 0 := by
    intro z hz e
    rw [mem_sphere_zero_iff_norm, e, norm_zero] at hz
    exact hr.ne hz
  have Zne : ∀ z ∈ Metric.sphere (0 : ℂ) r, Z.eval z ≠ 0 := by
    intro z hz e
    have a := h z hz
    rw [e, zero_sub, norm_neg, norm_mul, norm_pow, mem_sphere_zero_iff_norm.1 hz] at a
    exact lt_irrefl _ a
  have slit : ∀ z ∈ Metric.sphere (0 : ℂ) r, Z.eval z / (m * z ^ k) ∈ Complex.slitPlane := by
    intro z hz
    have d : m * z ^ k ≠ 0 := mul_ne_zero m0 (pow_ne_zero _ (z0 z hz))
    have a : ‖Z.eval z / (m * z ^ k) - 1‖ < 1 := by
      rw [div_sub_one d, norm_div, div_lt_one (norm_pos_iff.2 d), norm_mul, norm_pow,
        mem_sphere_zero_iff_norm.1 hz]
      exact h z hz
    have b := Complex.mem_slitPlane_of_norm_lt_one a
    rwa [add_sub_cancel] at b
  have roots : ∀ a ∈ Z.roots, ‖a‖ ≠ r := by
    intro a ha e
    exact Zne a (mem_sphere_zero_iff_norm.2 e) (isRoot_of_mem_roots ha)
  obtain ⟨i, e⟩ := circleIntegral_sum_inv Z.roots hr roots
  have zero : (∮ z in C(0, r), ((Z.roots.map fun a => (z - a)⁻¹).sum - (k : ℂ) * (z - 0)⁻¹))
      = 0 := by
    refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt hr.le
      (f := fun z => Complex.log (Z.eval z / (m * z ^ k))) fun z hz => ?_
    have d : m * z ^ k ≠ 0 := mul_ne_zero m0 (pow_ne_zero _ (z0 z hz))
    have q : HasDerivAt (fun z => Z.eval z / (m * z ^ k))
        ((Z.derivative.eval z * (m * z ^ k) - Z.eval z * (m * (k * z ^ (k - 1))))
          / (m * z ^ k) ^ 2) z :=
      (Z.hasDerivAt z).div ((hasDerivAt_pow k z).const_mul m) d
    have l := q.clog (slit z hz)
    refine (l.congr_deriv ?_).hasDerivWithinAt
    have s := (IsAlgClosed.splits Z).eval_derivative_div_eval_of_ne_zero (Zne z hz)
    simp only [one_div] at s
    rw [← s, sub_zero]
    have zz := z0 z hz
    have Zz := Zne z hz
    rcases k with _ | k
    · simp only [CharP.cast_eq_zero, zero_mul, mul_zero, sub_zero, pow_zero, mul_one]
      field_simp
    · rw [Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
  have ik : CircleIntegrable (fun z : ℂ => (k : ℂ) * (z - 0)⁻¹) 0 r :=
    (ContinuousOn.const_smul (ContinuousOn.inv₀ (by fun_prop) fun z hz => by
      simpa using z0 z hz) (k : ℂ)).circleIntegrable hr.le
  rw [circleIntegral.integral_sub i ik, e, circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_center_inv 0 hr.ne', sub_eq_zero, mul_comm (k : ℂ)] at zero
  have := mul_left_cancel₀ Complex.two_pi_I_ne_zero zero
  exact_mod_cast this

/-! ### Blocks of high and of low powers -/

/-- Maximum modulus for a block of powers at least `k`. -/
lemma norm_ws_le_of_low {L : ℂ[X]} (hdeg : L.natDegree ≤ n) {k : ℕ} (hk : 0 < k) (hkn : k < n)
    (low : ∀ j < k, L.coeff j = 0) {B : ℝ} (hB : ∀ φ, ‖ws n L (k / n) φ‖ ≤ B)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (htk : t ≤ k / n) (φ : ℝ) :
    ‖ws n L t φ‖ ≤ B * em n k t := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (hk.trans hkn)
  set t0 : ℝ := k / n with ht0
  have t00 : 0 < t0 := div_pos (by exact_mod_cast hk) hn'
  have t01 : t0 < 1 := by
    rw [ht0, div_lt_one hn']; exact_mod_cast hkn
  obtain ⟨L', hL⟩ := X_pow_dvd_iff.2 low
  set r : ℝ → ℝ := fun s => √s / √(1 - s) with hr
  have pos : ∀ s : ℝ, 0 < s → s < 1 → 0 < r s ∧ 0 < √(1 - s) := fun s a b =>
    ⟨div_pos (sqrt_pos.2 a) (sqrt_pos.2 (by linarith)), sqrt_pos.2 (by linarith)⟩
  obtain ⟨r00, s00⟩ := pos t0 t00 t01
  obtain ⟨r10, s10⟩ := pos t ht.1 ht.2
  have r10le : r t ≤ r t0 :=
    div_le_div₀ (sqrt_nonneg _) (sqrt_le_sqrt htk) s00 (sqrt_le_sqrt (by linarith))
  have val : ∀ s : ℝ, 0 < s → s < 1 → ∀ ψ : ℝ, ‖ws n L s ψ‖
      = (√(1 - s) ^ n * r s ^ k) * ‖L'.eval ((r s : ℂ) * Complex.exp (ψ * Complex.I))‖ := by
    intro s a b ψ
    obtain ⟨rs, ss⟩ := pos s a b
    have e := ws_eq_eval hdeg b ψ
    change ws n L s ψ = (√(1 - s) : ℂ) ^ n * L.eval ((r s : ℂ) * Complex.exp (ψ * Complex.I)) at e
    rw [e, hL, eval_mul, eval_pow, eval_X, norm_mul, norm_mul, norm_pow, norm_pow, norm_mul,
      Complex.norm_real, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg ss.le, Real.norm_of_nonneg rs.le]
    ring
  set c := √(1 - t0) ^ n * r t0 ^ k with hc
  have c0 : 0 < c := mul_pos (pow_pos s00 _) (pow_pos r00 _)
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have bound : ‖L'.eval ((r t : ℂ) * Complex.exp (φ * Complex.I))‖ ≤ B / c := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := Metric.ball (0 : ℂ) (r t0)) (f := fun z => L'.eval z) Metric.isBounded_ball
      (L'.differentiable.diffContOnCl) (fun z hz => ?_) ?_
    · rw [frontier_ball _ r00.ne', mem_sphere_zero_iff_norm] at hz
      have ez : (r t0 : ℂ) * Complex.exp (z.arg * Complex.I) = z := by
        rw [← hz, Complex.norm_mul_exp_arg_mul_I]
      have a := hB z.arg
      rw [val t0 t00 t01, ez] at a
      rwa [le_div_iff₀ c0, mul_comm]
    · rw [closure_ball _ r00.ne', mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg r10.le]
      exact r10le
  have form : ∀ s : ℝ, 0 < s → s < 1 → √(1 - s) ^ n * r s ^ k = √s ^ k * √(1 - s) ^ (n - k) := by
    intro s a b
    obtain ⟨-, ss⟩ := pos s a b
    have e : √(1 - s) ^ n = √(1 - s) ^ (n - k) * √(1 - s) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkn.le]
    simp only [hr, div_pow, e]
    have := (pow_pos ss k).ne'
    field_simp
  have cN : c = Nk n k := by
    rw [hc, form t0 t00 t01]
    rfl
  rw [val t ht.1 ht.2, form t ht.1 ht.2]
  refine (mul_le_mul_of_nonneg_left bound (by positivity)).trans_eq ?_
  rw [cN, em]
  ring

/-- The polynomial with coefficients read backwards. -/
noncomputable def rev (n : ℕ) (L : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.range (n + 1), monomial (n - j) (L.coeff j)

lemma coeff_rev (L : ℂ[X]) {k : ℕ} (hk : k ≤ n) : (rev n L).coeff k = L.coeff (n - k) := by
  unfold rev
  rw [finsetSum_coeff, Finset.sum_eq_single (n - k)]
  · rw [coeff_monomial, ite_eq_left (by omega)]
  · intro j hj hne
    rw [Finset.mem_range] at hj
    rw [coeff_monomial, ite_eq_right (by omega)]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

lemma natDegree_rev_le (L : ℂ[X]) : (rev n L).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    (natDegree_monomial_le _).trans (Nat.sub_le _ _)

lemma norm_ws_rev (L : ℂ[X]) (t φ : ℝ) : ‖ws n (rev n L) (1 - t) (-φ)‖ = ‖ws n L t φ‖ := by
  have e : ws n (rev n L) (1 - t) (-φ)
      = Complex.exp (-φ * Complex.I) ^ n * ws n L t φ := by
    unfold ws
    rw [Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
    have e1 : n + 1 - 1 - k = n - k := by omega
    have e2 : n - (n - k) = k := by omega
    have e3 : Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) ^ (n - k)
        = Complex.exp (-φ * Complex.I) ^ n * Complex.exp (φ * Complex.I) ^ k := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
        Nat.cast_sub hk']
      push_cast
      ring_nf
    rw [e1, coeff_rev L (Nat.sub_le _ _), e2, e3, sub_sub_cancel]
    ring
  rw [e, norm_mul, norm_pow, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]

/-- Maximum modulus for a block of powers at most `k`. -/
lemma norm_ws_le_of_high {L : ℂ[X]} {k : ℕ} (hk : 0 < k) (hkn : k < n)
    (high : ∀ j, k < j → L.coeff j = 0) (_hdeg : L.natDegree ≤ n) {B : ℝ}
    (hB : ∀ φ, ‖ws n L (k / n) φ‖ ≤ B)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (htk : (k : ℝ) / n ≤ t) (φ : ℝ) :
    ‖ws n L t φ‖ ≤ B * em n k t := by
  have hn' : (n : ℝ) ≠ 0 := by
    have : 0 < n := hk.trans hkn
    positivity
  have e : ((n - k : ℕ) : ℝ) / n = 1 - k / n := by
    rw [Nat.cast_sub hkn.le]
    field_simp
  have h := norm_ws_le_of_low (L := rev n L) (natDegree_rev_le L) (k := n - k) (by omega)
    (by omega) (fun j hj => by
      rw [coeff_rev L (by omega)]
      exact high _ (by omega)) (B := B) (fun ψ => by
      have a := norm_ws_rev (n := n) L (k / n) (-ψ)
      rw [neg_neg] at a
      rw [e, a]
      exact hB _) (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    (by rw [e]; linarith) (-φ)
  rwa [norm_ws_rev, em_symm hkn.le] at h

end SphericalCapDiscrepancy
