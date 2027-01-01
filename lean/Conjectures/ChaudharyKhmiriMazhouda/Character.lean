import Conjectures.ChaudharyKhmiriMazhouda.EulerMaclaurin
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The primitive odd character modulo three and its L-function

The character `chi` is the one of section 1 of the written proof. Its continued L-function is the
sum of the paired series `∑ ((3k+1)^(-s) - (3k+2)^(-s))` for `Re s > 0`. Euler–Maclaurin summation
then gives the finite expression (8) with the error (9).
-/

namespace ChaudharyKhmiriMazhouda

open Complex Filter Topology DirichletCharacter ComplexConjugate

/-- The primitive odd character modulo three. -/
def chi : DirichletCharacter ℂ 3 where
  toFun a := if a = 0 then 0 else if a = 1 then 1 else -1
  map_one' := by rw [ite_eq_right (by decide), ite_eq_left rfl]
  map_mul' a b := by
    have h : ∀ a b : ZMod 3, (if a * b = 0 then (0 : ℤ) else if a * b = 1 then 1 else -1) =
        (if a = 0 then 0 else if a = 1 then 1 else -1) *
          (if b = 0 then 0 else if b = 1 then 1 else -1) := by decide
    have h2 := congrArg (Int.cast : ℤ → ℂ) (h a b)
    push_cast at h2
    exact h2
  map_nonunit' a ha := by
    have h : ∀ a : ZMod 3, ¬IsUnit a → a = 0 := by decide
    exact ite_eq_left (h a ha)

lemma chi_apply (a : ZMod 3) : chi a = if a = 0 then 0 else if a = 1 then 1 else -1 := rfl
lemma chi_zero : chi 0 = 0 := by simp [chi_apply]
lemma chi_one : chi 1 = 1 := map_one chi
lemma chi_two : chi 2 = -1 := by
  rw [chi_apply, ite_eq_right (by decide), ite_eq_right (by decide)]

/-- The displayed definition of the character on the integers. -/
theorem chi_natCast (n : ℕ) :
    chi (n : ZMod 3) = if 3 ∣ n then 0 else if n % 3 = 1 then 1 else -1 := by
  have h0 : ((n : ZMod 3) = 0) ↔ 3 ∣ n := ZMod.natCast_eq_zero_iff n 3
  have : ((n : ZMod 3) = 1) ↔ n % 3 = 1 := by
    rw [show (1 : ZMod 3) = ((1 : ℕ) : ZMod 3) by simp, ZMod.natCast_eq_natCast_iff']
  simp only [chi_apply, h0, this]

lemma chi_ne_one : chi ≠ 1 := by
  intro h
  have h1 := chi_two
  have h2 : IsUnit (2 : ZMod 3) := by decide
  rw [h, MulChar.one_apply h2] at h1
  norm_num at h1

theorem chi_odd : chi.Odd := by
  change chi (-1) = -1
  rw [show (-1 : ZMod 3) = 2 by decide, chi_two]

theorem chi_primitive : chi.IsPrimitive := by
  rw [isPrimitive_def]
  rcases (Nat.dvd_prime Nat.prime_three).1 (conductor_dvd_level chi) with h | h
  · exact absurd (eq_one_iff_conductor_eq_one.2 h) chi_ne_one
  · exact h

lemma chi_sq : chi * chi = 1 := by
  ext a
  rw [MulChar.mul_apply, MulChar.one_apply a.isUnit]
  have h : ∀ a : (ZMod 3)ˣ, (a : ZMod 3) ≠ 0 := by decide
  rw [chi_apply, ite_eq_right (h a)]
  split_ifs <;> norm_num

lemma chi_inv : chi⁻¹ = chi := inv_eq_of_mul_eq_one_left chi_sq

/-- The L-function. -/
noncomputable abbrev Lchi : ℂ → ℂ := LFunction chi

theorem differentiable_Lchi : Differentiable ℂ Lchi := differentiable_LFunction chi_ne_one

/-- A term of the paired series. -/
noncomputable def pairTerm (k : ℕ) (s : ℂ) : ℂ :=
  ((3 * (k : ℝ) + 1 : ℝ) : ℂ) ^ (-s) - ((3 * (k : ℝ) + 2 : ℝ) : ℂ) ^ (-s)

lemma pairTerm_bound {s : ℂ} (hs : 0 ≤ s.re) (k : ℕ) :
    ‖pairTerm k s‖ ≤ ‖s‖ * (3 * (k : ℝ) + 1) ^ (-s.re - 1) := by
  have := pow_diff (c := 3 * (k : ℝ) + 1) (by positivity) (z := s) (by linarith)
  rwa [show 3 * (k : ℝ) + 1 + 1 = 3 * k + 2 by ring] at this

lemma summable_pair {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℕ => (3 * (k : ℝ) + 1) ^ (-δ - 1)) := by
  have h1 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-δ - 1)) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))
  refine h1.of_nonneg_of_le (fun k => by positivity) fun k => ?_
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
  push_cast
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

lemma summable_pairTerm {s : ℂ} (hs : 0 < s.re) : Summable (fun k => pairTerm k s) :=
  Summable.of_norm_bounded ((summable_pair hs).mul_left ‖s‖) fun k => pairTerm_bound hs.le k

lemma tsum_pair_of_one_lt {s : ℂ} (hs : 1 < s.re) : ∑' k, pairTerm k s = Lchi s := by
  have h1 := (LSeriesSummable_of_one_lt_re chi hs).hasSum.tendsto_sum_nat
  have h2 : Lchi s = ∑' n, LSeries.term (fun n => chi n) s n := LFunction_eq_LSeries chi hs
  rw [← h2] at h1
  have h3 := h1.comp (tendsto_id.const_mul_atTop' (show 0 < 3 by norm_num))
  have h4 : ∀ N : ℕ, ∑ n ∈ Finset.range (3 * N), LSeries.term (fun n => chi n) s n =
      ∑ k ∈ Finset.range N, pairTerm k s := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 3 * (N + 1) = 3 * N + 1 + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have e0 : chi ((3 * N : ℕ) : ZMod 3) = 0 := by rw [chi_natCast, ite_eq_left (by omega)]
      have e1 : chi ((3 * N + 1 : ℕ) : ZMod 3) = 1 := by
        rw [chi_natCast, ite_eq_right (by omega), ite_eq_left (by omega)]
      have e2 : chi ((3 * N + 1 + 1 : ℕ) : ZMod 3) = -1 := by
        rw [chi_natCast, ite_eq_right (by omega), ite_eq_right (by omega)]
      have t0 : LSeries.term (fun n => chi n) s (3 * N) = 0 := by
        rw [LSeries.term_def]; split_ifs
        · rfl
        · rw [e0, zero_div]
      rw [t0, LSeries.term_of_ne_zero (by omega), LSeries.term_of_ne_zero (by omega), e1, e2,
        pairTerm, cpow_neg, cpow_neg]
      push_cast
      ring
  refine tendsto_nhds_unique (summable_pairTerm (by linarith)).hasSum.tendsto_sum_nat ?_
  refine h3.congr fun N => ?_
  simpa using h4 N

lemma isOpen_right : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re

lemma differentiableOn_pair :
    DifferentiableOn ℂ (fun s => ∑' k, pairTerm k s) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  set U : Set ℂ := {z | s.re / 2 < z.re} ∩ Metric.ball 0 (‖s‖ + 1)
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter Metric.isOpen_ball
  have hsU : s ∈ U := ⟨show s.re / 2 < s.re by linarith, by simp⟩
  have h : DifferentiableOn ℂ (fun s => ∑' k, pairTerm k s) U := by
    refine differentiableOn_tsum_of_summable_norm
      ((summable_pair (half_pos hs')).mul_left (‖s‖ + 1)) (fun k => ?_) hU fun k z hz => ?_
    · have h1 : ((3 * (k : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by
        have : 0 < 3 * (k : ℝ) + 1 := by positivity
        exact_mod_cast this.ne'
      have h2 : ((3 * (k : ℝ) + 2 : ℝ) : ℂ) ≠ 0 := by
        have : 0 < 3 * (k : ℝ) + 2 := by positivity
        exact_mod_cast this.ne'
      have : Differentiable ℂ (pairTerm k) := by
        unfold pairTerm
        exact (differentiable_id.neg.const_cpow (Or.inl h1)).sub
          (differentiable_id.neg.const_cpow (Or.inl h2))
      exact this.differentiableOn
    · have hz1 : s.re / 2 < z.re := hz.1
      have hz2 : ‖z‖ < ‖s‖ + 1 := by simpa using hz.2
      refine (pairTerm_bound (by linarith) k).trans ?_
      have h1 : (1 : ℝ) ≤ 3 * k + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      gcongr
  exact (h.differentiableAt (hU.mem_nhds hsU)).differentiableWithinAt

/-- The continued L-function as the paired series. -/
theorem hasSum_pair {s : ℂ} (hs : 0 < s.re) : HasSum (fun k => pairTerm k s) (Lchi s) := by
  have h1 : AnalyticOnNhd ℂ (fun s => ∑' k, pairTerm k s) {s : ℂ | 0 < s.re} :=
    differentiableOn_pair.analyticOnNhd isOpen_right
  have h2 : AnalyticOnNhd ℂ Lchi {s : ℂ | 0 < s.re} :=
    differentiable_Lchi.differentiableOn.analyticOnNhd isOpen_right
  have h3 : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have h4 : (fun s => ∑' k, pairTerm k s) =ᶠ[𝓝 2] Lchi := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    exact tsum_pair_of_one_lt hz
  have h5 := h1.eqOn_of_preconnected_of_eventuallyEq h2 h3
    (show (0 : ℝ) < (2 : ℂ).re by norm_num) h4
  have h6 : ∑' k, pairTerm k s = Lchi s := h5 hs
  rw [← h6]; exact (summable_pairTerm hs).hasSum

/-- Linear growth of the L-function to the right of `Re s = 1/2`. -/
lemma exists_Lchi_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → ‖Lchi s‖ ≤ C * ‖s‖ := by
  refine ⟨∑' k : ℕ, (3 * (k : ℝ) + 1) ^ (-(1 / 2 : ℝ) - 1),
    tsum_nonneg fun k => by positivity, fun s hs => ?_⟩
  have h1 := (summable_pair (show (0 : ℝ) < 1 / 2 by norm_num)).mul_left ‖s‖
  rw [← (hasSum_pair (by linarith : 0 < s.re)).tsum_eq, mul_comm, ← tsum_mul_left]
  refine tsum_of_norm_bounded h1.hasSum fun k => (pairTerm_bound (by linarith) k).trans ?_
  have h2 : (1 : ℝ) ≤ 3 * k + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  gcongr

/-- The finite Euler–Maclaurin expression with `M` pairs. -/
noncomputable def emSum (M : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.range M, pairTerm k s +
    (tailTerm (3 * (M : ℝ) + 1) s - tailTerm (3 * (M : ℝ) + 2) s)

/-- The error of the Euler–Maclaurin expression, in the whole half plane `Re s > 0`. -/
theorem norm_Lchi_sub_emSum (M : ℕ) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖Lchi s - emSum M s‖ ≤
      tailBound (3 * (M : ℝ) + 1) s + tailBound (3 * (M : ℝ) + 2) s := by
  set a : ℝ := 3 * (M : ℝ) + 1 with ha
  have hb : 3 * (M : ℝ) + 2 = a + 1 := by rw [ha]; ring
  rw [emSum, ← ha, hb]
  have hpos : 0 < a := by positivity
  have h1 := (hasSum_pair hs).tendsto_sum_nat.comp (tendsto_add_atTop_nat M)
  have hlin : Tendsto (fun n : ℕ => a + 3 * (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have h2 := (tendsto_tail_diff hs).comp hlin
  have h3 := ((h1.add h2).sub_const
    (∑ k ∈ Finset.range M, pairTerm k s + (tailTerm a s - tailTerm (a + 1) s))).norm
  rw [add_zero] at h3
  refine le_of_tendsto h3 (Eventually.of_forall fun n => ?_)
  have h4 := many_steps hpos (by linarith : -3 < s.re) hs1 n
  have h5 := many_steps (by positivity : 0 < a + 1) (by linarith : -3 < s.re) hs1 n
  have h6 : ∑ k ∈ Finset.range (n + M), pairTerm k s = ∑ k ∈ Finset.range M, pairTerm k s +
      (∑ j ∈ Finset.range n, ((a + 3 * j : ℝ) : ℂ) ^ (-s) -
        ∑ j ∈ Finset.range n, ((a + 1 + 3 * j : ℝ) : ℂ) ^ (-s)) := by
    rw [add_comm n M, Finset.sum_range_add, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pairTerm, ha]; push_cast
    congr 2 <;> ring_nf
  simp only [Function.comp]
  rw [h6, show a + 3 * (n : ℝ) + 1 = a + 1 + 3 * n by ring]
  refine le_trans (le_of_eq ?_) (norm_sub_le_of_le h4 h5)
  congr 1; ring

end ChaudharyKhmiriMazhouda
