import Conjectures.ErdosStretchedExponentialFrequencies.Counts

/-!
# The variance on the full period

By orthogonality and eventual strict increase, the trigonometric sum over the indices `1, …, N` has
second moment `N / 2 + O(1)` on `[0, 1]`, also when finitely many frequencies repeat.
-/

open Finset Filter Topology MeasureTheory

namespace ErdosStretchedExponentialFrequencies

lemma integral_cos_int {M : ℤ} (hM : M ≠ 0) (c : ℝ) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * M * x + c) = 0 := by
  have hM' : 2 * Real.pi * (M : ℝ) ≠ 0 := by
    have : (M : ℝ) ≠ 0 := by exact_mod_cast hM
    positivity
  have h1 := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) Real.cos hM' c
  rw [h1, integral_cos, mul_one, mul_zero, zero_add,
    show 2 * Real.pi * (M : ℝ) + c = c + M * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi, sub_self, smul_zero]

lemma integral_cos_mul_cos {M M' : ℤ} (h1 : M + M' ≠ 0) (h2 : M - M' ≠ 0) (c c' : ℝ) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * M * x + c) * Real.cos (2 * Real.pi * M' * x + c') =
      0 := by
  have e : ∀ x : ℝ, Real.cos (2 * Real.pi * M * x + c) * Real.cos (2 * Real.pi * M' * x + c') =
      1 / 2 * Real.cos (2 * Real.pi * (M + M' : ℤ) * x + (c + c')) +
        1 / 2 * Real.cos (2 * Real.pi * (M - M' : ℤ) * x + (c - c')) := by
    intro x
    have e1 : 2 * Real.pi * ((M + M' : ℤ) : ℝ) * x + (c + c') =
        (2 * Real.pi * M * x + c) + (2 * Real.pi * M' * x + c') := by push_cast; ring
    have e2 : 2 * Real.pi * ((M - M' : ℤ) : ℝ) * x + (c - c') =
        (2 * Real.pi * M * x + c) - (2 * Real.pi * M' * x + c') := by push_cast; ring
    rw [e1, e2]
    generalize 2 * Real.pi * (M : ℝ) * x + c = u
    generalize 2 * Real.pi * (M' : ℝ) * x + c' = v
    rw [Real.cos_add, Real.cos_sub]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_int h1, integral_cos_int h2]
  simp

lemma integral_cos_sq {M : ℤ} (hM : M ≠ 0) (c : ℝ) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * M * x + c) ^ 2 = 1 / 2 := by
  have e : ∀ x : ℝ, Real.cos (2 * Real.pi * M * x + c) ^ 2 =
      1 / 2 + 1 / 2 * Real.cos (2 * Real.pi * (2 * M : ℤ) * x + 2 * c) := by
    intro x
    rw [Real.cos_sq, show 2 * Real.pi * ((2 * M : ℤ) : ℝ) * x + 2 * c =
      2 * (2 * Real.pi * M * x + c) by push_cast; ring]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_cos_int (by omega)]
  simp

variable {α c₀ : ℝ} {k₀ : ℕ} {m : ℕ → ℤ}

/-- From some index on, every frequency exceeds the absolute values of all earlier ones. -/
lemma TailGap.eventually_dominant (h : TailGap α c₀ k₀ m) :
    ∃ n₀ : ℕ, ∀ N, n₀ ≤ N → 0 < m (N + 1) ∧ ∀ i ∈ Icc 1 N, |m i| < m (N + 1) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ i < k₀, |m i| ≤ M := by
    refine ⟨∑ i ∈ range k₀, (m i).natAbs, fun i hi => ?_⟩
    rw [Int.abs_eq_natAbs]
    exact_mod_cast single_le_sum (f := fun i => (m i).natAbs) (fun _ _ => Nat.zero_le _)
      (mem_range.2 hi)
  refine ⟨k₀ + M, fun N hN => ⟨(h (N + 1) (by omega)).1, fun i hi => ?_⟩⟩
  have hiN := (mem_Icc.1 hi).2
  rcases lt_or_ge i k₀ with hik | hik
  · have h1 := h.strictMonoOn (show k₀ ≤ k₀ + M by omega) (show k₀ ≤ N + 1 by omega)
      (show k₀ + M < N + 1 by omega)
    have h2 := h.index_lt M
    have h3 := hM i hik
    omega
  · rw [abs_of_pos (h i hik).1]
    exact h.strictMonoOn hik (show k₀ ≤ N + 1 by omega) (by omega)

/-- The second moment of the sum over `1, …, N` is `N / 2 + O(1)`. -/
theorem full_second_moment (h : TailGap α c₀ k₀ m) (θ : ℕ → ℝ) :
    ∃ K : ℝ, ∀ N : ℕ, |(∫ x in (0 : ℝ)..1, trig m θ (Icc 1 N) x ^ 2) - N / 2| ≤ K := by
  obtain ⟨n₀, hn₀⟩ := h.eventually_dominant
  set V : ℕ → ℝ := fun N => ∫ x in (0 : ℝ)..1, trig m θ (Icc 1 N) x ^ 2
  have hstep : ∀ N, n₀ ≤ N → V (N + 1) = V N + 1 / 2 := by
    intro N hN
    obtain ⟨hpos, hdom⟩ := hn₀ N hN
    set c : ℝ → ℝ := fun x => Real.cos (2 * Real.pi * m (N + 1) * x + θ (N + 1)) with hc
    have hcc : Continuous c := by rw [hc]; fun_prop
    have hS := trig_continuous m θ (Icc 1 N)
    have e : ∀ x, trig m θ (Icc 1 (N + 1)) x ^ 2 =
        trig m θ (Icc 1 N) x ^ 2 + (2 * (trig m θ (Icc 1 N) x * c x) + c x ^ 2) := by
      intro x
      have : trig m θ (Icc 1 (N + 1)) x = trig m θ (Icc 1 N) x + c x :=
        sum_Icc_succ_top (by omega) _
      rw [this]; ring
    have hcross : ∫ x in (0 : ℝ)..1, trig m θ (Icc 1 N) x * c x = 0 := by
      simp only [trig, sum_mul]
      rw [intervalIntegral.integral_finsetSum fun i _ =>
        Continuous.intervalIntegrable (by fun_prop) _ _]
      refine sum_eq_zero fun i hi => ?_
      have h1 := abs_lt.1 (hdom i hi)
      exact integral_cos_mul_cos (by omega) (by omega) _ _
    simp only [V, e]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      hcross, integral_cos_sq hpos.ne']
    ring
  have hlarge : ∀ N, n₀ ≤ N → V N - N / 2 = V n₀ - n₀ / 2 := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => rfl
    | succ N hN ih => rw [hstep N hN]; push_cast; linarith
  have hle : ∀ N ≤ n₀, |V N - N / 2| ≤ ∑ i ∈ range (n₀ + 1), |V i - i / 2| := fun N hN =>
    single_le_sum (f := fun i : ℕ => |V i - i / 2|) (fun _ _ => abs_nonneg _)
      (mem_range.2 (by omega))
  refine ⟨∑ i ∈ range (n₀ + 1), |V i - i / 2|, fun N => ?_⟩
  rcases le_total N n₀ with hN | hN
  · exact hle N hN
  · change |V N - N / 2| ≤ _
    rw [hlarge N hN]
    exact hle n₀ le_rfl

end ErdosStretchedExponentialFrequencies
