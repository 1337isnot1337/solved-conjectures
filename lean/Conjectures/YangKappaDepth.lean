import Conjectures.YangKappaDepth.Literal

/-!
# A counterexample to Yang's depth conjecture

S. C. Yang, *An upper bound for Erdős reciprocal sum of the sum-free sequence*, Sci. Sin. Math.
45 (2015), 213-232, Conjecture 5.1, asserts that in each of the families `κ₁`, `κ₂₁` and `κ₂₂`
a non-enlargeable sequence has infinite depth.  This module proves that the assertion fails for
`κ₂₂`, and hence that the joint conjecture fails.  It says nothing about `κ₁` or `κ₂₁` alone.

* `kappa22_counterexample` : the explicit sequence `A` is admissible, has depth 82, exceeds the
  greedy reciprocal sum by more than `10⁻⁶`, and none of its positive iterates improves it.
* `not_yangConjecture` : the negation of Conjecture 5.1.
* `literal_reading` : the corresponding facts when the printed equation (2.7), whose right side
  uses the greedy `κ₂₁` sequence, is taken literally.

The definitions are in `YangKappaDepth.Basic`.
-/

namespace YangKappaDepth

/-- The counterexample in the class `κ₂₂`, with the self-recursive greedy sequence. -/
theorem kappa22_counterexample :
    IsKappa kappa22 A ∧ depth (greedy kappa22) A = 82 ∧
    Summable (fun n : ℕ => (greedy kappa22 (n + 1) : ℝ)⁻¹) ∧
    Summable (fun n : ℕ => (A (n + 1) : ℝ)⁻¹) ∧
    rhoReal (greedy kappa22) + 1e-6 < rhoReal A ∧
    (∀ m, 1 ≤ m → IsKappa kappa22 ((T kappa22 (greedy kappa22))^[m] A) ∧
      (∀ n, greedy kappa22 n ≤ (T kappa22 (greedy kappa22))^[m] A n) ∧
      Summable (fun n : ℕ => ((T kappa22 (greedy kappa22))^[m] A (n + 1) : ℝ)⁻¹) ∧
      rhoReal ((T kappa22 (greedy kappa22))^[m] A) ≤ rhoReal (greedy kappa22)) ∧
    (∃ M, ∀ m, M ≤ m → (T kappa22 (greedy kappa22))^[m] A = greedy kappa22) ∧
    NonEnlargeable kappa22 A := by
  refine ⟨A_isKappa, A_depth, summable_shift W_summable, summable_shift A_summable,
    rhoReal_gain, fun m hm => ?_, ⟨113000 + 1, fun m hm => ?_⟩, ?_⟩
  · have h := iterate_A_above hm
    exact ⟨h.isKappa, h.ge, summable_shift h.summable, h.rhoReal_le⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_right_comm]
    exact iterate_A_final (Nat.le_add_right _ _)
  · rintro ⟨i, hi, hlt⟩
    exact absurd (hlt.trans_le (iterate_A_above hi).rho_le) rho_gain.not_gt

/-- The `κ₂₂` part of Conjecture 5.1 is false. -/
theorem not_depthConjecture_kappa22 : ¬ DepthConjecture kappa22 := by
  intro h
  have h1 := h A A_isKappa kappa22_counterexample.2.2.2.2.2.2.2
  rw [kappa22_counterexample.2.1] at h1
  exact absurd h1 (by decide)

/-- Yang's Conjecture 5.1, stated jointly for the three families, is false. -/
theorem not_yangConjecture : ¬ YangConjecture := fun h => not_depthConjecture_kappa22 h.2.2

/-- The greedy `κ₂₂` sequence is admissible but does not maximize the reciprocal sum. -/
theorem greedy_not_maximal : IsKappa kappa22 (greedy kappa22) ∧
    ∃ a, IsKappa kappa22 a ∧ rho (greedy kappa22) < rho a :=
  ⟨W_isKappa, A, A_isKappa, rho_gain⟩

/-- The counterexample is not sum-free: its sixth term is the sum of the fourth and fifth. -/
theorem A_six : A 6 = A 4 + A 5 := by
  rw [A_before (by norm_num), A_before (by norm_num), A_before (by norm_num),
    W_base (by norm_num) (by norm_num), W_base (by norm_num) (by norm_num),
    W_base (by norm_num) (by norm_num)]
  norm_num

/-- The literal reading of equation (2.7).  The reference sequence is now
`fromLines kappa22 (greedy kappa21)`.  Relative to it `A` has depth 26, one step of the operation
leaves the class `κ₂₂`, and every positive formal iterate loses at least `10⁻⁴`. -/
theorem literal_reading :
    depth (fromLines kappa22 (greedy kappa21)) A = 26 ∧
    ¬ IsKappa kappa22 (T kappa22 (fromLines kappa22 (greedy kappa21)) A) ∧
    Summable (fun n : ℕ => (fromLines kappa22 (greedy kappa21) (n + 1) : ℝ)⁻¹) ∧
    rhoReal (fromLines kappa22 (greedy kappa21)) + 1e-4 ≤ rhoReal A ∧
    ∀ m, 1 ≤ m →
      (∀ n, 1 ≤ n → 0 < (T kappa22 (fromLines kappa22 (greedy kappa21)))^[m] A n) ∧
      Summable (fun n : ℕ =>
        ((T kappa22 (fromLines kappa22 (greedy kappa21)))^[m] A (n + 1) : ℝ)⁻¹) ∧
      rhoReal ((T kappa22 (fromLines kappa22 (greedy kappa21)))^[m] A) + 1e-4 ≤ rhoReal A :=
  ⟨A_depth_V, T_V_A_not_isKappa, summable_shift V_summable, rhoReal_V, fun _ hm =>
    ⟨fun _ => (iterate_prefixed hm).pos, (iterate_prefixed hm).bound⟩⟩

/-- Under the printed form of (2.7) as well, no positive formal iterate improves `A`. -/
theorem literal_not_enlargeable :
    ¬ ∃ i, 1 ≤ i ∧ rho A < rho ((T kappa22 (fromLines kappa22 (greedy kappa21)))^[i] A) := by
  rintro ⟨i, hi, hlt⟩
  obtain ⟨hpos, hs, hle⟩ := literal_reading.2.2.2.2 i hi
  rw [rho_eq_ofReal A_isKappa.pos (summable_shift A_summable), rho_eq_ofReal hpos hs] at hlt
  refine absurd hlt (not_lt.2 (ENNReal.ofReal_le_ofReal ?_))
  linarith

/-- The `κ₂₂` part of Conjecture 5.1 also fails when depth and the operation are taken relative
to the printed form of (2.7), with the operation iterated formally. -/
theorem not_depthConjecture_literal :
    ¬ ∀ a, IsKappa kappa22 a →
      (¬ ∃ i, 1 ≤ i ∧ rho a < rho ((T kappa22 (fromLines kappa22 (greedy kappa21)))^[i] a)) →
      depth (fromLines kappa22 (greedy kappa21)) a = ⊤ := by
  intro h
  have h1 := h A A_isKappa literal_not_enlargeable
  rw [literal_reading.1] at h1
  exact absurd h1 (by decide)

end YangKappaDepth
