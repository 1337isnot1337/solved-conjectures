import Conjectures.PeriodicDecompositionSemigroups.Examples

/-!
# Periodic decomposition for bounded one-parameter semigroups

This development proves the results of the written note
`results/periodic-decomposition-semigroups/PROOF.md`, which answers parts 1 and 2 of Problem 3.33
in the survey of B. Farkas and Sz. Gy. Révész, *The periodic decomposition problem*
(https://arxiv.org/abs/1312.3798).

* `Mean.lean`: averages along an ultrafilter and the algebra of the decomposition.
* `Scalar.lean`: `lemma_2`, scalar functions on the half-line.
* `Classes.lean`: `lemma_3`, the controlled decomposition over the commensurability classes.
* `Main.lean`: the parts of Theorem 1, and Remark 1 as `mem_iSup_ker_of_tendsto`.
* `Examples.lean`: `remark_2` and `remark_3`.

`theorem_1` below collects all the statements of Theorem 1. The scalars `𝕜` are the real or the
complex numbers.
-/

open Set
open scoped NNReal

namespace PeriodicDecompositionSemigroups

/-- **Theorem 1.** Let `E` be a real or complex Banach space. For a bounded `C_0`-semigroup and all
`t_1, ..., t_n ≥ 0`, and also for a bounded `C_0`-group and all real `t_1, ..., t_n`, the kernel of
the product of the operators `T (t j) - 1` is the sum of their kernels. If all `t j` are nonzero,
then the orbit `{T s x : s ≥ 0}` of every `x` in this kernel is relatively compact. -/
theorem theorem_1 {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] :
    (∀ T : ℝ≥0 → E →L[𝕜] E, IsBoundedC0Semigroup T → ∀ (n : ℕ) (t : Fin n → ℝ≥0),
      ((List.ofFn fun j => T (t j) - 1).prod).ker = ⨆ j, (T (t j) - 1).ker ∧
      ((∀ j, t j ≠ 0) → ∀ x ∈ ((List.ofFn fun j => T (t j) - 1).prod).ker,
        IsCompact (closure (range fun s => T s x)))) ∧
    (∀ T : ℝ → E →L[𝕜] E, IsBoundedC0Group T → ∀ (n : ℕ) (t : Fin n → ℝ),
      ((List.ofFn fun j => T (t j) - 1).prod).ker = ⨆ j, (T (t j) - 1).ker ∧
      ((∀ j, t j ≠ 0) → ∀ x ∈ ((List.ofFn fun j => T (t j) - 1).prod).ker,
        IsCompact (closure ((fun s => T s x) '' Ici (0 : ℝ))))) :=
  ⟨fun _ hT _ t => ⟨ker_prod_eq_iSup_ker hT t, fun ht _ hx => isCompact_closure_orbit hT t ht hx⟩,
    fun _ hT _ t =>
      ⟨group_ker_prod_eq_iSup_ker hT t, fun ht _ hx => group_isCompact_closure_orbit hT t ht hx⟩⟩

/-- The equality (1) in explicit form for semigroups: a vector is annihilated by the product
exactly if it is a sum of vectors `y j` with `T (t j) (y j) = y j`. -/
theorem prod_apply_eq_zero_iff_exists_sum {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {T : ℝ≥0 → E →L[𝕜] E} (hT : IsBoundedC0Semigroup T)
    {n : ℕ} (t : Fin n → ℝ≥0) (x : E) :
    (List.ofFn fun j => T (t j) - 1).prod x = 0 ↔
      ∃ y : Fin n → E, (∀ j, T (t j) (y j) = y j) ∧ x = ∑ j, y j := by
  have h1 : (List.ofFn fun j => T (t j) - 1).prod x = 0 ↔ x ∈ ⨆ j, (T (t j) - 1).ker := by
    rw [← ker_prod_eq_iSup_ker hT t]
    rfl
  rw [h1]
  constructor
  · intro hx
    obtain ⟨f, hf, hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hx
    refine ⟨f, fun j => sub_eq_zero.1 (hf j), ?_⟩
    rw [← hs, Finsupp.sum_fintype _ _ fun _ => rfl]
  · rintro ⟨y, hy, rfl⟩
    exact Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j (sub_eq_zero.2 (hy j))

/-- The operators of Remark 2 are not bounded in the parameter. -/
theorem shear_not_bounded : ¬ ∃ M : ℝ, ∀ t, ‖shear t‖ ≤ M := by
  rintro ⟨M, hM⟩
  obtain ⟨k, hk⟩ := exists_nat_gt M
  have h1 := (shear k).le_opNorm (0, 1)
  have h2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have h3 : ‖shear k (0, 1)‖ = max (k : ℝ) 1 := by simp [shear_apply, Prod.norm_def]
  rw [h2, h3, mul_one] at h1
  linarith [le_max_left (k : ℝ) 1, hM k]

/-- For groups the orbit over the whole line is relatively compact. -/
theorem group_isCompact_closure_range {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {T : ℝ → E →L[𝕜] E} (hT : IsBoundedC0Group T)
    {n : ℕ} (t : Fin n → ℝ) (ht : ∀ j, t j ≠ 0) {x : E}
    (hx : x ∈ ((List.ofFn fun j => T (t j) - 1).prod).ker) :
    IsCompact (closure (range fun s => T s x)) := by
  have hR : IsBoundedC0Group fun s => T (-s) :=
    { map_zero := by simpa using hT.map_zero
      map_add := fun s t => by rw [neg_add, hT.map_add]
      bounded := by
        obtain ⟨M, hM⟩ := hT.bounded
        exact ⟨M, fun s => hM (-s)⟩
      continuous_orbit := fun y => (hT.continuous_orbit y).comp continuous_neg }
  have h1 := group_isCompact_closure_orbit hT t ht hx
  have h2 := group_isCompact_closure_orbit hR (fun j => -t j) (fun j => neg_ne_zero.2 (ht j))
    (x := x) (by simpa only [neg_neg] using hx)
  have h3 : (range fun s => T s x) = (fun s => T s x) '' Ici (0 : ℝ) ∪
      (fun s => T (-s) x) '' Ici (0 : ℝ) := by
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      rcases le_total 0 s with h | h
      · exact Or.inl ⟨s, h, rfl⟩
      · exact Or.inr ⟨-s, neg_nonneg.2 h, by simp⟩
    · rintro (⟨s, -, rfl⟩ | ⟨s, -, rfl⟩)
      exacts [⟨s, rfl⟩, ⟨-s, rfl⟩]
  rw [h3, closure_union]
  exact h1.union h2

end PeriodicDecompositionSemigroups
