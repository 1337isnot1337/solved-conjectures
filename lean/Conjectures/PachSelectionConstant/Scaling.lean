import Conjectures.PachSelectionConstant.Cyclic
import Mathlib.Algebra.Order.Chebyshev

/-!
# Diagonal scaling

`exists_diagonal_scaling` is Remark 2 of the written proof: if `det (1 - V diag θ) ≠ 0` on the open
unit polydisc, then a positive diagonal similarity makes all entries of `V` at most `2` in absolute
value.  `norm_scaled_le` is the resulting bound `2 L` for the Euclidean operator norm.
-/

namespace PachSelectionConstant

open Matrix Finset

theorem noKernel_of_det {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Matrix ι ι ℂ}
    (h : ∀ θ : ι → ℂ, (∀ i, ‖θ i‖ < 1) → (1 - V * diagonal θ).det ≠ 0) : NoKernel V := by
  intro θ hθ x hx
  by_contra hx0
  refine h θ hθ (exists_mulVec_eq_zero_iff.1 ⟨x, hx0, ?_⟩)
  rw [sub_mulVec, one_mulVec, sub_eq_zero]
  funext i
  rw [hx i]
  simp only [mulVec, dotProduct, mul_diagonal]

theorem NoKernel.submatrix {ι κ : Type*} [Fintype ι] [Fintype κ] {V : Matrix ι ι ℂ}
    (h : NoKernel V) {f : κ → ι} (hf : Function.Injective f) : NoKernel (V.submatrix f f) := by
  classical
  intro θ hθ x hx
  let θ' : ι → ℂ := Function.extend f θ 0
  let y : ι → ℂ := fun i => ∑ j, V i (f j) * θ j * x j
  have hy : ∀ j, y (f j) = x j := fun j => (hx j).symm
  have h1 := h θ' (fun i => by
    by_cases hi : ∃ j, f j = i
    · obtain ⟨j, rfl⟩ := hi
      simpa only [θ', hf.extend_apply] using hθ j
    · simp [θ', Function.extend_apply' _ _ _ hi]) y (fun i => by
    rw [← Finset.sum_subset (Finset.subset_univ (univ.image f)) fun k _ hk => ?_,
      Finset.sum_image fun a _ b _ hab => hf hab]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [hy]
      simp only [θ', hf.extend_apply]
    · have hk' : ¬∃ j, f j = k := fun ⟨j, hj⟩ => hk (mem_image.2 ⟨j, mem_univ _, hj⟩)
      simp [θ', Function.extend_apply' _ _ _ hk'])
  funext j
  rw [← hy j, h1]
  rfl

/-- **Remark 2.**  Diagonal scaling of a matrix whose structured singular value is at most one. -/
theorem exists_diagonal_scaling {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℂ)
    (h : ∀ θ : ι → ℂ, (∀ i, ‖θ i‖ < 1) → (1 - V * diagonal θ).det ≠ 0) :
    ∃ s : ι → ℝ, (∀ i, 0 < s i) ∧
      ∀ j i, ‖((diagonal fun k => ((s k : ℝ) : ℂ))⁻¹ * V * diagonal fun k => ((s k : ℝ) : ℂ)) j i‖ ≤
        2 := by
  have hN := noKernel_of_det h
  obtain ⟨s, hs0, hs⟩ := exists_potential (a := fun j i => ‖V j i‖ / 2) (fun j i => by positivity)
    fun n f hf => by
      have h1 := (hN.submatrix hf).cyclic
      rw [norm_mul, norm_prod] at h1
      simp only [submatrix_apply] at h1
      rw [prod_div_distrib, div_mul_div_comm, prod_const, card_univ, Fintype.card_fin, ← pow_succ,
        div_le_one (by positivity)]
      exact h1.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
  refine ⟨s, hs0, fun j i => ?_⟩
  have e : (diagonal fun k => ((s k : ℝ) : ℂ))⁻¹ = diagonal fun k => ((s k : ℝ) : ℂ)⁻¹ := by
    refine inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext k
    exact inv_mul_cancel₀ (by exact_mod_cast (hs0 k).ne')
  rw [e, mul_diagonal, diagonal_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hs0 i), abs_of_pos (hs0 j)]
  have h2 := hs j i
  rw [inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ (hs0 j)]
  linarith

/-- A matrix of order `L` with entries at most `2` in absolute value has Euclidean operator norm at
most `2 L`. -/
theorem norm_scaled_le {ι : Type*} [Fintype ι] (W : Matrix ι ι ℂ) (hW : ∀ j i, ‖W j i‖ ≤ 2)
    (x : ι → ℂ) :
    √(∑ j, ‖(W *ᵥ x) j‖ ^ 2) ≤ 2 * Fintype.card ι * √(∑ i, ‖x i‖ ^ 2) := by
  have h1 : ∀ j, ‖(W *ᵥ x) j‖ ^ 2 ≤ 4 * (Fintype.card ι * ∑ i, ‖x i‖ ^ 2) := by
    intro j
    have h2 : ‖(W *ᵥ x) j‖ ≤ 2 * ∑ i, ‖x i‖ := by
      refine (norm_sum_le _ _).trans ?_
      rw [mul_sum]
      exact sum_le_sum fun i _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hW j i) (norm_nonneg _)
    have h3 : (∑ i, ‖x i‖) ^ 2 ≤ Fintype.card ι * ∑ i, ‖x i‖ ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun i => ‖x i‖)
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  refine (sum_le_card_nsmul _ _ _ fun j _ => h1 j).trans (le_of_eq ?_)
  rw [card_univ, nsmul_eq_mul, mul_pow, Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)]
  ring

end PachSelectionConstant
