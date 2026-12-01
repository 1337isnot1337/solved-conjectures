import Conjectures.NemethSeberryShuRookInclusionExclusion
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! An absolute estimate for the paired-permutation rook contractions. -/

open Finset
open scoped Matrix

namespace NemethSeberryShu

noncomputable section

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

omit [DecidableEq ι] [DecidableEq α] in
/-- Summing the column-block variables uses one row sum per block.
The other positions contribute a pointwise entry bound. -/
private theorem abs_blockContraction_le
    {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (B : Matrix α α ℝ) (p : ι → β) (q : ι → γ)
    (hq : Function.Surjective q) (hn : 0 < Fintype.card α)
    (hcard : Fintype.card β + Fintype.card γ ≤ Fintype.card ι)
    {ε : ℝ}
    (hB : ∀ i j, |B i j| ≤ (Fintype.card α : ℝ)⁻¹)
    (hrow : ∀ i, ∑ j, |B i j| ≤ ε) :
    |∑ x : β → α, ∑ y : γ → α, ∏ t, B (x (p t)) (y (q t))| ≤
      ε ^ Fintype.card γ /
        (Fintype.card α : ℝ) ^ (Fintype.card ι - (Fintype.card β + Fintype.card γ)) := by
  classical
  let n : ℝ := Fintype.card α
  have hn' : 0 < n := by simpa [n] using hn
  obtain ⟨r, hr⟩ := hq.hasRightInverse
  let s : Finset ι := univ.image r
  have hs : s ⊆ univ := subset_univ _
  have hscard : s.card = Fintype.card γ := by
    simp [s, card_image_of_injective _ hr.injective]
  have hrest : (univ \ s).card = Fintype.card ι - Fintype.card γ := by
    rw [card_sdiff_of_subset hs, card_univ, hscard]
  have hterm (x : β → α) (y : γ → α) :
      |∏ t, B (x (p t)) (y (q t))| ≤
        (n⁻¹ ^ (Fintype.card ι - Fintype.card γ)) *
          ∏ a, |B (x (p (r a))) (y a)| := by
    rw [Finset.abs_prod, ← prod_sdiff hs]
    have hpivot :
        (∏ t ∈ s, |B (x (p t)) (y (q t))|) = ∏ a, |B (x (p (r a))) (y a)| := by
      rw [show s = univ.image r from rfl, prod_image hr.injective.injOn]
      simp only [show ∀ a, q (r a) = a from hr]
    rw [hpivot]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← hrest, ← prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => hB _ _)
  have hinner (x : β → α) :
      |∑ y : γ → α, ∏ t, B (x (p t)) (y (q t))| ≤
        n⁻¹ ^ (Fintype.card ι - Fintype.card γ) * ε ^ Fintype.card γ := by
    calc
      _ ≤ ∑ y : γ → α, |∏ t, B (x (p t)) (y (q t))| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : γ → α, n⁻¹ ^ (Fintype.card ι - Fintype.card γ) *
            ∏ a, |B (x (p (r a))) (y a)| := sum_le_sum fun y _ => hterm x y
      _ = n⁻¹ ^ (Fintype.card ι - Fintype.card γ) *
            ∏ a, ∑ j, |B (x (p (r a))) j| := by
        rw [← mul_sum, ← Fintype.prod_sum (fun a j => |B (x (p (r a))) j|)]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← card_univ, ← prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun _ _ => hrow _)
  calc
    _ ≤ ∑ x : β → α, |∑ y : γ → α, ∏ t, B (x (p t)) (y (q t))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : β → α, n⁻¹ ^ (Fintype.card ι - Fintype.card γ) * ε ^ Fintype.card γ :=
      sum_le_sum fun x _ => hinner x
    _ = _ := by
      have hsub : Fintype.card ι - Fintype.card γ =
          Fintype.card β + (Fintype.card ι - (Fintype.card β + Fintype.card γ)) := by
        omega
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun,
        Nat.cast_pow, ← show n = (Fintype.card α : ℝ) from rfl, hsub, pow_add, inv_pow]
      rw [div_eq_mul_inv]
      calc
        _ = (n ^ Fintype.card β * (n ^ Fintype.card β)⁻¹) *
              (ε ^ Fintype.card γ *
                (n ^ (Fintype.card ι - (Fintype.card β + Fintype.card γ)))⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hn'.ne'), one_mul]

private noncomputable def rookCycleBlock (σ : Equiv.Perm ι) (hσ : ∀ t, σ t ≠ t)
    (t : ι) : σ.cycleFactorsFinset := by
  classical
  exact ⟨σ.cycleOf t, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
    (Equiv.Perm.mem_support.mpr (hσ t))⟩

private theorem rookCycleBlock_surjective (σ : Equiv.Perm ι) (hσ : ∀ t, σ t ≠ t) :
    Function.Surjective (rookCycleBlock σ hσ) := by
  classical
  intro c
  obtain ⟨t, ht⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.property).1.nonempty_support
  exact ⟨t, Subtype.ext ((σ.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ c.property t).2 ht).symm⟩

private noncomputable def rookCycleAssignmentEquiv (σ : Equiv.Perm ι) (hσ : ∀ t, σ t ≠ t) :
    (σ.cycleFactorsFinset → α) ≃ {x : ι → α // ∀ t, x (σ t) = x t} := by
  classical
  let r := (rookCycleBlock_surjective σ hσ).hasRightInverse.choose
  have hr : Function.RightInverse r (rookCycleBlock σ hσ) :=
    (rookCycleBlock_surjective σ hσ).hasRightInverse.choose_spec
  refine
    { toFun := fun a => ⟨fun t => a (rookCycleBlock σ hσ t), ?_⟩
      invFun := fun x c => x.val (r c)
      left_inv := fun a => funext fun c => congrArg a (hr c)
      right_inv := ?_ }
  · intro t
    apply congrArg a
    exact Subtype.ext (Equiv.Perm.cycleOf_self_apply σ t)
  · intro x
    apply Subtype.ext
    funext t
    have hr' : σ.cycleOf (r (rookCycleBlock σ hσ t)) = σ.cycleOf t :=
      congrArg Subtype.val (hr (rookCycleBlock σ hσ t))
    obtain ⟨k, hk⟩ :=
      ((Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support
        (Equiv.Perm.mem_support.mpr (hσ (r (rookCycleBlock σ hσ t))))
        (Equiv.Perm.mem_support.mpr (hσ t))).2 hr').exists_nat_pow_eq
    have hinv (k : ℕ) (u : ι) : x.val ((σ ^ k) u) = x.val u := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, x.property, ih]
    change x.val (r (rookCycleBlock σ hσ t)) = x.val t
    calc
      _ = x.val ((σ ^ k) (r (rookCycleBlock σ hσ t))) := (hinv k _).symm
      _ = _ := congrArg x.val hk

private theorem rookContraction_eq_blockContraction (B : Matrix α α ℝ) (σ τ : Equiv.Perm ι)
    (hσ : ∀ t, σ t ≠ t) (hτ : ∀ t, τ t ≠ t) :
    rookContraction B σ τ =
      ∑ x : σ.cycleFactorsFinset → α, ∑ y : τ.cycleFactorsFinset → α,
        ∏ t, B (x (rookCycleBlock σ hσ t)) (y (rookCycleBlock τ hτ t)) := by
  classical
  unfold rookContraction
  have hsplit (x : ι → α) :
      (∑ y : ι → α, if (∀ t, x (σ t) = x t) ∧ (∀ t, y (τ t) = y t) then
          ∏ t, B (x t) (y t) else 0) =
        if ∀ t, x (σ t) = x t then
          ∑ y : ι → α, if ∀ t, y (τ t) = y t then ∏ t, B (x t) (y t) else 0
        else 0 := by
    by_cases hx : ∀ t, x (σ t) = x t <;> simp [hx]
  simp_rw [hsplit, ← sum_filter, ← sum_subtype_eq_sum_filter, subtype_univ]
  rw [← (rookCycleAssignmentEquiv (α := α) σ hσ).sum_comp]
  apply sum_congr rfl
  intro x _
  rw [← (rookCycleAssignmentEquiv (α := α) τ hτ).sum_comp]
  rfl

/-- For fixed-point-free permutations, row and column absolute-sum bounds
give the estimate determined by the total number of cycles. -/
theorem abs_rookContraction_le (B : Matrix α α ℝ) (σ τ : Equiv.Perm ι)
    (hσ : ∀ t, σ t ≠ t) (hτ : ∀ t, τ t ≠ t) (hn : 0 < Fintype.card α)
    {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hB : ∀ i j, |B i j| ≤ (Fintype.card α : ℝ)⁻¹)
    (hrow : ∀ i, ∑ j, |B i j| ≤ η ^ 2)
    (hcol : ∀ j, ∑ i, |B i j| ≤ η ^ 2) :
    |rookContraction B σ τ| ≤
      η ^ (σ.cycleType.card + τ.cycleType.card) /
        (Fintype.card α : ℝ) ^ (Fintype.card ι - (σ.cycleType.card + τ.cycleType.card)) := by
  classical
  have hc (π : Equiv.Perm ι) : Fintype.card π.cycleFactorsFinset = π.cycleType.card := by
    simp [Equiv.Perm.cycleType_def]
  have htwo (π : Equiv.Perm ι) : 2 * π.cycleType.card ≤ Fintype.card ι := by
    have h : π.cycleType.card • (2 : ℕ) ≤ π.cycleType.sum :=
      Multiset.card_nsmul_le_sum fun _ h => Equiv.Perm.two_le_of_mem_cycleType h
    simpa [nsmul_eq_mul, mul_comm] using h.trans π.sum_cycleType_le
  have hcard : Fintype.card σ.cycleFactorsFinset + Fintype.card τ.cycleFactorsFinset ≤
      Fintype.card ι := by
    simp only [hc]
    have hσ' := htwo σ
    have hτ' := htwo τ
    omega
  have hy := abs_blockContraction_le B (rookCycleBlock σ hσ) (rookCycleBlock τ hτ)
    (rookCycleBlock_surjective τ hτ) hn hcard hB hrow
  have hx := abs_blockContraction_le Bᵀ (rookCycleBlock τ hτ) (rookCycleBlock σ hσ)
    (rookCycleBlock_surjective σ hσ) hn (by omega) (fun i j => hB j i) hcol
  simp only [hc] at hy hx
  simp only [Matrix.transpose_apply] at hx
  rw [sum_comm, add_comm τ.cycleType.card σ.cycleType.card] at hx
  rw [rookContraction_eq_blockContraction B σ τ hσ hτ]
  rcases le_total σ.cycleType.card τ.cycleType.card with h | h
  · refine hy.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hη₀ hη₁ (by omega)
  · refine hx.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hη₀ hη₁ (by omega)

end

end NemethSeberryShu
