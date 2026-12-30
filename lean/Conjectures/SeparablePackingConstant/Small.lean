import Conjectures.SeparablePackingConstant.Engine
import Mathlib.Analysis.Normed.Module.RieszLemma
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Small subspaces

For an infinite-dimensional space `X` of density `κ`, the small subspaces are the spans of fewer
than `κ` vectors. For `κ = ℵ₀` they are the finite-dimensional subspaces, and for uncountable `κ`
their closures are the closed subspaces of density less than `κ`. No small subspace is dense, so
Riesz's lemma applies to all of them.
-/

namespace SeparablePackingConstant

open Set Cardinal

universe u

section riesz

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Riesz's lemma** for a subspace that is not dense. -/
theorem exists_far {Y : Submodule ℝ X} (hY : Y.topologicalClosure ≠ ⊤) {r : ℝ} (hr : r < 1) :
    ∃ u : X, ‖u‖ ≤ 1 ∧ ∀ q ∈ Y, r ≤ ‖q + u‖ := by
  obtain ⟨z, hz⟩ : ∃ z, z ∉ Y.topologicalClosure := by
    by_contra! h
    exact hY (Submodule.eq_top_iff'.2 h)
  obtain ⟨x, hx, h⟩ := riesz_lemma Y.isClosed_topologicalClosure ⟨z, hz⟩ hr
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 fun h0 => hx (h0 ▸ zero_mem _)
  refine ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne'], ?_⟩
  intro q hq
  have h1 := h (-(‖x‖ • q)) (neg_mem (Submodule.smul_mem _ _ (Y.le_topologicalClosure hq)))
  have e : q + ‖x‖⁻¹ • x = ‖x‖⁻¹ • (x - -(‖x‖ • q)) := by
    rw [sub_neg_eq_add, smul_add, smul_smul, inv_mul_cancel₀ hx0.ne', one_smul, add_comm]
  rw [e, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, le_div_iff₀ hx0]
  exact h1

theorem closure_ne_top_of_finite (hX : ¬ FiniteDimensional ℝ X) {Y : Submodule ℝ X}
    [FiniteDimensional ℝ Y] : Y.topologicalClosure ≠ ⊤ := by
  intro h
  rw [(Submodule.closed_of_finiteDimensional Y).submodule_topologicalClosure_eq] at h
  refine hX ?_
  have : FiniteDimensional ℝ (⊤ : Submodule ℝ X) := h ▸ inferInstance
  exact Module.finite_def.2 (Module.Finite.iff_fg.1 this)

end riesz

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Rational scalars act through the reals. -/
@[implicit_reducible] noncomputable def ratModule : Module ℚ X :=
  Module.compHom X (algebraMap ℚ ℝ)

attribute [local instance] ratModule

/-- The rational span of a set is dense in its real span. -/
theorem span_le_closure_rat (s : Set X) :
    (Submodule.span ℝ s : Set X) ⊆ closure (Submodule.span ℚ s : Set X) := by
  intro y hy
  change y ∈ closure ((Submodule.span ℚ s).toAddSubgroup : Set X)
  rw [← AddSubgroup.topologicalClosure_coe]
  induction hy using Submodule.span_induction with
  | mem x hx => exact AddSubgroup.le_topologicalClosure _ (Submodule.subset_span hx)
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx =>
    have hq : ∀ q : ℚ, (q : ℝ) • x ∈ (Submodule.span ℚ s).toAddSubgroup.topologicalClosure := by
      intro q
      have hc : Continuous fun z : X => (q : ℝ) • z := continuous_const_smul _
      have : MapsTo (fun z : X => (q : ℝ) • z) ((Submodule.span ℚ s).toAddSubgroup : Set X)
          ((Submodule.span ℚ s).toAddSubgroup : Set X) := by
        intro z hz
        have : (q : ℝ) • z = q • z := rfl
        simp only [this]
        exact Submodule.smul_mem (Submodule.span ℚ s) q hz
      exact this.closure hc hx
    have hcl : IsClosed {r : ℝ | r • x ∈ (Submodule.span ℚ s).toAddSubgroup.topologicalClosure} :=
      (AddSubgroup.isClosed_topologicalClosure _).preimage (continuous_id.smul continuous_const)
    exact closure_minimal (s := range ((↑) : ℚ → ℝ)) (by rintro _ ⟨q, rfl⟩; exact hq q) hcl
      (Rat.denseRange_cast r)

theorem mk_span_rat_le (s : Set X) : #(Submodule.span ℚ s) ≤ max #s ℵ₀ := by
  have h : #(Submodule.span ℚ s) ≤ #(s →₀ ℚ) := by
    have : (Submodule.span ℚ s : Set X) = range (Finsupp.linearCombination ℚ ((↑) : s → X)) := by
      rw [← LinearMap.coe_range, Finsupp.range_linearCombination, Subtype.range_coe]
    have h2 : #(Submodule.span ℚ s : Set X) ≤ #(s →₀ ℚ) := by rw [this]; exact mk_range_le
    exact h2
  refine h.trans ?_
  rcases isEmpty_or_nonempty s with hs | hs
  · rw [mk_eq_one]; exact le_max_of_le_right one_le_aleph0
  · simp

/-- An infinite-dimensional space has a well-ordered dense family together with a class of small
subspaces that contains every subspace occurring in the recursion and no dense subspace. -/
theorem exists_small (hX : ¬ FiniteDimensional ℝ X) :
    ∃ (ι : Type u) (_ : LinearOrder ι) (_ : WellFoundedLT ι) (x : ι → X)
      (Small : Submodule ℝ X → Prop), DenseRange x ∧ Small ⊥ ∧
      (∀ Ys, Small Ys → ∀ α (u : ι → X), Small (stage Ys x u α)) ∧
      ∀ Y, Small Y → Y.topologicalClosure ≠ ⊤ := by
  have hne : {c | ∃ s : Set X, Dense s ∧ #s = c}.Nonempty := ⟨_, univ, dense_univ, rfl⟩
  obtain ⟨s, hs, hsc⟩ := csInf_mem hne
  set κ := sInf {c | ∃ s : Set X, Dense s ∧ #s = c} with hκ
  have hmin : ∀ s' : Set X, Dense s' → κ ≤ #s' := fun s' h => csInf_le' ⟨s', h, rfl⟩
  have hκ0 : ℵ₀ ≤ κ := by
    by_contra! hlt
    rw [← hsc, lt_aleph0_iff_set_finite] at hlt
    have : (univ : Set X) = s := by rw [← hlt.isClosed.closure_eq, hs.closure_eq]
    have hfin : (univ : Set X).Finite := this ▸ hlt
    have : Finite X := finite_univ_iff.1 hfin
    exact hX inferInstance
  obtain ⟨_, _, hord⟩ := exists_ord_eq_type_lt s
  refine ⟨s, inferInstance, inferInstance, (↑), fun Y => ∃ s' : Set X, #s' < κ ∧
    Y = Submodule.span ℝ s', ?_, ⟨∅, ?_, by simp⟩, ?_, ?_⟩
  · simpa [DenseRange] using hs
  · rw [mk_eq_zero]; exact aleph0_pos.trans_le hκ0
  · rintro Ys ⟨s', hs', rfl⟩ α u
    refine ⟨s' ∪ ((↑) '' Iic α ∪ u '' Iio α), ?_, by rw [Submodule.span_union]; rfl⟩
    have h1 : #(Iio α) < κ := hsc ▸ mk_Iio_lt α hord
    have h2 : #(Iic α) < κ := by
      rw [← Iio_insert]
      exact (mk_insert_le).trans_lt (add_lt_of_lt hκ0 h1 (one_lt_aleph0.trans_le hκ0))
    exact (mk_union_le _ _).trans_lt (add_lt_of_lt hκ0 hs' ((mk_union_le _ _).trans_lt
      (add_lt_of_lt hκ0 (mk_image_le.trans_lt h2) (mk_image_le.trans_lt h1))))
  · rintro Y ⟨s', hs', rfl⟩ htop
    rcases s'.finite_or_infinite with hf | hf
    · have := hf.to_subtype
      have : FiniteDimensional ℝ (Submodule.span ℝ s') := FiniteDimensional.span_of_finite ℝ hf
      exact closure_ne_top_of_finite hX htop
    · have hd : Dense (Submodule.span ℚ s' : Set X) := by
        intro y
        have hy : y ∈ (Submodule.span ℝ s').topologicalClosure := htop ▸ Submodule.mem_top
        exact closure_minimal (span_le_closure_rat s') isClosed_closure hy
      have h1 := (hmin _ hd).trans (mk_span_rat_le s')
      rw [max_eq_left (aleph0_le_mk_iff.2 hf.to_subtype)] at h1
      exact absurd hs' (not_lt.2 h1)

end SeparablePackingConstant
