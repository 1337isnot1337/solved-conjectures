import Conjectures.FerayWordMiddleSum

/-! Count the possible images of a fixed marked vector. The rank-one
Schur average shows that these images span the whole representation. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

private theorem marked_span (V : FDRep ℂ (S n)) [Representation.IsIrreducible V.ρ]
    (b : Bool) (v : V) (f : Module.Dual ℂ V) (hf : f v = 1)
    (U : Submodule ℂ V) (hU : ∀ g : S n, twistAction b V g v ∈ U) :
    U = ⊤ := by
  let _ : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (S n))
    (Representation.asModule V.ρ)
  have hd : (Module.finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  let a := (Fintype.card (S n) : ℂ) / Module.finrank ℂ V
  have ha : a ≠ 0 := div_ne_zero (by exact_mod_cast Fintype.card_ne_zero) hd
  apply Submodule.eq_top_iff'.mpr
  intro w
  have h := congrArg (fun T : Module.End ℂ V => T w) (marked_twist_schur V b (f.smulRight v))
  simp only [LinearMap.sum_apply, Module.End.mul_apply, LinearMap.smulRight_apply,
    map_smul, LinearMap.trace_smulRight, hf, mul_one, LinearMap.smul_apply,
    Module.End.one_apply] at h
  have hw : a • w ∈ U := by
    unfold a
    rw [← h]
    exact Submodule.sum_mem U fun t _ => U.smul_mem _ (hU t)
  simpa only [inv_smul_smul₀ ha] using U.smul_mem a⁻¹ hw

theorem support_dimension_upper (i : IrredChar (S n)) :
    Module.finrank ℂ i.rep ≤ n ^ supportSize i := by
  obtain ⟨b, A, hA, hv⟩ := supportSize_spec i
  obtain ⟨v,f,hf,_,hs,_⟩ := marked_normalization hv
  let V := twistRep b i.rep
  let res : S n → (A → Fin n) := fun g x => g x
  let F : (A → Fin n) → V := fun u =>
    if h : ∃ g, res g = u then V.ρ h.choose v else 0
  have he (g : S n) : F (res g) = V.ρ g v := by
    have ht : ∃ t, res t = res g := ⟨g,rfl⟩
    unfold F
    rw [dite_eq_left ht]
    have hm : g⁻¹ * ht.choose ∈ markStab A := by
      rw [mem_markStab]
      intro x hx
      have hx' : ht.choose x = g x := congrFun ht.choose_spec ⟨x,hx⟩
      rw [Perm.mul_apply, hx']
      exact Perm.inv_eq_iff_eq.mpr rfl
    have hk := congrArg (V.ρ g) (hs _ hm)
    change V.ρ g (V.ρ (g⁻¹ * ht.choose) v) = V.ρ g v at hk
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at hk
    exact hk
  have hx (g : S n) : V.ρ g v ∈ Submodule.span ℂ (Set.range F) :=
    Submodule.subset_span (Set.mem_range.mpr ⟨res g, he g⟩)
  have hu : Submodule.span ℂ (Set.range F) = ⊤ :=
    marked_span i.rep b v f hf (Submodule.span ℂ (Set.range F)) hx
  have hc : Module.finrank ℂ (Submodule.span ℂ (Set.range F)) ≤
      Fintype.card (A → Fin n) := finrank_range_le_card F
  rw [hu, finrank_top, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hA] at hc
  exact hc


end
end FerayConjugatePowerWord.Mixture
