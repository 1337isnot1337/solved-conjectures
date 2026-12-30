import Conjectures.SymmetricProjections.MaxPoints
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Symmetric operators that commute with an irreducible group

Such an operator is a multiple of the identity: an eigenspace is invariant under the group.
-/

open Set
open scoped RealInnerProductSpace

namespace SymmetricProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The scalar operators for a set `T` of maps without a nontrivial invariant subspace. -/
lemma scalar_of_irreducible [Nontrivial E] {A : E →ₗ[ℝ] E} (hA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    {T : Set (E → E)} (hcomm : ∀ f ∈ T, ∀ x, A (f x) = f (A x))
    (hsmul : ∀ f ∈ T, ∀ (c : ℝ) x, f (c • x) = c • f x)
    (hirr : ∀ W : Submodule ℝ E, (∀ f ∈ T, ∀ x ∈ W, f x ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ l : ℝ, ∀ x, A x = l • x := by
  have hsymm : A.IsSymmetric := hA
  obtain ⟨z, hz⟩ := (hsymm.hasEigenvalue_iSup_of_finiteDimensional).exists_hasEigenvector
  set l := _
  have hz1 : A z = l • z := hz.apply_eq_smul
  rcases hirr (Module.End.eigenspace A l) (fun f hf x hx => by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [hcomm f hf, hx, hsmul f hf]) with h | h
  · have h1 : z ∈ Module.End.eigenspace A l := Module.End.mem_eigenspace_iff.2 hz1
    rw [h, Submodule.mem_bot] at h1
    exact absurd h1 hz.2
  · exact ⟨l, fun x => Module.End.mem_eigenspace_iff.1 (h ▸ Submodule.mem_top)⟩

/-- The version for a group that acts irreducibly on `u^⊥`. -/
lemma Irr.scalar {H : Subgroup (Q E)} {u : E} (hH : Irr H u) (hE : 3 ≤ Module.finrank ℝ E)
    {A : E →ₗ[ℝ] E} (hAsymm : ∀ z z', ⟪A z, z'⟫ = ⟪z, A z'⟫) (hAu : ∀ z, ⟪u, A z⟫ = 0)
    (hAinv : ∀ φ ∈ H, ∀ z, A (φ z) = φ (A z)) : ∃ l : ℝ, ∀ z, ⟪u, z⟫ = 0 → A z = l • z := by
  -- an eigenvector in `u^⊥`
  obtain ⟨z₀, hz₀, hz₀u, -⟩ := exists_unit_orth hE u u
  have hinv : ∀ z ∈ (Submodule.span ℝ {u})ᗮ, A z ∈ (Submodule.span ℝ {u})ᗮ := fun z _ => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]; exact hAu z
  have hsymm : (A.restrict hinv).IsSymmetric := fun z z' => hAsymm z z'
  have : Nontrivial (Submodule.span ℝ {u})ᗮ :=
    ⟨⟨⟨z₀, Submodule.mem_orthogonal_singleton_iff_inner_right.2 hz₀u⟩, 0, fun h => by
      have : z₀ = 0 := congrArg Subtype.val h
      rw [this, norm_zero] at hz₀; norm_num at hz₀⟩⟩
  obtain ⟨z, hz⟩ := (hsymm.hasEigenvalue_iSup_of_finiteDimensional).exists_hasEigenvector
  set l := _
  have hz1 : A z = l • (z : E) := congrArg Subtype.val hz.apply_eq_smul
  let W : Submodule ℝ E :=
    { carrier := {z | ⟪u, z⟫ = 0 ∧ A z = l • z}
      zero_mem' := ⟨inner_zero_right _, by simp⟩
      add_mem' := fun {a b} ha hb => ⟨by rw [inner_add_right, ha.1, hb.1, add_zero], by
        rw [map_add, ha.2, hb.2, smul_add]⟩
      smul_mem' := fun c a ha => ⟨by rw [inner_smul_right, ha.1, mul_zero], by
        rw [map_smul, ha.2, smul_comm]⟩ }
  rcases hH.irr W (fun z hz => hz.1) (fun φ hφ z hz => ⟨by
    rw [inner_inv_fix (hH.fix φ hφ), hz.1], by rw [hAinv φ hφ, hz.2, map_smul]⟩) with h1 | h1
  · have h2 : (z : E) ∈ W :=
      ⟨Submodule.mem_orthogonal_singleton_iff_inner_right.1 z.2, hz1⟩
    rw [h1] at h2
    exact absurd (Subtype.ext (by simpa using h2)) hz.2
  · exact ⟨l, fun z hz => (h1 z hz).2⟩

end SymmetricProjections
