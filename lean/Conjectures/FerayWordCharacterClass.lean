import Conjectures.FerayWordClassMixture
import Mathlib.RepresentationTheory.Character

/-! Fourier coefficient of the concrete uniform class measures used by Féray’s word. -/
namespace FerayConjugatePowerWord.Mixture

open scoped Classical
noncomputable section

variable {G k V : Type*} [Group G] [Fintype G] [Field k] [IsAlgClosed k] [CharZero k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

private def conjugateMember (q : ConjClasses G) (t : G) (a : ClassMembers q) : ClassMembers q :=
  ⟨t * a.val * t⁻¹,
    (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨t, rfl⟩).symm).trans a.property⟩

private def conjugateMembersEquiv (q : ConjClasses G) (t : G) : ClassMembers q ≃ ClassMembers q where
  toFun := conjugateMember q t
  invFun := conjugateMember q t⁻¹
  left_inv x := Subtype.ext (by simp [conjugateMember, mul_assoc])
  right_inv x := Subtype.ext (by simp [conjugateMember, mul_assoc])

private def classSumIntertwiner (ρ : Representation k G V) (q : ConjClasses G) :
    ρ.IntertwiningMap ρ where
  toLinearMap := ∑ a : ClassMembers q, ρ a.val
  isIntertwining' t := by
    change (∑ a : ClassMembers q, ρ a.val) * ρ t = ρ t * (∑ a : ClassMembers q, ρ a.val)
    rw [Finset.sum_mul, Finset.mul_sum]
    let e := conjugateMembersEquiv q t
    calc
      (∑ a : ClassMembers q, ρ a.val * ρ t) =
          ∑ a : ClassMembers q, ρ (e a).val * ρ t :=
        (e.sum_comp (fun a : ClassMembers q => ρ a.val * ρ t)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        simp [e, conjugateMembersEquiv, conjugateMember, ← map_mul, mul_assoc]

/-- The Fourier transform of the uniform law on an actual conjugacy class is the
character ratio times the identity, for each irreducible representation. -/
theorem uniformClass_fourier_scalar (ρ : Representation k G V) [Representation.IsIrreducible ρ]
    (c : G) :
    (Fintype.card (ClassMembers (ConjClasses.mk c)) : k)⁻¹ •
      (∑ a : ClassMembers (ConjClasses.mk c), ρ a.val) =
      (ρ.character c / (Module.finrank k V : k)) • (1 : Module.End k V) := by
  let q := ConjClasses.mk c
  let a := classSumIntertwiner ρ q
  obtain ⟨s, hs⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).surjective a
  have hscalar : (∑ u : ClassMembers q, ρ u.val) = s • (1 : Module.End k V) := by
    exact (congrArg Representation.IntertwiningMap.toLinearMap hs).symm
  have hchar (u : ClassMembers q) : ρ.character u.val = ρ.character c := by
    obtain ⟨t, ht⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp u.property)
    rw [← ht, ρ.char_conj]
  change ∀ u : ClassMembers q, LinearMap.trace k V (ρ u.val) = ρ.character c at hchar
  have ht := congrArg (LinearMap.trace k V) hscalar
  simp only [map_sum, hchar, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, map_smul, LinearMap.trace_one, smul_eq_mul] at ht
  let _ : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra k G) ρ.asModule
  have hd : (Module.finrank k V : k) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have hq : (Fintype.card (ClassMembers q) : k) ≠ 0 := by
    have hp := Fintype.card_pos_iff.mpr (show Nonempty (ClassMembers q) from ⟨⟨c, rfl⟩⟩)
    exact_mod_cast hp.ne'
  change (Fintype.card (ClassMembers q) : k)⁻¹ • (∑ u : ClassMembers q, ρ u.val) = _
  rw [hscalar, smul_smul]
  congr 1
  field_simp
  linear_combination -ht

end
end FerayConjugatePowerWord.Mixture
