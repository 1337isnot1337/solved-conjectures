import Conjectures.FerayWordParityMixture
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.RepresentationTheory.Character
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace FerayConjugatePowerWord.Mixture

open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The sign fiber is stable under left multiplication by any even permutation. -/
private def translateSignFiber (c : S n) (a : alternatingGroup (Fin n)) :
    (Equiv.Perm.ofSign c.sign : Finset (S n)) ≃ (Equiv.Perm.ofSign c.sign : Finset (S n)) where
  toFun z := ⟨a.val * z.val, Equiv.Perm.mem_ofSign.mpr (by
    rw [map_mul, Equiv.Perm.mem_alternatingGroup.mp a.property, one_mul]
    exact Equiv.Perm.mem_ofSign.mp z.property)⟩
  invFun z := ⟨a.val⁻¹ * z.val, Equiv.Perm.mem_ofSign.mpr (by
    rw [map_mul, map_inv, Equiv.Perm.mem_alternatingGroup.mp a.property, inv_one, one_mul]
    exact Equiv.Perm.mem_ofSign.mp z.property)⟩
  left_inv z := Subtype.ext (inv_mul_cancel_left _ _)
  right_inv z := Subtype.ext (mul_inv_cancel_left _ _)

/-- The ordinary character coefficient of the actual uniform sign-fiber law vanishes
if the restricted representation has no nonzero alternating-group invariant. -/
theorem parityAtom_character_zero_of_invariants_bot (ρ : Representation ℂ (S n) V) (c : S n)
    (hinv : Representation.invariants (ρ.comp (alternatingGroup (Fin n)).subtype) = ⊥) :
    (∑ z : S n, (parityAtom c z : ℂ) * ρ.character z) = 0 := by
  let s := (Equiv.Perm.ofSign c.sign : Finset (S n))
  let T : Module.End ℂ V := ∑ z : s, ρ z.val
  have hT (a : alternatingGroup (Fin n)) : ρ a.val * T = T := by
    simp only [T, Finset.mul_sum, ← map_mul]
    exact (translateSignFiber c a).sum_comp (fun z => ρ z.val)
  have hzero : T = 0 := by
    ext v
    have hv : T v ∈ Representation.invariants (ρ.comp (alternatingGroup (Fin n)).subtype) := by
      intro a
      exact LinearMap.congr_fun (hT a) v
    rwa [hinv] at hv
  have hchars : ∑ z ∈ s, ρ.character z = 0 := by
    have h := congrArg (LinearMap.trace ℂ V) hzero
    simpa only [T, map_sum, map_zero, Representation.character, Finset.sum_coe_sort] using h
  calc
    _ = ∑ z ∈ s, (1 / (s.card : ℂ)) * ρ.character z := by
      change _ = ∑ z ∈ Finset.univ.filter (fun z : S n => z.sign = c.sign), _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : z.sign = c.sign <;> simp [parityAtom, s, h]
    _ = 0 := by rw [← Finset.mul_sum, hchars, mul_zero]

/-- For an irreducible representation it suffices that one even permutation acts nontrivially. -/
theorem parityAtom_character_zero_of_nontrivial_even (ρ : Representation ℂ (S n) V)
    [Representation.IsIrreducible ρ] (c : S n)
    (hnon : ∃ a : alternatingGroup (Fin n), ρ a.val ≠ 1) :
    (∑ z : S n, (parityAtom c z : ℂ) * ρ.character z) = 0 := by
  apply parityAtom_character_zero_of_invariants_bot
  let H := alternatingGroup (Fin n)
  let W : Subrepresentation ρ :=
    ⟨Representation.invariants (ρ.comp H.subtype), fun g _ hv => ρ.le_comap_invariants H g hv⟩
  rcases eq_bot_or_eq_top W with h | h
  · exact congrArg Subrepresentation.toSubmodule h
  · exfalso
    obtain ⟨a, ha⟩ := hnon
    apply ha
    ext v
    have hw : v ∈ W := h.symm ▸ (show v ∈ (⊤ : Subrepresentation ρ) from trivial)
    exact (show v ∈ Representation.invariants (ρ.comp H.subtype) from hw) a

variable [FiniteDimensional ℂ V]

/-- An irreducible of dimension greater than one cannot factor through the sign quotient. -/
theorem exists_nontrivial_even_of_one_lt_finrank (ρ : Representation ℂ (S n) V)
    [Representation.IsIrreducible ρ] (hd : 1 < Module.finrank ℂ V) :
    ∃ a : alternatingGroup (Fin n), ρ a.val ≠ 1 := by
  by_contra! heven
  let H := (Equiv.Perm.sign : S n →* ℤˣ).ker
  let _ : Representation.IsTrivial (ρ.comp H.subtype) := ⟨heven⟩
  let π := ρ.ofQuotient H
  let e : (S n ⧸ H) ≃* (Equiv.Perm.sign : S n →* ℤˣ).range := QuotientGroup.quotientKerEquivRange (Equiv.Perm.sign : S n →* ℤˣ)
  let _ : IsMulCommutative ((S n) ⧸ H) := IsMulCommutative.of_comm (by
    intro x y
    apply e.injective
    rw [map_mul, map_mul, mul_comm])
  let pull (W : Subrepresentation π) : Subrepresentation ρ :=
    ⟨W.toSubmodule, fun g _ hv => W.apply_mem_toSubmodule (g : (S n) ⧸ H) hv⟩
  let lift (W : Subrepresentation ρ) : Subrepresentation π :=
    ⟨W.toSubmodule, fun g _ hv => QuotientGroup.induction_on g (fun a => W.apply_mem_toSubmodule a hv)⟩
  let E : Subrepresentation π ≃o Subrepresentation ρ :=
    { toFun := pull
      invFun := lift
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  let _ : Representation.IsIrreducible π :=
    E.isSimpleOrder_iff.mpr inferInstance
  have hr := Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative π
  omega


/-- Every irreducible character of degree greater than one has zero coefficient
on either represented parity coset, including in the low permutation degrees. -/
theorem parityAtom_character_zero_of_one_lt_finrank (ρ : Representation ℂ (S n) V)
    [Representation.IsIrreducible ρ] (c : S n) (hd : 1 < Module.finrank ℂ V) :
    (∑ z : S n, (parityAtom c z : ℂ) * ρ.character z) = 0 :=
  parityAtom_character_zero_of_nontrivial_even ρ c (exists_nontrivial_even_of_one_lt_finrank ρ hd)

end
end FerayConjugatePowerWord.Mixture
