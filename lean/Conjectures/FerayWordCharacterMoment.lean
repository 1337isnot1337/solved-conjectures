import Conjectures.FerayWordMixingReduction
import Conjectures.FerayWordCharacterClass
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Character moments of the ordered class-product atoms used for Féray’s word. -/

namespace FerayConjugatePowerWord.Mixture

open scoped Classical
noncomputable section

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

private theorem sum_product_character_counts (q r : ConjClasses G) (f : G → ℂ) :
    (∑ z : G, (Nat.card (ClassProducts q r z) : ℂ) * f z) =
      ∑ a : ClassMembers q, ∑ b : ClassMembers r, f (a.val * b.val) := by
  let e : (Σ z : G, ClassProducts q r z) ≃ ClassMembers q × ClassMembers r :=
    { toFun := fun p => (⟨p.2.val.1, p.2.property.1⟩, ⟨p.2.val.2, p.2.property.2.1⟩)
      invFun := fun ab => ⟨ab.1.val * ab.2.val, ⟨(ab.1.val, ab.2.val), ab.1.property, ab.2.property, rfl⟩⟩
      left_inv := by rintro ⟨z, ⟨⟨a, b⟩, ha, hb, rfl⟩⟩; rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ z : G, ∑ _p : ClassProducts q r z, f z := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ = ∑ p : (Σ z : G, ClassProducts q r z), f p.1 := (Fintype.sum_sigma (fun p : (Σ z : G, ClassProducts q r z) => f p.1)).symm
    _ = ∑ ab : ClassMembers q × ClassMembers r, f (ab.1.val * ab.2.val) :=
      Fintype.sum_equiv e _ _ fun p => congrArg f p.2.property.2.2.symm
    _ = _ := Fintype.sum_prod_type _

/-- The Fourier character moment of the repository's actual class-product atom. -/
theorem classProductAtom_character (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ]
    (g h : G) :
    (∑ z : G, (classProductAtom (ConjClasses.mk g) (ConjClasses.mk h) z : ℂ) * ρ.character z) =
      ρ.character g * ρ.character h / (Module.finrank ℂ V : ℂ) := by
  let q := ConjClasses.mk g
  let r := ConjClasses.mk h
  let A := ClassMembers q
  let B := ClassMembers r
  have hexp : (∑ z : G, (classProductAtom q r z : ℂ) * ρ.character z) =
      (Fintype.card A : ℂ)⁻¹ * (Fintype.card B : ℂ)⁻¹ *
        (∑ a : A, ∑ b : B, ρ.character (a.val * b.val)) := by
    rw [← sum_product_character_counts q r ρ.character, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    simp only [classProductAtom, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast,
      Nat.card_eq_fintype_card, div_eq_mul_inv, mul_inv_rev, A, B]
    ring
  rw [hexp]
  calc
    _ = LinearMap.trace ℂ V (((Fintype.card A : ℂ)⁻¹ • (∑ u : A, ρ u.val)) *
          ((Fintype.card B : ℂ)⁻¹ • (∑ v : B, ρ v.val))) := by
      have htrace : LinearMap.trace ℂ V ((∑ u : A, ρ u.val) * (∑ v : B, ρ v.val)) =
          ∑ u : A, ∑ v : B, ρ.character (u.val * v.val) := by
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum, map_sum, Representation.character, map_mul]
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_smul, smul_eq_mul, htrace]
      ring
    _ = _ := by
      rw [uniformClass_fourier_scalar ρ g, uniformClass_fourier_scalar ρ h]
      let _ : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
      have hd : (Module.finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, map_smul,
        LinearMap.trace_one, smul_eq_mul]
      field_simp

end

noncomputable section
local notation "S" n:arg => Equiv.Perm (Fin n)

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The character coefficient of the original word from its actual ordered-input mass. -/
theorem wordMass_character (ρ : Representation ℂ (S n) V) [Representation.IsIrreducible ρ] :
    (∑ z : S n, (wordMass n z : ℂ) * ρ.character z) =
      (∑ c : S n, ρ.character (c ^ 2) * ρ.character c / (Module.finrank ℂ V : ℂ)) /
        (Fintype.card (S n) : ℂ) := by
  let p := fun (c z : S n) => classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c) z
  have hm (z : S n) : wordMass n z = (∑ c : S n, p c z) / (Fintype.card (S n) : ℝ) := by
    simpa only [p, wordMass, WordInputs, Nat.card_eq_fintype_card, Fintype.card_subtype]
      using word_representative_mixture z
  have hc (c : S n) : (∑ z : S n, (p c z : ℂ) * ρ.character z) =
      ρ.character (c ^ 2) * ρ.character c / (Module.finrank ℂ V : ℂ) :=
    classProductAtom_character ρ (c ^ 2) c
  calc
    _ = (∑ z : S n, ∑ c : S n, (p c z : ℂ) * ρ.character z) / (Fintype.card (S n) : ℂ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro z _
      rw [hm, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast, ← Finset.sum_mul]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [hc]


end
end FerayConjugatePowerWord.Mixture
