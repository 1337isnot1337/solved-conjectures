import Conjectures.FerayWordParityCharacter
import Conjectures.FerayWordCharacterMoment
import Conjectures.FerayWordSpectralEstimate
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Connect the quantitative class-mixing calculation to actual irreducible
characters and the ordered class-product probability of Féray's word. -/

namespace FerayConjugatePowerWord.Mixture

open Filter FerayConjugatePowerWord.Cycles
open scoped Topology

private theorem atomTV_sq_le_energy {G : Type*} [Fintype G] (p q : G → ℝ) :
    4 * atomTV p q ^ 2 ≤ Fintype.card G * ∑ z, (p z - q z) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G) (fun _ => (1 : ℝ)) (fun z => |p z - q z|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sq_abs] at h
  unfold atomTV
  linarith

/-- The ordinary character of each higher-dimensional irreducible has the same
moment under the centered class-product law as under the class product itself. -/
theorem centeredClassProduct_character {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (Equiv.Perm (Fin n)) V)
    [Representation.IsIrreducible ρ] (c : Equiv.Perm (Fin n)) (hd : 1 < Module.finrank ℂ V) :
    (∑ z, ((classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c) z : ℂ) -
      (parityAtom c z : ℂ)) * ρ.character z) =
      ρ.character (c ^ 2) * ρ.character c / (Module.finrank ℂ V : ℂ) := by
  simp only [sub_mul, Finset.sum_sub_distrib, parityAtom_character_zero_of_one_lt_finrank ρ c hd,
    sub_zero, classProductAtom_character]

/-- The squared discrepancy of the two atom laws in §2 can be estimated in a finite
irreducible family. Character completeness and cancellation of the parity modes enter
through the energy bound. The uniform character and zeta estimates are explicit inputs. -/
theorem typicalClassMixing_of_class_spectrum
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (rep : ∀ n, ι n → FDRep ℂ (Equiv.Perm (Fin n)))
    [∀ n i, Representation.IsIrreducible (rep n i).ρ] (A B : ℝ)
    (henergy : ∀ᶠ n : ℕ in atTop, ∀ c : Equiv.Perm (Fin n),
      let p := classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c)
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ z, (p z - parityAtom c z) ^ 2 ≤
        ∑ i : ι n, ‖∑ z, (p z : ℂ) * (rep n i).character z‖ ^ 2)
    (hchar : ∀ᶠ n : ℕ in atTop, ∀ (i : ι n) (g : Equiv.Perm (Fin n)),
      ‖(rep n i).character g‖ ≤ (Module.finrank ℂ (rep n i) : ℝ) ^
        ((Real.log (cycleCount g) + A) / Real.log n))
    (hzeta : ∀ᶠ n : ℕ in atTop, (∑ i : ι n, (Module.finrank ℂ (rep n i) : ℝ)⁻¹) ≤ B / n) :
    TypicalClassMixing := by
  apply typicalClassMixing_of_character_estimates
    (fun n i => Module.finrank ℂ (rep n i)) (fun n i => (rep n i).character) _ A B _ hchar hzeta
  · intro n i
    let V := rep n i
    let _ : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) (Representation.asModule V.ρ)
    exact Module.finrank_pos
  · filter_upwards [henergy] with n en
    intro c
    refine ((atomTV_sq_le_energy _ _).trans (en c)).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    let V := rep n i
    have h := classProductAtom_character V.ρ (c ^ 2) c
    change (∑ z, (classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c) z : ℂ) * V.character z) =
      V.character (c ^ 2) * V.character c / (Module.finrank ℂ V : ℂ) at h
    rw [h, norm_div, norm_mul, div_pow, Complex.norm_natCast]

end FerayConjugatePowerWord.Mixture
