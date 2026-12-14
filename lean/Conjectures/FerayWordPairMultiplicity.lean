import Conjectures.FerayWordQuadraticCharacters
import Conjectures.FerayWordSharpEstimates

/-! Multiplicity of each irreducible in the action on ordered pairs,
optionally tensored by sign. This measures exactly the modes removed
from the higher-character hypotheses in Féray's word problem. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


def formulaHit (F : S n → ℝ) (i : IrredChar (S n)) : ℕ :=
  if ∀ π, i.val π = (F π : ℂ) then 1 else 0

theorem formulaHit_eq_zero (F : S n → ℝ) (i : IrredChar (S n)) :
    formulaHit F i = 0 ↔ ¬ ∀ π, i.val π = (F π : ℂ) := by
  simp [formulaHit]

private theorem hit_trace (F : S n → ℝ)
    (h : ∃ j : IrredChar (S n), ∀ π, (F π : ℂ) = j.val π) (i : IrredChar (S n)) :
    (∑ π, (F π : ℂ) * i.val π) =
      (Fintype.card (S n) : ℂ) * formulaHit F i := by
  obtain ⟨j, hj⟩ := h
  have hi (π : S n) : i.val π⁻¹ = i.val π := by
    rw [← i.character]
    exact same_inverse i.rep.character (fun t g => i.rep.char_conj g t) π
  have hp := char_pairing j i
  simp_rw [hi, Nat.card_eq_fintype_card] at hp
  have he : (∀ π : S n, i.val π = (F π : ℂ)) ↔ j = i := by
    simp_rw [hj]
    exact ⟨fun e => Subtype.ext (funext e).symm, fun e => by rw [e]; exact fun _ => rfl⟩
  simp_rw [hj]
  simp only [formulaHit, he]
  rw [inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast
    Fintype.card_ne_zero : (Fintype.card (S n) : ℂ) ≠ 0)] at hp
  by_cases hji : j = i <;> simpa [hji] using hp


/-- The ordered-pair permutation module contains the constant and both
quadratic characters once and the standard character twice. This equality
also computes the multiplicity after twisting the input representation. -/
theorem pairMultiplicity_formula (hn : 6 ≤ n) (i : IrredChar (S n)) (b : Bool)
    {x y : Fin n} (h : x ≠ y) :
    pairMultiplicity (twistRep b i.rep) false x y =
      formulaHit (signFactor b) i + 2 * formulaHit (fun π => signFactor b π * fixedExcess π) i +
      formulaHit (quadraticValue (false,b)) i + formulaHit (quadraticValue (true,b)) i := by
  let F := fun π : S n => signFactor b π * fixedExcess π
  have he (π : S n) : (pairWeight false π : ℂ) * (twistRep b i.rep).character π =
      (signFactor b π : ℂ) * i.val π + 2 * ((F π : ℂ) * i.val π) +
        (quadraticValue (false,b) π : ℂ) * i.val π +
        (quadraticValue (true,b) π : ℂ) * i.val π := by
    rw [twist_char, i.character, quadraticValue_pair, quadraticValue_pair]
    simp only [pairWeight, pairPolynomial, F, signFactor, fixedExcess, Bool.false_eq_true,
      ↓reduceIte]
    push_cast
    ring
  have ht := pairWeight_trace (twistRep b i.rep) false h
  simp_rw [he] at ht
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hit_trace _ (repr_signFactor n b) i,
    hit_trace F (repr_signed_fixedExcess (by omega) b) i,
    hit_trace _ (repr_quadraticValue hn (false,b)) i,
    hit_trace _ (repr_quadraticValue hn (true,b)) i] at ht
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at ht
  apply Nat.cast_injective (R := ℂ)
  apply mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero :
    (Fintype.card (S n) : ℂ) ≠ 0)
  rw [← ht]
  push_cast
  dsimp only [F]
  ring


/-- No partition indexing is needed to recognize a higher mode.
Test the pointwise stabilizer of any two distinct letters, with both signs. -/
theorem higherMode_iff_pairMultiplicity (hn : 6 ≤ n) (i : IrredChar (S n))
    {x y : Fin n} (h : x ≠ y) :
    higherMode i ↔ ∀ b : Bool, pairMultiplicity (twistRep b i.rep) false x y = 0 := by
  simp only [pairMultiplicity_formula hn i _ h, Nat.add_eq_zero_iff, Nat.mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or, formulaHit_eq_zero]
  constructor
  · rintro ⟨hd, hf, hq⟩ b
    refine ⟨⟨⟨?_, fun he => hf ⟨b, he⟩⟩, fun he => hq ⟨(false,b), he⟩⟩,
      fun he => hq ⟨(true,b), he⟩⟩
    intro he
    have ho := he 1
    rw [← i.character, FDRep.char_one, signFactor_one, Complex.ofReal_one] at ho
    have : Module.finrank ℂ i.rep = 1 := by exact_mod_cast ho
    omega
  · intro hz
    refine ⟨?_, ?_, ?_⟩
    · by_contra! hd
      let _ : Nontrivial i.rep := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (S n))
        (Representation.asModule i.rep.ρ)
      have he : Module.finrank ℂ i.rep = 1 := Nat.le_antisymm hd Module.finrank_pos
      obtain ⟨b, hb⟩ := linearCharacter_formula i.rep he h
      apply (hz b).1.1.1
      intro π
      rw [← i.character, hb]
      cases b <;> simp [signFactor, signReal]
    · rintro ⟨b, hb⟩
      exact (hz b).1.1.2 hb
    · rintro ⟨⟨q,b⟩, hb⟩
      cases q
      · exact (hz b).1.2 hb
      · exact (hz b).2 hb

theorem higherMode_iff_pair_invariants (hn : 6 ≤ n) (i : IrredChar (S n))
    {x y : Fin n} (h : x ≠ y) :
    higherMode i ↔ ∀ b : Bool,
      Representation.invariants (pairRestriction (twistRep b i.rep) false x y).ρ = ⊥ := by
  rw [higherMode_iff_pairMultiplicity hn i h]
  simp only [pairMultiplicity, Submodule.finrank_eq_zero]


end
end FerayConjugatePowerWord.Mixture
