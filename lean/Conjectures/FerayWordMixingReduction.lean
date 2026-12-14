import Conjectures.FerayWordClassMixture
import Conjectures.FerayWordParityMixture
import Conjectures.FerayWordMixtureVariation
import Conjectures.FerayWordInputTail

/-! The original word’s total variation reduced to class-product mixing on typical classes. -/

namespace FerayConjugatePowerWord.Mixture

open FerayConjugatePowerWord.Cycles MeasureTheory
local notation "S" n:arg => Equiv.Perm (Fin n)

/-- The probability mass of the word from the original uniform input pair. -/
noncomputable def wordMass (n : ℕ) (z : S n) : ℝ := by
  classical
  exact (((Finset.univ : Finset (S n × S n)).filter
    (fun p => p.1 * p.2 * p.1 ^ 2 * p.2 ^ 2 = z)).card : ℝ) / (Fintype.card (S n) : ℝ) ^ 2

/-- Probability total variation, with the half-sum normalization. -/
noncomputable def wordTV (n : ℕ) : ℝ :=
  (∑ z : S n, |wordMass n z - 1 / (Fintype.card (S n) : ℝ)|) / 2

private theorem mass_eq_average (n : ℕ) (z : S n) :
    wordMass n z = averageAtom
      (fun c : S n => classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c)) z := by
  classical
  simpa only [wordMass, averageAtom, WordInputs, Nat.card_eq_fintype_card, Fintype.card_subtype]
    using word_representative_mixture z

/-- A uniform class-product estimate on the two typical cycle ranges implies a
word-law estimate at the same size. The class-product bound is an explicit hypothesis. -/
theorem wordTV_le_of_class_mixing {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε)
    (hmix : ∀ c : S n, (cycleCount (c ^ 2) : ℝ) ≤ 8 * Real.logb 2 n →
      (cycleCount c : ℝ) ≤ 4 * Real.logb 2 n →
      atomTV (classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c)) (parityAtom c) ≤ ε) :
    wordTV n ≤ ε + ((n : ℝ) + 1) / (n : ℝ) ^ 4 := by
  classical
  let p := fun c : S n => classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c)
  let bad := Finset.univ.filter fun c : S n => 4 * Real.logb 2 n < (cycleCount c : ℝ)
  have hp (c : S n) : IsAtomLaw (p c) := ⟨classProductAtom_nonneg _ _, sum_classProductAtom _ _⟩
  have hq (c : S n) : IsAtomLaw (parityAtom c) := ⟨parityAtom_nonneg c, sum_parityAtom c⟩
  have hgood (c : S n) (hc : c ∉ bad) : atomTV (p c) (parityAtom c) ≤ ε := by
    have hc' : (cycleCount c : ℝ) ≤ 4 * Real.logb 2 n := by simpa [bad] using hc
    have hs : (cycleCount (c ^ 2) : ℝ) ≤ 2 * (cycleCount c : ℝ) := by
      exact_mod_cast cycleCount_square_le c
    exact hmix c (by linarith) hc'
  have hpar : averageAtom (@parityAtom n) = fun _ => (1 : ℝ) / Fintype.card (S n) := by
    funext z
    simpa only [averageAtom, Nat.card_eq_fintype_card] using parity_representative_mixture z
  have hav := uniform_mixture_tv_le p (@parityAtom n) bad hε hp hq hgood
  have hmass : wordMass n = averageAtom p := funext (mass_eq_average n)
  change atomTV (wordMass n) (fun _ => (1 : ℝ) / Fintype.card (S n)) ≤ _
  rw [hmass, ← hpar]
  refine hav.trans (add_le_add_right ?_ _)
  let : MeasurableSpace (S n) := ⊤
  let : MeasurableSingletonClass (S n) := ⟨fun _ => trivial⟩
  have htail := uniform_cycle_tail hn
  simpa only [measureReal_def, Measure.uniformOfFinset_apply, Set.mem_ofPred_eq,
    ENNReal.toReal_div, ENNReal.toReal_natCast, Finset.card_univ, bad] using htail

end FerayConjugatePowerWord.Mixture
