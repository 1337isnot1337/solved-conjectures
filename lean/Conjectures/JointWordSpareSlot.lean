import Conjectures.JointWordRecolor

/-! Detect a spare slot from the equality pattern alone, without
looking at the order or the marks of the underlying slots. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {k n m : ℕ} {M : ℝ} {x : ℕ → ℝ}

theorem trim_sample (hkn : k ≤ n) : ∃ f : Fin k → Fin n, ∀ (x : ℕ → ℝ),
    GoodMass x → ∀ (A : (Fin k → ℕ) → ℝ) (M : ℝ), (∀ r, |A r| ≤ M) →
      (sampleMean x fun w => A (w ∘ f)) = sampleMean x A := by
  induction hkn with
  | refl => exact ⟨id,fun _ _ _ _ _ => rfl⟩
  | @step n _ ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨Fin.succ ∘ f,?_⟩
    intro x hx A B ha
    rw [take_first hx (M := B) (fun _ => ha _)]
    trans weightMean x (fun _ => sampleMean x A)
    · refine congrArg (weightMean x) (funext fun i => ?_)
      rw [← hf x hx A B ha]
      simp only [Function.comp_def,Fin.cons_succ]
    rw [weightMean,tsum_mul_right,hx.2.tsum_eq,one_mul]

def Few (k : ℕ) (R : Fin n → Fin n → Prop) :=
  ¬ ∃ f : Fin (k+1) → Fin n, ∀ i j, R (f i) (f j) → i = j

theorem spare_slot {w : Fin n → ℕ} (h : ¬ Few k (relationOf w))
    (g : Fin k → Fin n) : ∃ i, w i ∉ Set.range (w ∘ g) := by
  obtain ⟨f,hf⟩ := not_not.mp h
  by_contra! hh
  choose a ha using (fun i => hh (f i))
  have hin : Function.Injective a := fun i j he =>
    hf i j ((ha i).symm.trans ((congrArg (w ∘ g) he).trans (ha j)))
  simpa using Fintype.card_le_of_injective a hin

theorem absent_slot {w : Fin n → ℕ} (h : Few k (relationOf w)) :
    ∃ i : Fin (k+1), ∀ j, w j ≠ i.val := by
  by_contra! hh
  choose f hf using hh
  apply h
  exact ⟨f,fun i j he => Fin.ext ((hf i).symm.trans (he.trans (hf j)))⟩

end
end FerayNonpower.Joint
