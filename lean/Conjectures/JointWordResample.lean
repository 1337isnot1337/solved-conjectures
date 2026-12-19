import Conjectures.JointWordReplaceOne

/-! Resample the distinct observed marks independently on every
circuit. The original product expectation is unchanged. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J : Type} [Fintype J] {m : ℕ} [NeZero m]

variable {μ : ProbabilityMeasure (Arrays J m)} {r : J → ℕ}
    {k l : ℕ} {M L C : ℝ} {H : J → Reading (Fin k) m → ℝ}
    {G : SlotTest ℕ (ZMod m)}

theorem SampleLimit.resample (h : SampleLimit μ) (hM : 1 ≤ M) (hH : ∀ i w, |H i w| ≤ M) :
    arrayMoment μ H = arrayMoment μ (fun j => recolor (H j)) := by
  let U := fun (s : Finset J) (i : J) => if i ∈ s then recolor (H i) else H i
  have hu (s : Finset J) (i w) : |U s i w| ≤ M := by
    unfold U
    split
    · exact recolor_bound (hH _) _
    exact hH _ _
  have he (s : Finset J) : arrayMoment μ H = arrayMoment μ (U s) := by
    induction s using Finset.induction_on with
    | empty => simp [U]
    | @insert j s hj ih =>
      have hf : Function.update (U s) j (recolor (U s j)) = U (insert j s) := by
        funext i
        by_cases hij : i = j
        · subst i
          simp [U,hj]
        simp [U,hij]
      rw [← hf]
      exact ih.trans (h.replace_one hM (hu s) j)
  simpa only [U,mem_univ,ite_true] using he univ

theorem fresh_ignores {x : ℕ → ℝ} (u v : ℕ → ZMod m) (B : Reading (Fin k) m → ℝ) :
    draw (recolor B) (x,u) = draw (recolor B) (x,v) := rfl

end
end FerayNonpower.Joint
