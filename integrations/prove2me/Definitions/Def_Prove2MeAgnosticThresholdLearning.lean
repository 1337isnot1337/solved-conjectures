import Mathlib

namespace Prove2MeAgnosticThresholdLearning

open MeasureTheory ProbabilityTheory

abbrev Observation := ℝ × Bool
abbrev Sample (n : ℕ) := Fin n → Observation
abbrev Pool (n : ℕ) := Fin n → Bool → Observation
abbrev Selector (n : ℕ) := Fin n → Bool

def select {n : ℕ} (T : Pool n) (s : Selector n) : Sample n :=
  fun i => T i (s i)

noncomputable def selectorLaw (n : ℕ) : Measure (Selector n) :=
  (Fintype.card (Selector n) : ENNReal)⁻¹ • Measure.count

noncomputable def poolLaw (n : ℕ) (D : Measure Observation) : Measure (Pool n) :=
  Measure.pi fun _ : Fin n => Measure.pi fun _ : Bool => D

noncomputable def jointLaw {n : ℕ} (A : Kernel (Sample n) ℝ) (T : Pool n) :
    Measure (Selector n × ℝ) :=
  ∑ s : Selector n, (selectorLaw n {s}) •
    Measure.map (fun t => (s, t)) (A (select T s))

noncomputable def conditionalInformation {n : ℕ} (A : Kernel (Sample n) ℝ)
    (D : Measure Observation) : ENNReal :=
  ∫⁻ T, InformationTheory.klDiv (jointLaw A T)
    ((selectorLaw n).prod ((jointLaw A T).map Prod.snd)) ∂poolLaw n D

noncomputable def predict (t : Option ℝ) (x : ℝ) : Bool :=
  match t with
  | none => false
  | some a => decide (a ≤ x)

noncomputable def empiricalLoss {n : ℕ} (z : Sample n) (t : Option ℝ) : ℝ :=
  (∑ i : Fin n, (if predict t (z i).1 = (z i).2 then 0 else 1 : ℝ)) / n

noncomputable def expectedLoss {n : ℕ} (A : Kernel (Sample n) ℝ) (z : Sample n) : ℝ :=
  ∫ t, empiricalLoss z (some t) ∂A z

end Prove2MeAgnosticThresholdLearning
