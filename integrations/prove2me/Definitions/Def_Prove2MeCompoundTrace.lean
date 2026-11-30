import Mathlib

namespace Prove2MeCompoundTrace

abbrev Index (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

noncomputable def compound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix (Index n k) (Index n k) ℝ :=
  fun s t => Matrix.permanent (fun (i j : Fin k) =>
    A (s.val.orderIsoOfFin s.property i) (t.val.orderIsoOfFin t.property j))

noncomputable def spectralRadius {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) : ℝ :=
  sSup ((fun z : ℂ => ‖z‖) '' spectrum ℂ (A.map (algebraMap ℝ ℂ)))

end Prove2MeCompoundTrace
