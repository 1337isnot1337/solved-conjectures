import Definitions.Def_Prove2MeErdosContractedZeros

open Prove2MeErdosContractedZeros

theorem Prove2MeErdosContractedZeros.monotone_tails_criterion
    (w : ℝ → ℝ) (hw : IsWeight w) (X : ℝ) (hX : 0 < X)
    (hpos : AntitoneOn w (Set.Ici X))
    (hneg : AntitoneOn (fun x : ℝ => w (-x)) (Set.Ici X))
    (P : ℕ → Polynomial ℝ) (hP : IsMonicOrthogonal w P) :
    (AngularLaw P ↔ SlowlyVaryingSpans P) ∧
    (SlowlyVaryingSpans P ↔ SlowlyVaryingWidths w X) := by sorry
