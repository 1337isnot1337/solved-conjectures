import Definitions.Def_Prove2MeMeylenderThalmaierTruncatedSquare

open Prove2MeMeylenderThalmaierTruncatedSquare

open scoped BigOperators

theorem Prove2MeMeylenderThalmaierTruncatedSquare.strict_universal_bound (a b : ℝ) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (K : Set Plane) (hK : IsCompact K) (hC : Convex ℝ K) (hI : (interior K).Nonempty) :
    (coverScale a b K)^2 < 2*area K*area (cutSquare a b) := by sorry
