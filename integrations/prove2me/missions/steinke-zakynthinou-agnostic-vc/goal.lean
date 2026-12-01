import Definitions.Def_Prove2MeSteinkeZakynthinouFixedPairing

open Prove2MeSteinkeZakynthinouFixedPairing

open scoped BigOperators

theorem Prove2MeSteinkeZakynthinouFixedPairing.fixed_pairing_bounds {X H : Type*} [Nonempty H] (n d : ℕ) (hd : 1 ≤ d) (hn : d ≤ n)
    (predict : H → X → Bool) (hvc : VCBound predict d) :
    ∃ A : Sample n X → PMF H,
      (∀ Z : Pool n X, information A Z ≤ 19712*(d : ℝ)) ∧
      ∀ z : Sample n X,
        (∑' h : H, (A z h).toReal*empiricalError predict z h) ≤
        (⨅ h : H, empiricalError predict z h)+583*Real.sqrt ((d : ℝ)/n) := by sorry
