import Definitions.Def_Prove2MeDvoretzkyErdosSeries

open Filter Topology Prove2MeDvoretzkyErdosSeries

theorem Prove2MeDvoretzkyErdosSeries.distinct_integer_frequencies
    (a : ℕ → ℂ) (freq : ℕ → ℤ) (hinj : Function.Injective freq)
    (hzero : Tendsto a atTop (𝓝 0))
    (hdiv : Tendsto (prefixEnergy (fun k => ‖a k‖)) atTop atTop)
    (hsmall : sublogEnergy (fun k => ‖a k‖)) :
    ∀ᵐ ω ∂fairBits, fullFibers a freq ω := by sorry
