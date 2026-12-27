import Definitions.Def_Prove2MeDvoretzkyErdosSeries

open Filter Topology Prove2MeDvoretzkyErdosSeries

theorem Prove2MeDvoretzkyErdosSeries.explicit_majorant
    (c : ℕ → ℝ) (hpos : ∀ k, 0 < c k) (hmono : Antitone c)
    (hzero : Tendsto c atTop (𝓝 0)) (hsmall : sublogEnergy c) :
    (∀ k, c k < majorant c k) ∧ StrictAnti (majorant c) ∧
    Tendsto (majorant c) atTop (𝓝 0) ∧
    Tendsto (prefixEnergy (majorant c)) atTop atTop ∧
    (∀ᵐ ω ∂fairBits,
      fullFibers (fun k => (majorant c k : ℂ)) positivePowers ω ∧
      (Tendsto (prefixEnergy c) atTop atTop →
        fullFibers (fun k => (c k : ℂ)) positivePowers ω)) := by sorry
