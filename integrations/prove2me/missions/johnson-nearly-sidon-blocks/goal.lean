import Definitions.Def_Prove2MeSignedBlocks

open Filter
open scoped Topology

open Prove2MeSignedBlocks

theorem Prove2MeSignedBlocks.uniform_divergence (r s : ℕ) (hh : 2 ≤ r + s)
    (A : ℕ → Finset ℤ) (hn : Tendsto (fun i => (A i).card) atTop atTop)
    (hmax : Tendsto (fun i => ((signedSet r s (A i)).ncard : ℝ) *
      r.factorial * s.factorial / ((A i).card : ℝ) ^ (r + s)) atTop (𝓝 1)) :
    ∀ B : ℕ, ∀ᶠ i in atTop, ∀ d : ℤ, 0 < d → B < (starts (signedSet r s (A i)) d).ncard := by sorry
