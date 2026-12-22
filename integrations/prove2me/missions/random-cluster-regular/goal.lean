import Definitions.Def_Prove2MeRegularTutte

open Filter
open scoped Classical Topology

open Prove2MeRegularTutte

theorem Prove2MeRegularTutte.universal_limit (d : ℕ) (hd : 2 ≤ d) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    ∃ t : ℝ, ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))),
      Tendsto n atTop atTop → (∀ i v, (G i).degree v = d) →
      (∀ L : ℕ, Tendsto (fun i => shortFraction (G i) L) atTop (𝓝 0)) →
      Tendsto (fun i => tutteValue (G i) x y ^ (1 / (n i : ℝ))) atTop (𝓝 t) := by sorry
