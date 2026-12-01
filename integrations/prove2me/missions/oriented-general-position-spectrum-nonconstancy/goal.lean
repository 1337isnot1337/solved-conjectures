import Definitions.Def_Prove2MeOrientedGPSpectrum

open Prove2MeOrientedGPSpectrum

open scoped BigOperators

theorem Prove2MeOrientedGPSpectrum.singleton_iff_max_degree_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∀ E F : V → V → Prop, Orientation G E → Orientation G F → gp E=gp F) ↔
    ∀ v u w : V, G.Adj v u → G.Adj v w → u=w := by sorry
