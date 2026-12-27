import GPDualFloor
import GPDual
import GPTwinForce

/-! # A terminal set with a single attachment between its two sides -/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

structure GeoCut (U : Arcs V) (W K : Finset V) (e u : V) : Prop where
  sym : ∀ x y, U x y ↔ U y x
  loopless : ∀ x, ¬ U x x
  dis : Disjoint W K
  sep : ∀ x ∈ W, ∀ y ∈ K, ¬ U x y
  ew : e ∉ W
  ek : e ∉ K
  uk : u ∈ K
  adj : U u e

structure GeoHigh (U : Arcs V) (W K : Finset V) (e u : V) (D : Arcs V) : Prop where
  cut : Bip.State U (insert e (W ∪ K)) D
  edge : D u e
  high : anchoredCap U e (insert e W) + K.card ≤ score D

end GPInterval.Rank.Pair
