import Definitions.Def_Prove2MeBlazsikLemonsRainbowBlocks

open Prove2MeBlazsikLemonsRainbowBlocks

open scoped BigOperators

theorem Prove2MeBlazsikLemonsRainbowBlocks.rainbow_blocks {V : Type*} [Fintype V] [DecidableEq V] (b : ℕ) (hb : 2 ≤ b)
    (F P : Finset (Finset V))
    (hs : ∀ e ∈ F, 2 ≤ e.card)
    (hi : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → (e ∩ f).card ≠ 1)
    (hP : EqualPartition b P) :
    ∃ c : V → Fin b, (∀ e ∈ F, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v) ∧
      ∀ B ∈ P, Function.Bijective (fun u : (B : Set V) => c u.val) := by sorry
