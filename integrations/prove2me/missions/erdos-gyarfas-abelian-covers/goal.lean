import Definitions.Def_Prove2MeAbelianCoverPowerCycles

open Prove2MeAbelianCoverPowerCycles

open scoped BigOperators

theorem Prove2MeAbelianCoverPowerCycles.power_cycle_at_most_32 (A : Type*) [AddCommGroup A] (w : Fin 5 → Fin 5 → A) (hw : AntisymmetricVoltage w) :
    ∃ x : Fin 5 × A, ∃ p : (cover w hw).Walk x x,
      p.IsCycle ∧ (p.length=4 ∨ p.length=8 ∨ p.length=16 ∨ p.length=32) := by sorry
