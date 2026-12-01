import Definitions.Def_Prove2MeAbelianCoverPowerCycles

open Prove2MeAbelianCoverPowerCycles

open scoped BigOperators

theorem Prove2MeAbelianCoverPowerCycles.sharp_nineteen_sheets :
    ∃ w : Fin 5 → Fin 5 → ZMod 19, ∃ hw : AntisymmetricVoltage w,
      (cover w hw).Connected ∧ ∀ x : Fin 5 × ZMod 19, ∀ p : (cover w hw).Walk x x,
        p.IsCycle → p.length≠4 ∧ p.length≠8 ∧ p.length≠16 := by sorry
