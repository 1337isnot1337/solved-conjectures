import Definitions.Def_Prove2MeHanSabagRationalTwoModeGap

open Prove2MeHanSabagRationalTwoModeGap

open scoped BigOperators

theorem Prove2MeHanSabagRationalTwoModeGap.exact_rational_gap :
    let h := gains (7/4)
    let p := witnessPower (7/4)
    Feasible h p witnessEncoder ∧ power p=23825/22491 ∧
    IsGLB {r | ∃ p' γ, Feasible h p' γ ∧ Sparse γ ∧ r=power p'} (481/441 : ℝ) ∧
    power p < 481/441 := by sorry
