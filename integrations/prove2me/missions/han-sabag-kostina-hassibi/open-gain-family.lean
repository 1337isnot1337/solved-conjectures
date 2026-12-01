import Definitions.Def_Prove2MeHanSabagRationalTwoModeGap

open Prove2MeHanSabagRationalTwoModeGap

open scoped BigOperators

theorem Prove2MeHanSabagRationalTwoModeGap.open_gain_family (h : ℝ) (hp : 0 < h) (hl : (1360 : ℝ)/567 < h^2) (hu : h^2 < (4675 : ℝ)/1296) :
    Feasible (gains h) (witnessPower h) witnessEncoder ∧
    power (witnessPower h) < sInf {r | ∃ p γ, Feasible (gains h) p γ ∧ Sparse γ ∧ r=power p} := by sorry
