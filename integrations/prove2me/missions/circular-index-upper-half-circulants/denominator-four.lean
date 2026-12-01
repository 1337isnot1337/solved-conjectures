import Definitions.Def_Prove2MeCircularUpperHalfCirculants

open Prove2MeCircularUpperHalfCirculants

open scoped BigOperators

theorem Prove2MeCircularUpperHalfCirculants.denominator_four :
    let G := Cayley 25 (fun s => (1 ≤ s ∧ s ≤ 3) ∨ (7 ≤ s ∧ s ≤ 12))
    Regular G 18 ∧ Resilient G 18 ∧ circleIndex G = (75 : ℝ)/4 := by sorry
