import Definitions.Def_Prove2MeCircularUpperHalfCirculants

open Prove2MeCircularUpperHalfCirculants

open scoped BigOperators

theorem Prove2MeCircularUpperHalfCirculants.uniform_circulant (g : ℕ) (hg : 2 ≤ g) :
    let G := Cayley (6*g+1) (fun s => (1 ≤ s ∧ s ≤ 2*g-2) ∨ s=2*g+1 ∨ s=3*g)
    Regular G (4*g) ∧ Resilient G (4*g) ∧ circleIndex G = (4*g : ℝ)+2/3 := by sorry
