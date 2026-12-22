import Definitions.Def_Prove2MeRainbowTriangles

open Prove2MeRainbowTriangles

theorem Prove2MeRainbowTriangles.disjoint_triangles (d : ℕ) (hd : 104 ≤ d)
    (c : V d → V d → Fin 6) (hc : balanced d c) :
    ∃ x : Fin 6 ↪ V d,
      palette c (x 0) (x 1) (x 2) ∪ palette c (x 3) (x 4) (x 5) = Finset.univ := by sorry
