import Definitions.Def_Prove2MeLaplacianDiameter

open Prove2MeLaplacianDiameter

open scoped BigOperators

theorem Prove2MeLaplacianDiameter.spectral_count (n d c : ℕ) (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (diameter : G.diam = d) (hc : c ≤ d - 2) (hd : max 2 c ≤ d)
    (hn : d ≤ n - 2 - c) :
    countSpectrum G ((n : ℝ) - d + 2 - c) n ≤ n - d + c := by sorry
