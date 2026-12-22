import Definitions.Def_Prove2MeDrinfeldStabilization

open Prove2MeDrinfeldStabilization

theorem Prove2MeDrinfeldStabilization.stabilization {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] [IsAlgClosure F K]
    (P : Polynomial F) (hp : Irreducible P) (hm : P.Monic)
    (r d s : ℕ) (hr : 2 ≤ r) (hd : 1 ≤ d) (hdeg : P.natDegree = d)
    (a b : Fin (r+1) → K) (ha : supersingular P a) (hb : supersingular P b)
    (ht : a 0 = b 0) (hz : Polynomial.aeval (a 0) P = 0)
    (hs : (r-1) * (d-1) ≤ s+1) :
    (homSpace (Fintype.card F) s a b).ncard =
      (Fintype.card F) ^ (r * (s+1) - r * (r-1) * (d-1) / 2) := by sorry
