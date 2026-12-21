import Conjectures.CagePrimeCount

/-! Exact target multiplicities for the prime half-girth 257. -/

namespace MooreGap.Cage.Prime
open Polynomial
noncomputable section

theorem exact_hits {p : ℤ[X]} {R : Multiset ℝ} {z : ℕ}
    (hm : p.Monic) (sp : (p.map (Int.castRingHom ℝ)).Splits)
    (hr : (p.map (Int.castRingHom ℝ)).roots = R) (_hz : 2 ≤ z)
    (i j : Fin 256) :
    R.count (Real.sqrt z * Roots.alpha i) + R.count (-(Real.sqrt z * Roots.alpha i)) =
      R.count (Real.sqrt z * Roots.alpha j) + R.count (-(Real.sqrt z * Roots.alpha j)) := by
  obtain ⟨T,hT,_,hR⟩ := Factor.decompose hm sp
  rw [← hr,hR]
  exact count_family T hT (squared z i j)

end
end MooreGap.Cage.Prime
