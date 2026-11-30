import Mathlib

namespace Prove2MeCirculantPermanents

def circulant (p : ℕ) (S : Finset (Fin p)) : Matrix (Fin p) (Fin p) ℕ := by
  classical
  exact fun i j => if ∃ s ∈ S, (i.val+s.val) % p = j.val then 1 else 0

noncomputable def permanentValues (p : ℕ) : Finset ℕ := by
  classical
  exact (Finset.univ.powerset : Finset (Finset (Fin p))).image
    (fun S => Matrix.permanent (circulant p S))

end Prove2MeCirculantPermanents
