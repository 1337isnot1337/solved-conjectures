import Mathlib

namespace Prove2MeAlexanderssonTransportation

def Margins (m k : ℕ) (a : Fin 3 → Fin (m+1) → ℕ) : Prop :=
  (∀ i : Fin 3, (∑ j, a i j)=(if i.val < 2 then k else m*k)) ∧
  (∀ j : Fin (m+1), (∑ i, a i j)=(if j.val=0 then 2*k else k))

noncomputable def dilationCount (m k : ℕ) : ℕ :=
  Set.ncard {a : Fin 3 → Fin (m+1) → ℕ | Margins m k a}

noncomputable def hStar (m : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (2*m+1),
    Polynomial.C (∑ r ∈ Finset.range (j+1),
      (-1 : ℂ)^r*((2*m+1).choose r : ℂ)*(dilationCount m (j-r) : ℂ)) *
      Polynomial.X^j

noncomputable def nonrealMultiplicity (P : Polynomial ℂ) : ℕ := by
  classical
  exact (P.roots.filter (fun z => z.im ≠ 0)).card

end Prove2MeAlexanderssonTransportation
