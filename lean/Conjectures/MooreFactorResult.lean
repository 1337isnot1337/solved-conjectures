import Conjectures.MooreFactorPoly

namespace MooreGap.Factor
open Polynomial
noncomputable section

/-- Group all roots by factor, retaining the multiplicity of each factor. -/
theorem split {p : ℤ[X]} (hm : p.Monic) (sp : (p.map (Int.castRingHom ℝ)).Splits) :
    ∃ T : Multiset (Finset ℝ), (∀ S ∈ T, Valid S) ∧
      (p.map (Int.castRingHom ℝ)).roots = (T.map Finset.val).sum := by
  obtain ⟨T,hT,_,roots⟩ := decompose hm sp
  refine ⟨T.map Prod.snd,?_,?_⟩
  · intro S hs
    obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp hs
    exact (hT q hq).valid
  · rw [Multiset.map_map]
    exact roots

end
end MooreGap.Factor
