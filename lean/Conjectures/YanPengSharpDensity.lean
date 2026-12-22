import Conjectures.YanPengSharpUniform

namespace YanPengSparsePerfection
namespace Sharp
open Finset

variable {r t h m n : ℕ} {U K : Finset (Fin t)}

theorem lagrangian_le_one {G : Finset (Finset (Fin n))} (hG : IsUniform r G) :
    lagrangian r G ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with e|p
  · subst n
    have empty : simplex (Fin 0) = ∅ := by ext; simp [simplex]
    simp [lagrangian,empty]
  have : Nonempty (Fin n) := ⟨⟨0,p⟩⟩
  obtain ⟨x,hx,_,eq⟩ := exists_maximizer r G
  rw [eq]
  refine (lagPoly_le_complete hG hx.1).trans ?_
  rw [← injSum_eq]
  exact injSum_le_one _ hx.1 hx.2

theorem density_lower {F : Finset (Finset (Fin t))} {G : Finset (Finset (Fin n))}
    (hG : IsUniform r G) (free : ¬ Embeds F G) :
    lagrangian r G ≤ lagrangianDensity r t F := by
  unfold lagrangianDensity
  refine le_csSup ?_ ?_
  · refine ⟨1,?_⟩
    rintro x ⟨n,G,hG,_,rfl⟩
    exact lagrangian_le_one hG
  exact ⟨n,G,hG,free,rfl⟩

end Sharp
end YanPengSparsePerfection
