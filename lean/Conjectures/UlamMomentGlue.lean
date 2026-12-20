import Conjectures.UlamMomentEmbeds
import Conjectures.UlamMomentFresh

namespace Ulam.Moment
open Finset Function
open scoped Classical
noncomputable section

variable {n r K k : ℕ}

open UnavoidablePartite UnavoidableBranching

/-- Common X and Z permutations and a Y-injection on the selected rows
suffice for a single relabelling into each of the original systems. -/
theorem witness_glue {H : Fin k → System (Fin n)} (i : Fin k) (j : Fin K → Fin k)
    (cover : ∀ l, l = i ∨ ∃ a, j a = l) (S : Fin k → Finset (Fin 3 → Fin n))
    (part : ∀ l, Partite (S l)) (sub : ∀ l, ∀ e ∈ S l, edge e ∈ H l)
    {D : Finset (Fin n)} {f : Fin n → Fin K → Fin n} {ω : Alignment n K} {r : Fin n → ℕ}
    (good : Consistent (fun y => Witness (row (S i) y) (fun a => row (S (j a))) (r y) ω) D f) :
    ∃ F, Piece H F ∧ F.card = ∑ y ∈ D, r y := by
  choose a ha ord ht using fun y : ↥D => good.legal _ y.property
  have hs (e : Slot D r) : source (m:=r) a e ∈ S i := mem_row.mp (ha e.1 e.2)
  refine ⟨_,?_,source_card (m:=r) (part i) a ord hs⟩
  intro l
  rcases cover l with rfl|⟨u,rfl⟩
  · refine ⟨Equiv.refl _,?_⟩
    intro x hx
    obtain ⟨e,_,rfl⟩ := mem_image.mp hx
    simpa using sub _ _ (hs e)
  obtain ⟨p,hp⟩ := map_rows (m:=r) (part i) (part (j u)) a hs (ω u) (fun y => f y u)
    (good.injective u) (fun y m => ht y u m)
  refine ⟨p,?_⟩
  intro x hx
  obtain ⟨e,_,rfl⟩ := mem_image.mp hx
  obtain ⟨z,hz,h⟩ := mem_image.mp (hp e)
  rw [← h]
  exact sub _ _ hz

end
end Ulam.Moment
