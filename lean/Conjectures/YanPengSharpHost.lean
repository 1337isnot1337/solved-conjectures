import Conjectures.YanPengSharpParts
import Conjectures.YanPengSparsePerfection.Lagrange

/-! Keep precisely those r-sets that are not contained in one part. -/

namespace YanPengSparsePerfection
namespace Sharp
open Finset

variable {r t h m n : ℕ} {U K : Finset (Fin t)}

def within (r h m : ℕ) : Finset (Finset (Fin (h*m))) :=
  univ.biUnion (fun i => (part h m i).powersetCard r)

def host (r h m : ℕ) : Finset (Finset (Fin (h*m))) :=
  complete r (h*m) \ within r h m

theorem host_uniform (r h m : ℕ) : IsUniform r (host r h m) :=
  fun e he => complete_uniform r _ e (mem_sdiff.mp he).1

theorem host_cross {e : Finset (Fin (h*m))} (he : e ∈ host r h m) (i : Fin h) :
    ¬ e ⊆ part h m i := by
  intro sub
  exact (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨i,mem_univ _,
    mem_powersetCard.mpr ⟨sub,host_uniform r h m e he⟩⟩)

theorem within_card (r h m : ℕ) : (within r h m).card ≤ h * m.choose r := by
  unfold within
  refine card_biUnion_le.trans ?_
  simp [card_powersetCard,part_card]

end Sharp
end YanPengSparsePerfection
