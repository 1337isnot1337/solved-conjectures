import Conjectures.YanPengSharpHost
import Conjectures.YanPengSharpPattern
import Mathlib.Combinatorics.Pigeonhole

namespace YanPengSparsePerfection
namespace Sharp
open Finset

variable {r t h m n : ℕ} {U K : Finset (Fin t)}

theorem forbidden (large : h * (r - 1) < U.card) (K : Finset (Fin t)) (m : ℕ) :
    ¬ Embeds (pattern r U K) (host r h m) := by
  rintro ⟨φ,_,preserves⟩
  let f (v : Fin t) : Fin h := (finProdFinEquiv.symm (φ v)).1
  obtain ⟨i,_,hi⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s:=U) (t:=univ) (f:=f) (n:=r-1) (fun _ _ => mem_univ _)
    (by simpa only [card_univ,Fintype.card_fin] using large)
  obtain ⟨e,he,count⟩ := exists_subset_card_eq
    (s:=U.filter fun x => f x = i) (n:=r) (by omega)
  have edge : e ∈ pattern r U K :=
    mem_union_left _ (mem_powersetCard.mpr ⟨he.trans (filter_subset _ _),count⟩)
  apply host_cross (preserves e edge) i
  intro v hv
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
  exact part_mem.mpr (mem_filter.mp (he hw)).2

end Sharp
end YanPengSparsePerfection
