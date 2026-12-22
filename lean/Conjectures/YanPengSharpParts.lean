import Conjectures.YanPengSparsePerfection.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! Partition the host into h groups of equal size m. -/

namespace YanPengSparsePerfection
namespace Sharp
open Finset

variable {r t h m n : ℕ} {U K : Finset (Fin t)}

def part (h m : ℕ) (i : Fin h) : Finset (Fin (h*m)) :=
  univ.image (fun j : Fin m => finProdFinEquiv (i,j))

theorem part_mem {i : Fin h} {v : Fin (h*m)} :
    v ∈ part h m i ↔ (finProdFinEquiv.symm v).1 = i := by
  constructor
  · intro e
    obtain ⟨j,_,rfl⟩ := mem_image.mp e
    rw [Equiv.symm_apply_apply]
  intro eq
  refine mem_image.mpr ⟨(finProdFinEquiv.symm v).2,mem_univ _,?_⟩
  rw [← eq,Prod.mk.eta,Equiv.apply_symm_apply]

theorem part_card (h m : ℕ) (i : Fin h) : (part h m i).card = m := by
  have inj : Function.Injective (fun j : Fin m => finProdFinEquiv (i,j)) :=
    fun _ _ e => (Prod.mk.inj (finProdFinEquiv.injective e)).2
  rw [part,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

end Sharp
end YanPengSparsePerfection
