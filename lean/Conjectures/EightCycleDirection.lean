import Conjectures.EightCycleMatch
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Torsion.Field

namespace EightCycle.Copies
open Finset
noncomputable section

open scoped Classical
open Function
variable {I J F S U V : Type*} {m n k q D B r t : ℕ}


variable [Field F]

theorem direction [Fintype F] [AddCommGroup V] [Module F V] [Module.IsTorsionFree F V]
    [Fintype V] {A : Finset V} {Z : V} (hz : Z ≠ 0)
    (ha : Fintype.card V < Fintype.card F * A.card) :
    ∃ X ∈ A, ∃ Y ∈ A, X ≠ Y ∧ ∃ t : F, t ≠ 0 ∧ X-Y = t • Z := by
  have ht : (univ : Finset V).card < ((univ : Finset F) ×ˢ A).card := by
    rwa [card_product,card_univ,card_univ]
  obtain ⟨⟨a,X⟩,hx,⟨b,Y⟩,hy,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to ht
    (f:=fun p => p.2 + p.1 • Z) (fun _ _ => mem_univ _)
  change X+a • Z = Y+b • Z at he
  have hv : X ≠ Y := by
    intro h
    subst Y
    exact hne (Prod.ext (smul_left_injective F hz (add_left_cancel he)) rfl)
  refine ⟨X,(mem_product.mp hx).2,Y,(mem_product.mp hy).2,hv,b-a,?_,?_⟩
  · exact sub_ne_zero.mpr fun h => hv (add_right_cancel (by rwa [h] at he : X+a • Z = Y+a • Z))
  · rw [sub_smul,sub_eq_sub_iff_add_eq_add,add_comm (b • Z)]
    exact he

variable [Fintype J] {T : Finset (Board J S F)} {Z X W : Board I J F}
  {M L : Board J S F}

theorem force_slope {t : F} (ht : t ≠ 0) (hd : X-W = t • Z) (hl : L ∈ T)
    (hu : ∀ L ∈ T, act Z L = act Z M → L = M)
    (he : act X L - act W L = act X M - act W M) : L = M := by
  rw [← act_sub,← act_sub,hd,act_scale,act_scale] at he
  exact hu L hl (smul_right_injective _ ht he)

end
end EightCycle.Copies
