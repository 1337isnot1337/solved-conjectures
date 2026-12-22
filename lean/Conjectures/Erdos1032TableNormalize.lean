import Conjectures.Erdos1032TablePoint

namespace Erdos1032.Table
open Finset Function
open scoped Classical
noncomputable section

variable {S : Type} {f : (S → Fin 3) → Fin 3}

theorem normalize [Fintype S] [Nonempty S] (f : (S → Fin 3) → Fin 3)
    (proper : ∀ p q, (∀ i, p i ≠ q i) → f p ≠ f q) :
    ∃ σ : Equiv.Perm (Fin 3), ∃ i, ∀ p, f p = σ (p i) := by
  let g (a : Fin 3) := f (fun _ => a)
  have hi : Injective g := fun _ _ h => by
    by_contra ne
    exact proper _ _ (fun _ => ne) h
  let σ := Equiv.ofBijective g (Fintype.bijective_iff_injective_and_card g |>.mpr ⟨hi,rfl⟩)
  let F (p : S → Fin 3) := σ.symm (f p)
  have h : Proper F := fun p q e => σ.symm.injective.ne (proper p q e)
  obtain ⟨i,b⟩ := point F h (fun a => σ.symm_apply_apply a)
  exact ⟨σ,i,fun p => σ.symm.injective ((b p).trans (σ.symm_apply_apply _).symm)⟩

end
end Erdos1032.Table
