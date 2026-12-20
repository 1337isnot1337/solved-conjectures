import Conjectures.UlamLowShape
import Conjectures.UlamMomentPermute

namespace Ulam.Low
open Finset Function PCF Moment UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n k : ℕ} {S : Fin k → Side n} {H : Fin k → System (Fin n)}

theorem glue (i : Fin k) (part : ∀ i, Partite (S i))
    (sub : ∀ i, ∀ e ∈ S i, edge e ∈ H i)
    {ω : Alignment n k} {J : Finset (Tuple S)} (m : J ⊆ winners S ω)
    (good : ∀ i, Set.InjOn (fun x : Tuple S => (x i).val 1) ↑J) :
    ∃ F, Piece H F ∧ F.card = J.card := by
  let a (i : Fin k) (x : ↥J) := (x.val i).val
  have mem (i) (x : ↥J) : a i x ∈ S i := (x.val i).property
  have inj (i : Fin k) : Injective (fun x => a i x 1) :=
    fun x y e => Subtype.ext (good i x.property y.property e)
  have win (x : ↥J) : wins x.val ω := (mem_filter.mp (m x.property)).2
  have eq (j : Fin k) (x y : ↥J) (v : Fin 3) :
      a i x v = a i y v ↔ a j x v = a j y v := by
    fin_cases v
    · exact (equal_x (win x) (win y) i).trans (equal_x (win x) (win y) j).symm
    · exact (inj i).eq_iff.trans (inj j).eq_iff.symm
    exact (equal_z (win x) (win y) i).trans (equal_z (win x) (win y) j).symm
  refine ⟨univ.image (fun x => edge (a i x)),?_,?_⟩
  · intro j
    obtain ⟨p,hp⟩ := map_coordinates (part i) (part j) (a i) (a j) (mem i) (mem j) (eq j)
    refine ⟨p,?_⟩
    intro e he
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    rw [hp]
    exact sub j _ (mem j x)
  have g : Injective (fun x => edge (a i x)) := fun x y e =>
    inj i (congrFun (Pairs.edge_inj (part i) (mem i x) (mem i y) e) 1)
  rw [card_image_of_injective _ g,card_univ,Fintype.card_coe]

end
end Ulam.Low
