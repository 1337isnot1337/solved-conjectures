import Conjectures.UlamOddGreedyCombine
import Conjectures.UlamOddGreedyForbid

namespace Ulam.Odd.Align.Greedy
open Finset Function Real
open scoped Classical
noncomputable section

variable {d n K k : ℕ} {C t z N E : ℝ} {Q R : System (Fin n)}
    {Y W T U B : Finset (Fin n)} {l : Finset (Fin n) → Finset (Fin n)}
    {F : Fin n → System (Fin n)} {f g : Fin n → Fin n} {y w : Fin n}
    {P : Batch (Fin n)}

theorem append_row (a : Rows d n C t N Q Y F T) (r : Spread d n C t z N E R U l)
    (hy : y ∈ Y) (fresh : y ∉ W) (p : Within Q R l T W P g f)
    (allow : w ∉ forbid R (F y) l P g f) :
    ∃ A g', Within Q R l T (insert y W) A g' f ∧
      A.card = P.card + (clean T (F y) R l w f).card := by
  let g' := Function.update g y w
  let S := single T (F y) R l y w f
  have eq : g' y = w := update_self _ _ _
  have q : Within Q R l T (insert y W) S g' f := one a r hy eq (mem_insert_self _ _) f
  have old (i) (hi : i ∈ P) : i.1.image g' = i.1.image g := by
    obtain ⟨v,hv,m⟩ := p.head _ hi
    have ne : v ≠ y := fun e => fresh (e ▸ hv)
    rw [m,image_singleton,image_singleton,show g' v = g v from update_of_ne ne _ _]
  refine ⟨P ∪ S,g',merge (p.update fresh w) q ?_ ?_ ?_,?_⟩
  · intro i hi j hj
    obtain ⟨e,h,rfl⟩ := mem_image.mp hj
    simp only [image_singleton,eq,old i hi]
    exact (forbidden_clear r a hy allow i hi e h).1
  · intro j hj
    obtain ⟨e,h,rfl⟩ := mem_image.mp hj
    exact (mem_filter.mp h).2.1
  · intro i hi j hj
    obtain ⟨e,h,rfl⟩ := mem_image.mp hj
    simp only [output,image_singleton,eq,old i hi]
    exact (forbidden_clear r a hy allow i hi e h).2
  have dis : Disjoint P S := by
    apply disjoint_left.mpr
    intro i hi h
    obtain ⟨e,_,rfl⟩ := mem_image.mp h
    obtain ⟨v,hv,m⟩ := p.head _ hi
    have k : y = v := singleton_inj.mp m
    exact fresh (k.symm ▸ hv)
  rw [card_union_of_disjoint dis]
  exact congrArg (P.card + ·) (single_card _)

end
end Ulam.Odd.Align.Greedy
