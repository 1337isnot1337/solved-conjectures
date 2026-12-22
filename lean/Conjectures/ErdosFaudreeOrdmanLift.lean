import Conjectures.ErdosFaudreeOrdmanStars
import Conjectures.ErdosFaudreeOrdmanColours
import Mathlib.Tactic.LinearCombination

/-! Replace each occurrence of a clique by one copy per seed.
The two endpoint labels first recover the occurrence and then
recover its seed. This is an exact decomposition of the edges
between distinct base vertices. -/

namespace ErdosFaudreeOrdmanRectangle.Lift
open Finset
open scoped Classical
noncomputable section

variable {V A F : Type} [Fintype V] [LinearOrder V] [Fintype A] [Field F] [Fintype F]

def copy (node : Sym2 V ↪ F) (K : A → Finset V) (a : A) (z : Seed V F)
    (u w : V) : F := read node z u w + offset K a u w

theorem copy_difference (node : Sym2 V ↪ F) (K : A → Finset V) (a : A)
    (z : Seed V F) (u v : V) :
    copy node K a z u v - copy node K a z v u =
      offset K a u v - offset K a v u := by
  unfold copy
  rw [read_swap node z v u,add_sub_add_left_eq_sub]

theorem copy_iff (node : Sym2 V ↪ F) (K : A → Finset V) (a : A) (z : Seed V F)
    (u : V) (x : V → F) :
    copy node K a z u = x ↔ read node z u = fun w => x w - offset K a u w := by
  simp only [funext_iff,copy,eq_sub_iff_add_eq]

theorem lift_pair (node : Sym2 V ↪ F) (K : A → Finset V) {u v : V} (ne : u ≠ v)
    (size : (fibre K u v).card = Fintype.card F) (x y : V → F) :
    ∃! t : A × Seed V F, (u ∈ K t.1 ∧ v ∈ K t.1) ∧
      copy node K t.1 t.2 u = x ∧ copy node K t.1 t.2 v = y := by
  obtain ⟨a,⟨ha,eq⟩,uniq⟩ := colour K ne size (x v - y u)
  let r (i : V) (l : V → F) := fun w => l w - (offset K a i w : F)
  have agree : r u x v = r v y u := by
    unfold r
    linear_combination -eq
  obtain ⟨z,⟨hu,hv⟩,only⟩ := interpolate node ne (r u x) (r v y) agree
  refine ⟨(a,z),⟨ha,(copy_iff _ _ _ _ _ _).mpr hu,(copy_iff _ _ _ _ _ _).mpr hv⟩,?_⟩
  rintro ⟨b,w⟩ ⟨hb,hx,hy⟩
  change copy node K b w u = x at hx
  change copy node K b w v = y at hy
  have ab := copy_difference node K b w u v
  rw [hx,hy] at ab
  have e : b = a := uniq b ⟨hb,ab.symm⟩
  subst b
  exact Prod.ext rfl (only w ⟨(copy_iff _ _ _ _ _ _).mp hx,(copy_iff _ _ _ _ _ _).mp hy⟩)

end
end ErdosFaudreeOrdmanRectangle.Lift
