import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Sym.Card

/-! A clone of u has one field coordinate for each base vertex.
Two stars have exactly one common coordinate, indexed by their edge.
Interpolation on the union recovers the unique polynomial for any
consistent pair of clones. -/

namespace ErdosFaudreeOrdmanRectangle.Lift
open Finset Polynomial
open scoped Classical
noncomputable section

variable {V F : Type} [Fintype V] [Field F]

def star (u : V) : Finset (Sym2 V) := univ.image fun v => s(u,v)

theorem mem_star {u : V} {e : Sym2 V} : e ∈ star u ↔ ∃ v, s(u,v) = e := by
  simp [star]

theorem star_card (u : V) : (star u).card = Fintype.card V := by
  unfold star
  rw [card_image_of_injective, card_univ]
  intro i j eq
  rcases Sym2.eq_iff.mp eq with h|h
  · exact h.2
  exact h.2.trans h.1

theorem star_inter {u v : V} (ne : u ≠ v) :
    star u ∩ star v = {s(u,v)} := by
  ext e
  rw [mem_inter,mem_star,mem_star,mem_singleton]
  constructor
  · rintro ⟨⟨i,rfl⟩,j,eq⟩
    rcases Sym2.eq_iff.mp eq with h|h
    · exact (ne h.1.symm).elim
    rw [h.1]
  rintro rfl
  exact ⟨⟨v,rfl⟩,u,Sym2.eq_swap⟩

def width (V : Type) [Fintype V] := 2 * Fintype.card V - 1

theorem width_eq {u v : V} (ne : u ≠ v) :
    width V = (star u ∪ star v).card := by
  have h := card_union_add_card_inter (star u) (star v)
  rw [star_inter ne,card_singleton,star_card,star_card] at h
  unfold width
  omega

abbrev Seed (V F : Type) [Fintype V] [Field F] := ↥(degreeLT F (width V))

def read (node : Sym2 V ↪ F) (z : Seed V F) (u v : V) := z.val.eval (node s(u,v))

theorem read_swap (node : Sym2 V ↪ F) (z : Seed V F) (u v : V) :
    read node z u v = read node z v u := by
  unfold read
  rw [Sym2.eq_swap]

theorem distinguish (node : Sym2 V ↪ F) {u v : V} (ne : u ≠ v) {z w : Seed V F}
    (hu : read node z u = read node w u) (hv : read node z v = read node w v) :
    z = w := by
  apply Subtype.ext
  have dz := mem_degreeLT.mp z.property
  have dw := mem_degreeLT.mp w.property
  conv at dz => rhs; rw [width_eq ne]
  conv at dw => rhs; rw [width_eq ne]
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq _ node.injective.injOn dz dw ?_
  intro e he
  rcases mem_union.mp he with h|h
  · obtain ⟨i,rfl⟩ := mem_star.mp h
    exact congrFun hu i
  obtain ⟨i,rfl⟩ := mem_star.mp h
  exact congrFun hv i

theorem interpolate (node : Sym2 V ↪ F) {u v : V} (ne : u ≠ v)
    (x y : V → F) (h : x v = y u) :
    ∃! z : Seed V F, read node z u = x ∧ read node z v = y := by
  let r : Sym2 V → F := Sym2.lift ⟨fun i j =>
    if i = u then x j else if j = u then x i else
    if i = v then y j else if j = v then y i else 0, by
      intro i j
      by_cases hi : i = u
      · subst i
        by_cases hj : j = u <;> simp [hj]
      by_cases hj : j = u
      · simp [hi,hj]
      by_cases hi' : i = v <;> by_cases hj' : j = v <;> simp [hi,hj,hi',hj']⟩
  let t := star u ∪ star v
  have inj : Set.InjOn node t := node.injective.injOn
  let z : Seed V F := ⟨Lagrange.interpolate t node r,mem_degreeLT.mpr
    (by rw [width_eq ne]; exact Lagrange.degree_interpolate_lt r inj)⟩
  have val (i j : V) (m : s(i,j) ∈ t) : read node z i j = r s(i,j) :=
    Lagrange.eval_interpolate_at_node r inj m
  have hu : read node z u = x := by
    funext j
    rw [val u j (mem_union_left _ (mem_star.mpr ⟨j,rfl⟩))]
    simp [r]
  have hv : read node z v = y := by
    funext j
    rw [val v j (mem_union_right _ (mem_star.mpr ⟨j,rfl⟩))]
    by_cases hj : j = u <;> simp [r,ne.symm,hj,h]
  exact ⟨z,⟨hu,hv⟩,fun _ a => distinguish node ne (a.1.trans hu.symm) (a.2.trans hv.symm)⟩

theorem seed_size [Fintype F] (node : Sym2 V ↪ F) {u v : V} (ne : u ≠ v) :
    ∃ _ : Fintype (Seed V F), Fintype.card (Seed V F) * Fintype.card F =
      Fintype.card (V → F) ^ 2 := by
  let t := star u ∪ star v
  have sz : width V = t.card := width_eq ne
  have e : Nonempty (Seed V F ≃ (↥t → F)) := by
    unfold Seed
    rw [sz]
    exact ⟨(Lagrange.funEquivDegreeLT (show Set.InjOn node t from node.injective.injOn)).toEquiv⟩
  obtain ⟨e⟩ := e
  let inst : Fintype (Seed V F) := Fintype.ofEquiv _ e.symm
  refine ⟨inferInstance,?_⟩
  rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,
    ← pow_succ,← pow_mul]
  have hv : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  congr 1
  unfold width at sz
  omega

end
end ErdosFaudreeOrdmanRectangle.Lift
