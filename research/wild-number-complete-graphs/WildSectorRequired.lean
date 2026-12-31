import WildSectorOrigins
import WildFourDefs

/-!
# Any eleven triples of origins must form a schedule

The edges at the root see every coordinate. The edges between
two teams see every difference. Eleven choices leave no room
for a repeated value in either test.
-/

namespace WildExchange.Sectors.Rows
open Cyclic Pairs WildFour

variable {C : Type*} (F : Factorization Point C) (v : Block → Vector3)
  (uses : ∀ p, ∃ i f, F.mate p = column (v i) f)

include uses in
private theorem edge_at (x y : Point) (d : x ≠ y) : ∃ i j, basic j (v i) x = y := by
  obtain ⟨i,f,e⟩ := uses (F.colour x y)
  have k := (F.edge _ x y d).mp rfl
  rw [e] at k
  exact ⟨i,_,k⟩

include uses in
private theorem values (j : Layer) : Function.Bijective fun i => get (v i) j := by
  apply Finite.surjective_iff_bijective.mp
  intro y
  obtain ⟨i,k,e⟩ := edge_at F v uses none (some (y,j)) (by simp)
  obtain ⟨a,b⟩ := Prod.mk.inj (Option.some.inj e)
  subst k
  exact ⟨i,a⟩

include uses in
private theorem offsets (k l : Layer) (ne : k ≠ l) :
    Function.Bijective fun i => get (v i) l - get (v i) k := by
  apply Finite.surjective_iff_bijective.mp
  intro y
  obtain ⟨i,j,e⟩ := edge_at F v uses (some (0,k)) (some (y,l)) (by simp [ne])
  rw [basic] at e
  by_cases h : k = j
  · subst j
    rw [ite_eq_left rfl] at e
    split_ifs at e
    simp [ne] at e
  rw [ite_eq_right h] at e
  obtain ⟨a,b⟩ := Prod.mk.inj (Option.some.inj e)
  refine ⟨i,?_⟩
  rw [b] at a
  change get (v i) l - get (v i) k = y
  rwa [zero_sub,neg_add_eq_sub] at a

include uses in
theorem necessary : ∃ b c : Row, Compatible b c ∧ ∀ p, ∃ i f, F.mate p = column (point b c i) f := by
  let e := Equiv.ofBijective _ (values F v uses 0)
  let b : Row := fun i => get (v (e.symm i)) 1
  let c : Row := fun i => get (v (e.symm i)) 2
  have top (i : Block) : get (v (e.symm i)) 0 = i := e.apply_symm_apply i
  have part (j : Layer) (ne : (0 : Layer) ≠ j) :
      Function.Injective (fun i => get (v (e.symm i)) j-i) := by
    have a := (offsets F v uses 0 j ne).1.comp e.symm.injective
    simpa only [Function.comp_def,top] using a
  refine ⟨b,c,⟨(values F v uses 1).1.comp e.symm.injective,
    (values F v uses 2).1.comp e.symm.injective,part 1 (by decide),part 2 (by decide),
    (offsets F v uses 1 2 (by decide)).1.comp e.symm.injective⟩,?_⟩
  intro p
  obtain ⟨i,f,h⟩ := uses p
  refine ⟨e i,f,?_⟩
  rw [h,point]
  simp only [b,c,Equiv.symm_apply_apply]
  rfl

end WildExchange.Sectors.Rows
