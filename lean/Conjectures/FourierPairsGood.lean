import Conjectures.FourierPairsFour
import Mathlib.Algebra.Field.ZMod

/-! Identities in characteristic two and uniqueness of short representations. -/

namespace FourierDim.Pairs
open Finset
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]

theorem twice (u : G) : u+u = 0 := by
  have e : (1:ZMod 2)+1 = 0 := by decide
  have h := congrArg (fun y : ZMod 2 => y • u) e
  simpa only [add_smul,one_smul,zero_smul] using h

theorem drop_two (u v : G) : u+(u+v) = v := by rw [← add_assoc,twice,zero_add]

theorem flip (u v : G) : u+v+v = u := by rw [add_assoc,twice,add_zero]

omit [Module (ZMod 2) G] in
theorem swap (z a b : G) : z+a+b = z+b+a := add_right_comm _ _ _

theorem difference (z a b c d : G) : (z+a+b)+(z+c+d) = a+b+c+d := by
  calc
    _ = (z+z)+(a+b+c+d) := by ac_rfl
    _ = _ := by rw [twice,zero_add]

variable [DecidableEq G]
variable {L Q : Finset G} {a b c d u v x y z : G}

def Stable (L Q : Finset G) :=
  ∀ T ⊆ L, T.card ≤ 4 → ∑ i ∈ T, i = ∑ i ∈ Q, i → T = Q

omit [Module (ZMod 2) G] in
theorem quad_sum (sep : separate (a,b,c,d)) : (∑ i ∈ ({a,b,c,d} : Finset G), i) =
    a+b+c+d := by
  change a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d at sep
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := sep
  simp [sum_insert,ab,ac,ad,bc,bd,cd,add_assoc]

omit [Module (ZMod 2) G] [DecidableEq G] in
theorem nonzero (st : Stable L Q) (four : Q.card = 4) : (∑ i ∈ Q, i) ≠ 0 := by
  intro e
  have eq := st ∅ (empty_subset L) (by simp) (by simpa using e.symm)
  rw [← eq] at four
  simp at four

theorem no_pair (st : Stable L Q) (four : Q.card = 4) (hx : x ∈ L) (hy : y ∈ L) :
    x+y ≠ ∑ i ∈ Q, i := by
  intro e
  by_cases h : x = y
  · subst y
    exact nonzero st four (e.symm.trans (twice x))
  have eq := st {x,y} (by simp [insert_subset_iff,hx,hy])
    (by simp [h]) (by simpa [sum_insert,h] using e)
  rw [← eq] at four
  simp [h] at four

end
end FourierDim.Pairs
