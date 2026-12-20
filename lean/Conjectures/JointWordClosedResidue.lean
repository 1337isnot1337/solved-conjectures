import Conjectures.JointWordArcResidue

/-! A closed class may include many cycles. Moving the endpoint
only needs their length residues. There is no condition on the number
of small cycles inside the class. -/

namespace FerayNonpower.Joint

open Finset Equiv Equiv.Perm FerayConjugatePowerWord.Mixture FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

variable {m N : ℕ} {R : Perm (Fin (N+1))} {x u y p t : Fin (N+1)}

theorem outside_length (hxy : ¬ R.SameCycle x y) (hp : ¬ R.SameCycle x p) :
    cycleLength (R * swap x y) p =
      if R.SameCycle y p then cycleLength R x + cycleLength R y else cycleLength R p := by
  split
  next h =>
    have hp' := (merged_union hxy p).mpr (Or.inr h)
    have he := split_length_add (show x ≠ y from fun h => hxy (by rw [h]))
      (merged_pair hxy)
    rw [mul_assoc,swap_mul_self,mul_one] at he
    rw [length_within _ _ hp',he]
  next h =>
    unfold cycleLength
    exact congrArg Finset.card (filter_congr fun k _ => iff_of_eq (congrFun (merged_external hxy hp h) k))

theorem closed_residue {S : Set (Fin (N+1))} (hr : ∀ z ∈ S, R z ∈ S)
    (hx : x ∈ S) (hu : u ∈ S) (hy : y ∉ S) (hp : p ∉ S)
    (he : (cycleLength R x : ZMod m) = cycleLength R u) :
    (cycleLength (R * swap x y) p : ZMod m) = cycleLength (R * swap u y) p := by
  have inside {a b} (ha : a ∈ S) (h : R.SameCycle a b) : b ∈ S := by
    obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => exact ha
    | succ k ih => rw [pow_succ',mul_apply]; exact hr _ ih
  rw [outside_length (mt (inside hx) hy) (mt (inside hx) hp),
    outside_length (mt (inside hu) hy) (mt (inside hu) hp)]
  split
  · rw [Nat.cast_add,Nat.cast_add,he]
  · rfl


end
end FerayNonpower.Joint
