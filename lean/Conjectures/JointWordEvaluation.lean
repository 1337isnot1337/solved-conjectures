import Conjectures.JointWordSameRoot
import Mathlib.GroupTheory.FreeGroup.Basic

/-! The sampler uses one permutation per target letter. With the positive
letter as target, each step is the inverse of its free-group evaluation.
The left multiplication in a walk then gives the inverse of the product. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

/-- Rename the input tuple once, simultaneously for every output. -/
def inputTuple (α V : Type) :
    ({a : α × Bool // a.2 = true} → Perm V) ≃ (α → Perm V) where
  toFun g x := g ⟨(x,true),rfl⟩
  invFun g x := g x.val.1
  left_inv g := by
    funext a
    exact congrArg g (Subtype.ext (Prod.ext rfl a.property.symm))
  right_inv _ := rfl

namespace Circuits

variable {α I V : Type} {c : Circuits I (α × Bool)}
    (ht : ∀ a, (c.flip a).2 = !a.2)
    (hf : ∀ a, (c.flip a).1 = a.1)
    (g : {a : α × Bool // a.2 = true} → Perm V)

include hf in
theorem follow_letter (a : α × Bool) :
    follow (target := Prod.snd) ht g a =
      (FreeGroup.lift (inputTuple α V g) (FreeGroup.mk [a]))⁻¹ := by
  rcases a with ⟨x,_|_⟩
  · simp only [follow, Bool.false_eq_true, ↓reduceDIte, FreeGroup.lift_mk,
      List.map_singleton, List.prod_singleton, Bool.cond_false, inv_inv]
    apply congrArg g
    exact Subtype.ext (Prod.ext (hf _) (ht _))
  · rw [follow_target (target := Prod.snd) ht g ⟨(x,true),rfl⟩]
    simp [inputTuple, FreeGroup.lift_mk, Perm.inv_def]

include hf in
theorem walk_lift (i : I) (L : List (α × Bool))
    (h : ∀ k (hk : k < L.length), c.forward i k = L[k]) :
    walk (target := Prod.snd) ht g i L.length =
      (FreeGroup.lift (inputTuple α V g) (FreeGroup.mk L))⁻¹ := by
  suffices ∀ n, n ≤ L.length → walk (target := Prod.snd) ht g i n =
      (FreeGroup.lift (inputTuple α V g) (FreeGroup.mk (L.take n)))⁻¹ by
    simpa using this L.length le_rfl
  intro n
  induction n with
  | zero => simp [walk, FreeGroup.lift_mk]
  | succ n ih =>
    intro hn
    rw [walk, ih (by omega), h n hn, follow_letter ht hf,
      List.take_succ_eq_append_getElem hn, ← FreeGroup.mul_mk, map_mul, mul_inv_rev]

include hf in
theorem walk_sameRoot (i : I) (L : List (α × Bool))
    (h : ∀ k (hk : k < L.length), c.forward i k = L[k])
    {w : FreeGroup α} {d : ℕ} (hw : SameRoot w (FreeGroup.mk L ^ d)) :
    SameRoot (FreeGroup.lift (inputTuple α V g) w)
      (walk (target := Prod.snd) ht g i L.length ^ d) := by
  rw [walk_lift ht hf g i L h, inv_pow, ← map_pow]
  exact (hw.image _).reverse

end Circuits

end
end FerayNonpower.Joint
