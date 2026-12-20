import Conjectures.JointWordMovingRows

/-! Refine a thin block coloring by one bit and a phase. The same
permutation of this alphabet works at every degree and on every
circuit. Keep collision tests on the original blocks. -/

namespace FerayNonpower.Joint

open Finset Equiv Equiv.Perm FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {C : Type*} {N m : ℕ} {W : Perm (Fin (N+1))}
  {c : Fin (N+1) → C} {f : Fin (N+1) → ZMod m}

abbrev Ink (C : Type*) (m : ℕ) := C × Bool × ZMod m

def dyed (W : Perm (Fin (N+1))) (c : Fin (N+1) → C) (f : Fin (N+1) → ZMod m)
    (z : Fin (N+1)) : Ink C m := (c z, decide (Sealed W c (c z)), f z)

def inkTwist (C : Type*) (m : ℕ) : Perm (Ink C m) where
  toFun z := (z.1,z.2.1,z.2.2 + (if z.2.1 then 0 else 1))
  invFun z := (z.1,z.2.1,z.2.2 - (if z.2.1 then 0 else 1))
  left_inv z := by simp only [add_sub_cancel_right]
  right_inv z := by simp only [sub_add_cancel]

theorem Tracks.step (h : Tracks W c f) (k) (hk : c (W k) = c k) :
    dyed W c f (W k) = inkTwist C m (dyed W c f k) := by
  change (c (W k),decide (Sealed W c (c (W k))),f (W k)) =
    (c k,decide (Sealed W c (c k)),f k + if decide (Sealed W c (c k)) then 0 else 1)
  rw [hk]
  by_cases hs : Sealed W c (c k)
  · have he : W.SameCycle k (W k) := sameCycle_apply_right.mpr .rfl
    rw [h.closed _ (by rwa [hk]),h.closed k hs,length_within W k he]
    simp [hs]
  simp [hs,h.arc k hs hk]

theorem dyed_match {J : Type*} {x u : J → Fin (N+1)}
    (he : dyed W c f ∘ x = dyed W c f ∘ u) :
    c ∘ x = c ∘ u ∧ f ∘ x = f ∘ u :=
  ⟨funext fun i => congrArg Prod.fst (congrFun he i),
    funext fun i => congrArg (fun t => t.2.2) (congrFun he i)⟩


end
end FerayNonpower.Joint
