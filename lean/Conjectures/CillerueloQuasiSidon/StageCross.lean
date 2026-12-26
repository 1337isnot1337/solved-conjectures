import Conjectures.CillerueloQuasiSidon.CrossLayout
import Conjectures.CillerueloQuasiSidon.BoundaryArith

/-!
# Stages and the concrete lower layout of a change of stage

This file connects the marks of a `Stage` of the layout of `exists_stage` (three lower positions, the
secondary position having radix `1` and digit `0`) with the lower part `lowerOf` of `CrossLayout`.

* `Stage.lower_eq`: for such a stage, the packed lower part of a mark is
  `lowerOf rad 2 p P (c + i) (pt m) (fun _ => 0)`, where `c + i` is the global label of the mark;
* `Stage.val_eq_oldVal`, `Stage.val_eq_newVal`: the value of a mark in the forms `oldVal` and
  `newVal` (with `F₂ = 1` and no inserted digit) of `cross_inj`, with steps and shifts indexed by the
  global label.
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

/-- The lower part of a mark of a stage of the layout of `exists_stage`. -/
theorem lower_eq (s : Stage) (p c : ℕ) (hT : s.T = 3) (hL : s.jL = 0) (hA : s.jA = 1)
    (hS : s.jS = 2) (hsec : ∀ i, s.secDig i = 0)
    (hlab : ∀ i, s.labDig i = ptPack p (labelPt (((c + i : ℕ)) : ZMod p))) (m : s.Mk) :
    s.lower m = lowerOf s.rad 2 p s.P (((c + m.1.1 : ℕ)) : ZMod p) (s.pt m) (fun _ => 0) := by
  have h0 : s.digit m 0 = ptPack p (labelPt (((c + m.1.1 : ℕ)) : ZMod p)) := by
    have := s.digit_jL m; rw [hL] at this; rw [this, hlab]
  have h1 : s.digit m 1 = ptPack s.P (s.pt m) := by
    have := s.digit_jA m; rw [hA] at this; exact this
  have h2 : s.digit m 2 = 0 := by
    have := s.digit_jS m; rw [hS] at this; rw [this, hsec]
  unfold lower lowerOf
  refine Eq.trans (congrArg (pack s.rad (s.digit m)) hT) ?_
  simp [pack, h0, h1, h2, lowerDigits]

/-- The value of a mark of an older stage in the form `oldVal` of `cross_inj`, with the steps and
shifts indexed by the global label `c + i`. -/
theorem val_eq_oldVal (s : Stage) (c : ℕ) (m : s.Mk) :
    s.val m = oldVal s.U₂ s.Aq (fun g => s.step (g - c)) (fun g w => s.shift (g - c)  w)
      (c + m.1.1) m.2.1 m.2.2.1 (s.lower m) := by
  simp [val, markVal, oldVal]

/-- The value of a mark of a younger stage in the form `newVal` of `cross_inj`, with `F₂ = 1` and
no inserted digit. -/
theorem val_eq_newVal (s : Stage) (c : ℕ) (m : s.Mk) :
    s.val m = newVal s.U₂ 1 s.Aq (fun g => s.step (g - c)) (fun g w => s.shift (g - c) w)
      (c + m.1.1) m.2.1 m.2.2.1 0 (s.lower m) := by
  simp [val, markVal, newVal]

end Stage

end CillerueloQuasiSidon
