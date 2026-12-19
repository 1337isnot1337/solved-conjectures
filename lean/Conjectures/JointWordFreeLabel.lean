import Conjectures.JointWordInvariance
import Mathlib.GroupTheory.FreeGroup.Basic

/-! Simultaneous conjugation preserves the law of the full generator tuple.
Average over labels before using a conjugacy that depends on that tuple.
This argument transfers each prescribed-label marginal separately. -/

namespace FerayNonpower.Joint

open Equiv FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α]

def fixedWord (w : FreeGroup α) (f : ℝ → ℝ) (N : ℕ) (j : Fin (N+1)) :=
  uniformMean fun g : α → Perm (Fin (N+1)) => f (localMass (FreeGroup.lift g w) j)

theorem fixedWord_zero (w : FreeGroup α) (f : ℝ → ℝ) (N : ℕ) (j : Fin (N+1)) :
    fixedWord w f N j = fixedWord w f N 0 := by
  let a := MulAut.conj (swap 0 j)
  let e : Perm (α → Perm (Fin (N+1))) := Equiv.piCongrRight fun _ => a.toEquiv
  unfold fixedWord
  rw [← mean_equiv e]
  apply congrArg uniformMean
  funext g
  have he : a (FreeGroup.lift g w) = FreeGroup.lift (e g) w := by
    apply FreeGroup.lift_unique (a.toMonoidHom.comp (FreeGroup.lift g))
    intro x
    rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of]
    rfl
  rw [← he]
  exact congrArg f (conjugated_mark _ _)

theorem average_word (w : FreeGroup α) (f : ℝ → ℝ) (N : ℕ) (j : Fin (N+1)) :
    (uniformMean fun g : α → Perm (Fin (N+1)) =>
      uniformMean fun i => f (localMass (FreeGroup.lift g w) i)) = fixedWord w f N j := by
  rw [mean_comm,fixedWord_zero w f N j]
  change uniformMean (fixedWord w f N) = _
  exact (congrArg uniformMean (funext (fixedWord_zero w f N))).trans (mean_const _)

namespace Circuits

variable {I A : Type} [Fintype A] {c : Circuits I A} {target : A → Bool}
    (ht : ∀ a, target (c.flip a) = !target a)

theorem fixedWord_eq_power (w : FreeGroup α) (i : I) (n : ℕ) {d : ℕ} (hd : 0 < d)
    (f : ℝ → ℝ) (N : ℕ) (j : Fin (N+1))
    (e : Inputs target N ≃ (α → Perm (Fin (N+1))))
    (h : ∀ g, SameRoot (FreeGroup.lift (e g) w) ((walk ht g i n)^d)) :
    fixedWord w f N j = fixedPower ht i n d f N j := by
  rw [← average_word,← average_power ht i n hd,← mean_equiv e]
  exact congrArg uniformMean (funext fun g => (h g).local_mean f)

end Circuits

end
end FerayNonpower.Joint
