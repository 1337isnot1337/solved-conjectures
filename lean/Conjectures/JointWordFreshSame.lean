import Conjectures.JointWordPowerLimit

/-! Center a single sample at fresh marks. For a same-slot event
the fresh test only sees the mean of the residue coefficient. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J K : Type} [Fintype J]  {m : ℕ} [NeZero m]
variable {d n k N : ℕ}

theorem fresh_contrast (H : Reading (Fin k) m → ℝ) : freshMean (contrast H) = 0 := by
  have hu (w : Reading (Fin k) m) : recolor (contrast H) w = 0 := by
    simp only [recolor,contrast,mean_sub,mean_const,sub_self]
  simp only [freshMean,freshDraw,draw,contribution,hu,mul_zero,tsum_zero,integral_zero]

theorem one_fresh (c : ZMod m → ℝ) (i : Fin k) :
    (uniformMean fun a : Fin k → ZMod m => c (a i)) = uniformMean c := by
  let e : Unit ↪ Fin k := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
  let u : (Unit → ZMod m) ≃ ZMod m :=
    ⟨fun a => a (),fun x _ => x,fun _ => rfl,fun _ => rfl⟩
  have h := mean_restrict e (fun a => c (a ()))
  have heq : (fun p q : Fin k => Classical.propDecidable (p = q)) =
      (inferInstance : DecidableEq (Fin k)) := Subsingleton.elim _ _
  rw [heq] at h
  have hq : (fun p q : Unit => Classical.propDecidable (p = q)) =
      (inferInstance : DecidableEq Unit) := Subsingleton.elim _ _
  rw [hq] at h
  exact h.trans (mean_equiv u c)

theorem fresh_same (n : ℕ) (c : ZMod m → ℝ) :
    recolor (sameTest n c) = sameTest n (fun _ => uniformMean c) := by
  funext w
  simp only [recolor,sameTest,Function.comp_def,mean_smul,one_fresh]

end
end FerayNonpower.Joint
