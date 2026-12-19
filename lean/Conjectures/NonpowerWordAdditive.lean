import Conjectures.NonpowerWordMergedMass

/-! Additive observables under one switch. Weighting by a uniform vertex
cancels the denominator of each positive cycle mass. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {N : ℕ} {W : Perm (Fin (N+1))} {x y : Fin (N+1)}

def localTest (f : ℝ → ℝ) (W : Perm (Fin (N+1))) : ℝ :=
  uniformMean fun z => f (localMass W z)

theorem local_merge (hd : ¬ W.SameCycle x y) (f : ℝ → ℝ) :
    localTest f (W * swap x y) - localTest f W =
      localMass W x * (f (localMass W x + localMass W y) - f (localMass W x)) +
      localMass W y * (f (localMass W x + localMass W y) - f (localMass W y)) := by
  let d (i : Fin (N+1)) := f (localMass W x + localMass W y) - f (localMass W i)
  have hp (z : Fin (N+1)) :
      f (localMass (W * swap x y) z) - f (localMass W z) =
        d x * (if W.SameCycle x z then 1 else 0) +
          d y * (if W.SameCycle y z then 1 else 0) := by
    by_cases hx : W.SameCycle x z
    · have hy : ¬ W.SameCycle y z := fun e => hd (hx.trans e.symm)
      have he := mass_within ((merged_union hd z).mpr (Or.inl hx))
      rw [← he,merged_mass hd,← mass_within hx]
      simp [d,hx,hy]
    by_cases hy : W.SameCycle y z
    · have he := mass_within ((merged_union hd z).mpr (Or.inr hy))
      rw [← he,merged_mass hd,← mass_within hy]
      simp [d,hx,hy]
    rw [mass_same (merged_external hd hx hy)]
    simp [hx,hy]
  have hm := congrArg uniformMean (funext hp)
  simp only [mean_sub,mean_add,mean_smul,mean_class] at hm
  unfold localTest
  rw [hm]
  unfold d
  ring

def additiveTest (f : ℝ → ℝ) (W : Perm (Fin (N+1))) : ℝ :=
  localTest (fun t => f t / t) W

theorem additive_merge (hd : ¬ W.SameCycle x y) (f : ℝ → ℝ) :
    additiveTest f (W * swap x y) - additiveTest f W =
      f (localMass W x + localMass W y) - f (localMass W x) - f (localMass W y) := by
  unfold additiveTest
  rw [local_merge hd]
  have hx := (localMass_bounds W x).1
  have hy := (localMass_bounds W y).1
  have he := add_pos hx hy
  field_simp
  ring

theorem additive_split (hne : x ≠ y) (hs : W.SameCycle x y) (f : ℝ → ℝ) :
    additiveTest f (W * swap x y) - additiveTest f W =
      f (localMass (W * swap x y) x) + f (localMass (W * swap x y) y) -
        f (localMass W x) := by
  have hd := split_separation hne hs
  have h := additive_merge hd f
  rw [← merged_mass hd,mul_swap_mul_self] at h
  linarith

end
end FerayNonpower
