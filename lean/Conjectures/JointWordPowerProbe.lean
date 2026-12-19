import Conjectures.JointWordOneCentered

/-! Compare the normalized length of the powered cycle with the
same root length divided using an independent uniform residue. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J K : Type} [Fintype J]  {m : ℕ} [NeZero m]
variable {d n k N : ℕ}

def divideMean (d : ℕ) [NeZero d] (f : ℝ → ℝ) (x : ℝ) :=
  uniformMean fun a : ZMod d => f (x / childrenCount d a)

variable [NeZero d]

theorem divide_power (d : ℕ) [NeZero d] (n : ℕ) (x : ℝ) :
    divideMean d (fun y => y^(n+1)) x =
      x^(n+1) * uniformMean (powerFactor (m := d) d n) := by
  rw [divideMean,← mean_smul]
  exact congrArg uniformMean (funext fun a => by
    simp only [powerFactor,div_pow,one_pow,mul_one_div])

theorem power_probe (W : Perm (Fin (N+1))) (hd : 0 < d) (n : ℕ) :
    draw (contrast (sameTest n (powerFactor d n))) (tagged d N W) =
      (uniformMean fun i => localMass (W^d) i ^ (n+1)) -
      (uniformMean fun i => divideMean d (fun y => y^(n+1)) (localMass W i)) := by
  have hc := factor_bound (m := d) hd n
  have hm := mean_bound hc
  rw [contrast_draw (same_bound hc n) (good_tagged d W),fresh_same,
    same_draw hc n (good_tagged d W),
    same_draw (c := fun _ => uniformMean (powerFactor (m := d) d n))
      (fun _ => hm) n (good_tagged d W)]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine (power_moment W hd (dvd_refl d) n).symm.trans ?_
    rw [local_average (W^d) (fun y => y^(n+1))]
    exact tsum_congr fun _ => pow_succ' _ _
  rw [local_average W (divideMean d (fun y => y^(n+1)))]
  refine tsum_congr fun i => ?_
  rw [divide_power,← mul_assoc,← pow_succ']
  rfl

end
end FerayNonpower.Joint
