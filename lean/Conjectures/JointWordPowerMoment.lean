import Conjectures.JointWordMomentRule

/-! A root cycle of length q splits into gcd(q,d) cycles under the
dth power. The label on the cycle detects the mass of one child.
The coefficient only needs the residue modulo a multiple of d. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J K : Type} [Fintype J] [Fintype K] {m : ℕ}
variable {x y : RankSpace}
variable {N d n : ℕ}

def childrenCount (d : ℕ) (a : ZMod m) := Nat.gcd a.val d

def powerFactor (d n : ℕ) (a : ZMod m) : ℝ := (1 / (childrenCount d a : ℝ))^(n+1)

theorem count_cast (h : d ∣ m) (q : ℕ) :
    childrenCount d (q : ZMod m) = Nat.gcd q d := by
  rw [childrenCount,ZMod.val_natCast,Nat.gcd_comm, Nat.gcd_rec,Nat.mod_mod_of_dvd _ h,
    ← Nat.gcd_rec,Nat.gcd_comm]

theorem factor_bound (hd : 0 < d) (n : ℕ) (a : ZMod m) : |powerFactor d n a| ≤ 1 := by
  have hp : (1 : ℝ) ≤ childrenCount d a := by
    exact_mod_cast (show 1 ≤ childrenCount d a from Nat.gcd_pos_of_pos_right _ hd)
  unfold powerFactor
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_one₀ (by positivity) (one_div_le_one_div_of_le zero_lt_one hp |>.trans (by simp))

theorem power_local (W : Perm (Fin (N+1))) (i : Fin (N+1)) (hd : 0 < d) (hm : d ∣ m) :
    localMass (W ^ d) i =
      localMass W i / (childrenCount d (cycleLength W i : ZMod m) : ℝ) := by
  have hp := Nat.gcd_pos_of_pos_right (cycleLength W i) hd
  rw [localMass,localMass,length_power W i hd,count_cast hm,
    Nat.cast_div (Nat.gcd_dvd_left _ _) (by positivity)]
  ring

theorem local_average (W : Perm (Fin (N+1))) (f : ℝ → ℝ) :
    (uniformMean fun i => f (localMass W i)) =
      ∑' i, rankedCycles N W i * f (rankedCycles N W i) := by
  obtain ⟨π,_,he,hf⟩ := index_cycles W
  have h := sum_image π (fun a => f (rankedCycles N W a))
  simp only [he,hf] at h
  exact h.tsum_eq.symm

theorem power_moment (W : Perm (Fin (N+1))) (hd : 0 < d) (hm : d ∣ m) (n : ℕ) :
    massMoment n (rankedCycles N (W ^ d)) =
      weightedMoment n (powerFactor d n) (tagged m N W) := by
  let F := fun x : ℝ => x^(n+1) * powerFactor d n (gridParts N x : ZMod m)
  trans uniformMean (fun i => F (localMass W i))
  · trans uniformMean (fun i => (localMass (W^d) i)^(n+1))
    · rw [local_average (W^d) (fun x => x^(n+1))]
      exact tsum_congr fun _ => pow_succ' _ (n+1)
    refine congrArg uniformMean (funext fun i => ?_)
    rw [power_local W i hd hm]
    simp only [F,powerFactor,localMass,tag_length,div_pow,one_pow,mul_one_div]
  rw [local_average W F]
  refine tsum_congr fun i => ?_
  change rankedCycles N W i * (_ ^ (n+1) * _) = rankedCycles N W i ^ (n+2) * _
  rw [← mul_assoc,pow_succ' _ (n+1)]
  rfl

end
end FerayNonpower.Joint
