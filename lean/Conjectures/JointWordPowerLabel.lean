import Conjectures.JointWordPowerProbe

/-! Reuse invariance under relabelling for the powered output.
At fixed degree the original normalized length recovers the exact
integer length, hence also the child count. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J K : Type} [Fintype J]  {m : ℕ} [NeZero m]
variable {d n k N : ℕ}

namespace Circuits

variable {I A : Type} [Fintype I] [Fintype A] {c : Circuits I A}
    {target : A → Bool} {len : I → ℕ} {s : c.Starts} {i : I}
    (ht : ∀ a, target (c.flip a) = !target a)

def fixedPower (i : I) (n d : ℕ) (f : ℝ → ℝ) (N : ℕ) (j : Fin (N+1)) :=
  uniformMean fun g : Inputs target N => f (localMass ((walk ht g i n)^d) j)

omit [Fintype I] in
theorem average_power (i : I) (n : ℕ) (hd : 0 < d) (f : ℝ → ℝ) (N : ℕ) (j : Fin (N+1)) :
    (uniformMean fun g : Inputs target N =>
      uniformMean fun a => f (localMass ((walk ht g i n)^d) a)) =
    fixedPower ht i n d f N j := by
  let F := fun x : ℝ => f (x / childrenCount d (gridParts N x : ZMod d))
  have he (W : Perm (Fin (N+1))) (a) : f (localMass (W^d) a) = F (localMass W a) := by
    rw [power_local W a hd (dvd_refl d)]
    simp only [F,localMass,tag_length]
  unfold fixedPower
  simp only [he,mark_average]
  change fixedMark ht i n F N 0 = _
  exact (fixed_equals_zero ht i n F N j).symm

variable [NeZero d]

def labelGap (i : I) (n d : ℕ) [NeZero d] (f : ℝ → ℝ) (j : (N : ℕ) → Fin (N+1))
    (N : ℕ) :=
  fixedPower ht i n d f N (j N) - fixedMark ht i n (divideMean d f) N 0

theorem Roots.power_tests (h : c.Roots len) (hi : s.base i = i)
    (j : (N : ℕ) → Fin (N+1)) (d : ℕ) [NeZero d] (p : ℕ) :
    Tendsto (labelGap ht i (len i) d (fun x => x^p) j) atTop (𝓝 0) := by
  cases p with
  | zero =>
    unfold labelGap fixedPower fixedMark divideMean
    simp only [pow_zero,mean_const,sub_self]
    exact tendsto_const_nhds
  | succ p =>
    have hd := NeZero.pos d
    have hu := h.one_centered ht hi (same_bound (factor_bound (m := d) hd p) p)
    refine hu.congr fun N => ?_
    simp only [power_probe _ hd,mean_sub,mark_average,labelGap]
    rw [average_power ht i (len i) hd (fun x => x^(p+1)) N (j N)]

end Circuits

end
end FerayNonpower.Joint
