import Conjectures.MubayiConePol
import Conjectures.MubayiSimplex

/-! Passing between actual vertex weights and normalized coordinates in each
block. This works even when some or all block masses vanish. -/

namespace LiuMubayiNonjump.Canopy

open Finset
noncomputable section

variable {I : Type} [Fintype I] (B : I → Block)

def spread (z : ℝ) (x : I → ℝ) (w : ∀ i, (B i).V → ℝ) : Peak B → ℝ
  | none => z
  | some ⟨i,v⟩ => x i * w i v

variable {B} {z : ℝ} {x : I → ℝ} {w : ∀ i, (B i).V → ℝ}

theorem Valid.spread_mem (h : Valid B z x w) : spread B z x w ∈ Simp (Peak B) := by
  constructor
  · rintro (_|⟨i,v⟩)
    · exact h.apex
    · exact mul_nonneg (h.masses i) ((h.weights i).1 v)
  · rw [Fintype.sum_option,Fintype.sum_sigma]
    change z + (∑ i, ∑ v, x i * w i v) = 1
    simp_rw [← mul_sum, fun i => (h.weights i).2, mul_one]
    exact h.total

theorem Valid.spread_pol (h : Valid B z x w) :
    Pol (cone B).edges (spread B z x w) = Objective B z x w := by
  have tot (i : I) : totals B (spread B z x w) i = x i := by
    change (∑ v, x i * w i v) = x i
    rw [← mul_sum,(h.weights i).2,mul_one]
  rw [cone_pol, Objective]
  simp_rw [tot]
  apply congrArg (z*((∑ i, x i)^2 - ∑ i, (x i)^2)/2 + ·)
  refine sum_congr rfl fun i _ => ?_
  change Pol (B i).edges (fun v => x i * w i v) +
    z * Pol (B i).link (fun v => x i * w i v) = _
  rw [Pol_smul (B i).uniform, link_smul (B i), mul_assoc]

theorem disintegrate (B : I → Block) (a : Peak B → ℝ) (ha : a ∈ Simp (Peak B)) :
    ∃ w, Valid B (a none) (totals B a) w ∧ spread B (a none) (totals B a) w = a := by
  have ex (i : I) : ∃ w ∈ Simp (B i).V, slice B a i = fun v => totals B a i * w v :=
    (B i).toRooted.normalize _ (fun _ => ha.1 _)
  choose w hw eq using ex
  refine ⟨w, ⟨ha.1 none, fun i => sum_nonneg (fun _ _ => ha.1 _), ?_, hw⟩, ?_⟩
  · have m := ha.2
    rw [Fintype.sum_option,Fintype.sum_sigma] at m
    exact m
  · funext v
    rcases v with _|⟨i,j⟩
    · rfl
    · exact (congrFun (eq i) j).symm

end
end LiuMubayiNonjump.Canopy
