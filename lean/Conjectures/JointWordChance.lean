import Conjectures.JointWordMarkedUniform

/-! Independent samples from a countable mass partition.
The product weights have total one for every finite sample size. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {P J G : Type} {k m N : ℕ}

def chance (x : P → ℝ) (r : Fin k → P) := ∏ i, x (r i)

theorem chance_nonneg {x : P → ℝ} (hx : GoodMass x) (r : Fin k → P) :
    0 ≤ chance x r := prod_nonneg fun _ _ => hx.1 _

theorem chance_total {x : P → ℝ} (hx : GoodMass x) (k : ℕ) :
    HasSum (fun r : Fin k → P => chance x r) 1 := by
  induction k with
  | zero =>
    have he : (fun r : Fin 0 → P => chance x r) = fun _ => 1 := by
      funext r
      simp [chance]
    rw [he]
    simp
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => P)).hasSum_iff]
    have hs := hx.2.summable.mul_of_nonneg ih.summable hx.1 (chance_nonneg hx)
    have hh := hs.hasSum
    rw [hs.tsum_prod] at hh
    simp only [tsum_mul_left,ih.tsum_eq,mul_one,hx.2.tsum_eq] at hh
    convert hh using 1
    funext r
    simp [chance,Fin.prod_univ_succ]

theorem chance_limit {Z : ℕ → SlotState P G} {z : SlotState P G} (h : Matches Z z)
    (r : Fin k → P) :
    Tendsto (fun n => chance (Z n).1 r) atTop (𝓝 (chance z.1 r)) :=
  tendsto_finsetProd _ fun i _ => h.masses (r i)


end
end FerayNonpower.Joint
