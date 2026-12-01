import Mathlib

namespace Prove2MeBursteinA218225

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def Contains {m n : ℕ} (pattern : Fin m → ℕ) (p : Perm n) : Prop :=
  ∃ σ : Fin m → Fin n, StrictMono σ ∧
    ∀ i j, (p (σ i)).val < (p (σ j)).val ↔ pattern i < pattern j

noncomputable def countX (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Perm n =>
    ¬ Contains ![2,1,3,4] p ∧ ¬ Contains ![4,2,1,5,3] p ∧
      ¬ Contains ![2,4,1,5,3] p)).card

noncomputable def countY (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Perm n =>
    ¬ Contains ![2,1,4,3] p ∧ ¬ Contains ![4,2,1,3,5] p ∧
      ¬ Contains ![2,4,1,3,5] p)).card

def nonemptySeries (a : ℕ → ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => if n=0 then 0 else (a n : ℤ))

def Cubic (F : PowerSeries ℤ) : Prop :=
  PowerSeries.constantCoeff F=0 ∧
    F=(1+F)*(PowerSeries.X+(1-PowerSeries.X)*F^2)

end Prove2MeBursteinA218225
