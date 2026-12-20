import Conjectures.PCFIdealLarge
import Conjectures.PCFIdealSmall

namespace PCF
open Finset Real
noncomputable section

variable {V D : Type} [DecidableEq V] [DecidableEq D]

open scoped Classical
variable {Ω : Type} [Fintype Ω] {M : System V D} {F : Ω → V → Option D}
  {x y : V} {c d : D} {Q : ℕ}


theorem System.Law.mean [Nonempty Ω] (h : M.Law F) {s : ℕ} {U : Finset V}
    (hs : U.card ≤ s) (hu : 99*s ≤ 100*U.card) (hq : s ≤ Q) (pos : 0 < Q)
    (cap : ∀ v ∈ U, Q ≤ (M.colors v).card) :
    (13/100:ℝ)*s ≤ avg (fun ω => ((singles (F ω) U).card:ℝ)) := by
  by_cases sm : ∀ v ∈ U, 2*(U ∩ M.group v).card ≤ Q
  · have enough : 99*(s:ℝ) ≤ 100*U.card := by exact_mod_cast hu
    linarith only [h.small pos (hs.trans hq) cap sm,enough,Nat.cast_nonneg (α:=ℝ) s]
  push Not at sm
  obtain ⟨y,_,hy⟩ := sm
  have q : (s:ℝ) ≤ Q := by exact_mod_cast hq
  linarith only [h.large pos (hs.trans hq) cap hy.le,q,Nat.cast_nonneg (α:=ℝ) s]

end
end PCF
