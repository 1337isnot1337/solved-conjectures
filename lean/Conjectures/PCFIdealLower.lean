import Conjectures.PCFIdealConcentration
import Conjectures.PCFIdealMean

/-! The ideal lower tail with explicit constants, for any order
of the vertices chosen before the permutations are sampled. -/

namespace PCF
open Finset Real
noncomputable section

variable {V D : Type} [DecidableEq V] [DecidableEq D]

open scoped Classical
variable {Ω : Type} [Fintype Ω] {M : System V D} {F : Ω → V → Option D}
  {x y : V} {c d : D} {Q : ℕ}


theorem System.Law.lower [Nonempty Ω] (h : M.Law F) {s : ℕ} {U : Finset V}
    (hs : U.card ≤ s) (hu : 99*s ≤ 100*U.card) (hq : s ≤ Q) (pos : 0 < Q)
    (cap : ∀ v ∈ U, Q ≤ (M.colors v).card) :
    prob (fun ω => ((singles (F ω) U).card:ℝ) < (s:ℝ)/10) ≤ exp (-(s:ℝ)/10000000) := by
  have bound := prob_exp (f:=lossCount F U) (t:=1/2000) (b:=(s:ℝ)/50)
    (by norm_num) (h.moment U (by norm_num) (by norm_num))
  refine le_trans (prob_mono ?_) (bound.trans (exp_le_exp.mpr ?_))
  · intro ω he
    unfold lossCount
    rw [avg_neg]
    linarith only [h.mean hs hu hq pos cap,he,Nat.cast_nonneg (α:=ℝ) s]
  have n : (U.card:ℝ) ≤ s := by exact_mod_cast hs
  linarith only [n,Nat.cast_nonneg (α:=ℝ) s]

theorem System.lower [Fintype V] [Fintype D] (M : System V D) (l : List V)
    (nd : l.Nodup) (full : ∀ v, v ∈ l) (U : Finset V) (s Q : ℕ)
    (hs : U.card ≤ s) (hu : 99*s ≤ 100*U.card) (hq : s ≤ Q) (pos : 0 < Q)
    (cap : ∀ v ∈ U, Q ≤ (M.colors v).card) :
    prob (fun ω => ((singles (M.ideal l ω) U).card:ℝ) < (s:ℝ)/10) ≤
      exp (-(s:ℝ)/10000000) :=
  (M.ideal_law l nd full).lower hs hu hq pos cap

end
end PCF
