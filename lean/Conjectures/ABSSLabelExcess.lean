import Conjectures.ABSSLabelWeight

/-! Union bounds over the rows of the selected block and the labels of its parent. -/

namespace ABSS.Label
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  {g : V → V} {b C B d Q p K : ℝ} {e : V → V → ℝ}
  {π : V → (V → V) → ℝ}

theorem failed (ready : Ready S B d Q p K e) (r : Rows S g b C e)
    (budget : Budget B d Q p K b C) (draw : Law S π) (z : V) :
    chance (π (G.g z)) (fail S g e z) ≤ 4*B*risk b C K := by
  have nn := (draw (G.g z)).nn
  have rp : 0 ≤ risk b C K := (Real.exp_pos _).le
  have group (a : Bool) : ((S.part a (G.g z)).card:ℝ) ≤ 2*B := by
    apply le_trans _ (ready.sh.small (G.g z))
    exact Nat.cast_le.mpr (card_le_card (fun _ h => G.mem_group.mpr (G.mem_pool.mp h).2))
  have rows : ((Y S g z).card:ℝ) ≤ 2*B :=
    (Nat.cast_le.mpr (card_le_card (r.sub z))).trans (group false)
  have l := (chance_exists nn (Y S g z) (low S g z)).trans
    (sum_le_sum (low_bound ready r budget draw z))
  have h := (chance_exists nn (S.part true (G.g z)) (high S g e z)).trans
    (sum_le_sum (high_bound ready r budget draw z))
  rw [sum_const,nsmul_eq_mul] at l h
  refine ((chance_or nn _ _).trans (add_le_add l h)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right rows rp,mul_le_mul_of_nonneg_right (group true) rp]

end
end ABSS.Label
