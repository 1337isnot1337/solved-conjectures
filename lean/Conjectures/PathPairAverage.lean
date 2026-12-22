import Conjectures.PathPairTests

namespace PathPair.Price
open Real PCF Finset
open scoped Classical
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] {r : ℕ} [NeZero r]
  {H : X → Y → ℝ} {δ : ℝ} {u : Fin r → X} {v : Fin r → Y}

theorem list_average (hδ : 0 < δ) (hH : ∀ x y, 0 ≤ H x y ∧ H x y ≤ 1)
    (hb : ¬bias H δ v) (hc : ¬crowded H δ u v) :
    avg (fun ij : Fin r × Fin r => H (u ij.1) (v ij.2)) ≤
      avg (fun xy : X × Y => H xy.1 xy.2) + 3*δ := by
  let bad (j : Fin r) := if high H δ u (v j) then (1:ℝ) else 0
  have small : avg bad ≤ δ := by
    rw [avg_eq,Fintype.card_fin,inv_mul_le_iff₀ (by exact_mod_cast NeZero.pos r : (0:ℝ) < r)]
    unfold bad
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,mul_comm]
    exact le_of_not_gt hc
  have point (j : Fin r) :
      avg (fun i => H (u i) (v j)) ≤ column H (v j) + δ + bad j := by
    unfold bad
    split
    · have h₀ : 0 ≤ column H (v j) :=
        (avg_const (S:=X) 0).symm.le.trans (avg_mono fun x => (hH x _).1)
      have h₁ : avg (fun i => H (u i) (v j)) ≤ 1 :=
        (avg_mono fun _ => (hH _ _).2).trans (avg_const _).le
      linarith
    · next h => rw [add_zero]; exact le_of_not_gt h
  have col : avg (fun xy : X × Y => H xy.1 xy.2) = avg (column H) := by
    rw [avg_prod]
    exact avg_swap H
  rw [col,avg_prod,avg_swap (fun i j => H (u i) (v j))]
  refine (avg_mono point).trans ?_
  have e : avg (fun j => column H (v j)) ≤ avg (column H) + δ := le_of_not_gt hb
  rw [avg_add (fun j => column H (v j) + δ) bad,avg_add (fun j => column H (v j))
    (fun _ => δ),avg_const]
  linarith only [e,small]

end
end PathPair.Price
