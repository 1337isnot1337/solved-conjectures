import Conjectures.ABSSLabelCharge

/-! Conditional exponential bounds handle the other blocks of the home parent as well as independent parents. -/

namespace ABSS.Label
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  {g : V → V} {b C B d Q p K : ℝ} {e : V → V → ℝ}
  {π : V → (V → V) → ℝ}

private theorem mean (ready : Ready S B d Q p K e) (r : Rows S g b C e)
    (budget : Budget B d Q p K b C) (draw : Law S π)
    {z A : V} (h : (T S g z A).Nonempty) (f : V → V) (hf : π (G.g z) f ≠ 0) :
    ∑ i ∈ S.part true A, score S g b z f i ≤ (4*Q/B)*(S.part true A).card :=
  score_mean ready r budget (T_link r h) f
    (fun _ hx => ((draw _).bij f hf).mapsTo (r.sub _ hx))

theorem home (ready : Ready S B d Q p K e) (r : Rows S g b C e)
    (budget : Budget B d Q p K b C) (draw : Law S π) (z : V) :
    avg (π (G.g z)) (fun f => Real.exp (term S g b z f (G.g z) f)) ≤
      Real.exp (4*(4*Q/B)*(T S g z (G.g z)).card) := by
  by_cases h : (T S g z (G.g z)).Nonempty
  · have q0 := ready.sh.q0
    have b0 := budget.pB
    exact (draw _).mgf_cond (T_sub S g _ _) (r.sub z) (T_dis r z) (few ready r budget z)
      (score S g b z) (by positivity) (score_reads S g b z)
      (fun f _ i _ => score_unit r budget.pb z f i) (mean ready r budget draw h)
  simp only [term,not_nonempty_iff_eq_empty.mp h,sum_empty,card_empty,Nat.cast_zero,mul_zero,
    avg_const (draw (G.g z)).one,le_refl]

theorem outside (ready : Ready S B d Q p K e) (r : Rows S g b C e)
    (budget : Budget B d Q p K b C) (draw : Law S π) (z : V)
    (f : V → V) (hf : π (G.g z) f ≠ 0) (A : V) :
    avg (π A) (fun u => Real.exp (term S g b z f A u)) ≤
      Real.exp (4*(4*Q/B)*(T S g z A).card) := by
  by_cases h : (T S g z A).Nonempty
  · have q0 := ready.sh.q0
    have b0 := budget.pB
    refine ((draw A).mgf (T_sub S g z A) (score S g b z f) (μ:=4*Q/B) (by positivity)
      (fun i _ => score_unit r budget.pb z f i) (mean ready r budget draw h f hf)).trans ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (Nat.cast_nonneg _))
  simp only [term,not_nonempty_iff_eq_empty.mp h,sum_empty,card_empty,Nat.cast_zero,mul_zero,
    avg_const (draw A).one,le_refl]

end
end ABSS.Label
