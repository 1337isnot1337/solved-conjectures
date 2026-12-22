import Conjectures.EightCycleBoundaryGrid
import Conjectures.EightCycleBoundaryConstant

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {a x y z : A} {b c d : B} {h k n t C D : ℕ}

open Real PCF Filter

theorem no_grid [NeZero t] (ha : Fintype.card A = t^192) (hb : Fintype.card B = t^192)
    (ht : 2 ≤ t) (hc : C ≤ t)
    (small : ((t:ℝ)^192)^t * ((t:ℝ)^192)^t * exp (-room C D * (t:ℝ)^2) ≤ 1/32) :
    prob (fun w : A × B → Fin ((t^64)^2) =>
      Degrees (Random.draw C t w) t D ∧ Degrees (flip (Random.draw C t w)) t D ∧
      ¬ Private (Random.draw C t w) t) ≤ 1/32 := by
  let U : Finset ((Fin t → A) × (Fin t → B)) := univ
  refine le_trans (prob_mono ?_) ((prob_exists U (fun s => event C D t s.1 s.2)).trans ?_)
  · rintro w ⟨d,e,h⟩
    unfold Private at h
    push Not at h
    obtain ⟨X,Y,g⟩ := h
    exact ⟨(X,Y),mem_univ _,d,e,g⟩
  refine le_trans (sum_le_sum (fun p _ => grid_prob D ht hc p.1 p.2)) ?_
  simpa only [U,sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,ha,hb,Nat.cast_mul,Nat.cast_pow] using small

end
end EightCycle.Boundary
