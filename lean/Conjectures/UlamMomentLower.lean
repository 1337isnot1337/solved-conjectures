import Conjectures.UlamMomentCells
import Conjectures.UlamMomentEdgeLaw

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {n r K : ℕ} {M : Link n} {u v : ℝ}

def slack (K : ℕ) : ℝ := 1 - 1/(2*((K:ℝ)+1))

theorem slack_pos (K : ℕ) : 0 ≤ slack K := by
  rw [slack,sub_nonneg,div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) K]

theorem live_nonneg (M : Link n) (a : Sample n r) : 0 ≤ live M a := by
  unfold live
  split
  · exact draw_nonneg _ _
  exact le_rfl

theorem live_mass (m : Limits M u v) (few : 4*((K:ℝ)+1)*r^2*v ≤ 1) :
    slack K ≤ ∑ a : Sample n r, live M a := by
  have _ := m.live.to_subtype
  let E (w : Fin r → ↥M) := Ordered (actual w)
  have f : prob (fun w => ¬ E w) ≤ 1 / (2*((K:ℝ)+1)) := by
    have l := collision (I:=Fin r) (fun w : ↥M => w.val.1) m.vpos m.prob_left
    have h := collision (I:=Fin r) (fun w : ↥M => w.val.2) m.vpos m.prob_right
    rw [Fintype.card_fin] at l h
    refine (prob_mono (F:=fun w : Fin r → ↥M =>
      ¬Injective (fun i => (w i).val.1) ∨ ¬Injective (fun i => (w i).val.2))
      (fun _ q => not_and_or.mp q)).trans
      ((prob_or _ _).trans ((add_le_add l h).trans ?_))
    rw [le_div_iff₀ (by positivity)]
    linarith
  have eq : prob E = ∑ a : Sample n r, live M a := by
    rw [prob,avg_draw M (fun a => if Ordered a then 1 else 0)]
    exact sum_congr rfl fun a _ => by simp [live,mul_ite]
  rw [← eq,slack]
  linarith only [f,complementary E]

theorem slack_power (K : ℕ) : 1/2 ≤ (slack K)^(K+1) := by
  let b := 1 / (2*((K:ℝ)+1))
  have pos : 0 ≤ b := by unfold b; positivity
  have a (j : ℕ) : 1 - j*b ≤ slack K ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,Nat.cast_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (slack_pos K))
      change _ ≤ (1 - j*b)*(1-b)
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sq_nonneg b)]
  refine le_trans ?_ (a (K+1))
  rw [Nat.cast_succ]
  unfold b
  apply le_of_eq
  field_simp
  ring

end
end Ulam.Moment
