import Conjectures.UlamEmbedRows

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Embed
variable [Fintype V] [DecidableEq V] {R Q : System V} {N t L z W b a A : ℝ}

theorem low_survive (s : Scale V N t L z W b) (q : Pairs Q)
    (many : (Fintype.card V:ℝ)*(b*t^2/z^2) ≤ Q.card)
    (cap : ∀ x, (degree Q x:ℝ) ≤ N^690) :
    ∃ U : Finset V, N^970 ≤ (U.card:ℝ) ∧ ∀ x ∈ U, b*t^2/z^2 ≤ degree Q x := by
  let u := b*t^2/z^2
  have hu : 0 < u := by
    have := s.tpos
    have := s.bpos
    have := s.zpos
    unfold u
    positivity
  let U := univ.filter fun x => u ≤ degree Q x
  have row (x) : (degree Q x:ℝ) ≤ u + (if u ≤ degree Q x then N^690 else 0) := by
    split
    · exact (cap x).trans (le_add_of_nonneg_left hu.le)
    · next h => exact (le_of_not_ge h).trans (le_add_of_nonneg_right le_rfl)
  have total := sum_le_sum (s:=univ) fun x _ => row x
  rw [← Nat.cast_sum,q.total,Nat.cast_mul,Nat.cast_ofNat,sum_add_distrib,← sum_filter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ] at total
  have c : (Fintype.card V:ℝ)*u ≤ U.card*N^690 := by
    change 2*(Q.card:ℝ) ≤ Fintype.card V*u+U.card*N^690 at total
    change (Fintype.card V:ℝ)*u ≤ Q.card at many
    linarith only [many,total]
  have base : N^1661 ≤ Fintype.card V*u := by
    rw [s.card,show 1661 = 1000+661 by rfl,pow_add]
    exact mul_le_mul_of_nonneg_left s.base (by positivity)
  have p := s.pos
  refine ⟨U,?_,fun _ hx => (mem_filter.mp hx).2⟩
  apply le_of_mul_le_mul_right _ (pow_pos p 690)
  rw [← pow_add]
  exact (s.pow (by decide : 970+690 ≤ 1661)).trans (base.trans c)

omit [DecidableEq V] in
theorem residual_scale (s : Scale V N t L z W b)
    (size : a*Fintype.card V*t^2/z^2 ≤ R.card) (ab : b ≤ a/100)
    (loss : (R.card:ℝ) ≤ Q.card + N^1658) :
    (Fintype.card V:ℝ)*(b*t^2/z^2) ≤ Q.card := by
  have h : N^1661 ≤ (Fintype.card V:ℝ)*(b*t^2/z^2) := by
    rw [s.card,show 1661 = 1000+661 by rfl,pow_add]
    exact mul_le_mul_of_nonneg_left s.base (by positivity)
  have c : 100*((Fintype.card V:ℝ)*(b*t^2/z^2)) ≤ R.card := by
    refine le_trans ?_ size
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by
      linarith only [mul_le_mul_of_nonneg_right ab
        (show 0 ≤ (Fintype.card V:ℝ)*t^2 by positivity)]) (sq_nonneg z)
  linarith only [h,c,loss,s.pow (by decide : 1658 ≤ 1661),show 0 ≤ N^1658 by positivity]

end Embed

end
end Ulam
