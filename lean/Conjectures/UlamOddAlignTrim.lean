import Conjectures.UlamOddAlignRows

namespace Ulam.Odd.Align
open Finset Function Real
open scoped Classical
noncomputable section

variable {d n K : ℕ} {C t z N : ℝ} {Q : System (Fin n)}

theorem rows_exist (a : Source d C t Q) (s : Scale d K n C t z N) :
    ∃ Y F T, Rows d n C t N Q Y F T := by
  obtain ⟨P,cap,mass⟩ := a.rows
  choose F sub hi b using row_choices s Q
  let Y := P.filter fun y => t^d ≤ N^6 * (F y).card
  let T := Y.biUnion fun y => Duo.supp (F y)
  have hn := s.pos
  have ht := s.tpos
  have hc := s.cpos
  have size : (P.card:ℝ) ≤ N^2*t := by
    rw [sq,mul_assoc]
    exact cap.trans (mul_le_mul s.cap s.hi (Nat.cast_nonneg _) hn.le)
  have reg (y) : Uniform d (F y) := by
    intro e m
    obtain ⟨ne,h⟩ := mem_link.mp (sub y m)
    have := a.uniform _ h
    rw [card_insert_of_notMem ne] at this
    omega
  refine ⟨Y,F,T,fun y m => ⟨reg _,(mem_filter.mp m).2,hi _,row_codegree a s (sub y)⟩,
    fun y _ => sub y,?_,?_,?_⟩
  · exact fun y hy e m x hx => mem_biUnion.mpr ⟨y,hy,Duo.cover m hx⟩
  · have h (y) (_ : y ∈ Y) : ((Duo.supp (F y)).card:ℝ) ≤ t^d*N := by
      have e := Nat.cast_le (α:=ℝ) |>.mpr (Duo.support_bound (reg y))
      rw [Nat.cast_mul] at e
      exact e.trans (mul_le_mul (hi _) (by linarith only [s.dcap])
        (Nat.cast_nonneg _) (by positivity))
    refine le_trans (Nat.cast_le.mpr (card_biUnion_le (s:=Y)
      (t:=fun y => Duo.supp (F y)))) ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum h).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have ysize : (Y.card:ℝ) ≤ N^2*t :=
      (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans size
    calc
      _ ≤ N^2*t*(t^d*N) := mul_le_mul_of_nonneg_right ysize (by positivity)
      _ = N^3*t^(d+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (s.pow (by decide)) (by positivity)
  have first : t^(d+1) ≤ 2*C * ∑ y ∈ P, ((F y).card:ℝ) := by
    refine mass.trans ((mul_le_mul_of_nonneg_left
      (sum_le_sum fun y _ => b y) hc.le).trans ?_)
    rw [← mul_sum]
    exact le_of_eq (by ring)
  have cost : 4*C * ∑ y ∈ P \ Y, ((F y).card:ℝ) ≤ t^(d+1) := by
    have small (y) (m : y ∈ P \ Y) : N^6 * (F y).card ≤ t^d :=
      le_of_not_ge fun g => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,g⟩)
    have e := sum_le_sum small
    rw [← mul_sum,sum_const,nsmul_eq_mul] at e
    have u : ((P \ Y).card:ℝ) ≤ N^2*t :=
      (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans size
    refine le_of_mul_le_mul_left ?_ (pow_pos hn 6)
    rw [mul_left_comm]
    calc
      _ ≤ 4*N*(N^2*t*t^d) := mul_le_mul
        (mul_le_mul_of_nonneg_left s.cap (by norm_num))
        (e.trans (mul_le_mul_of_nonneg_right u (by positivity)))
        (mul_nonneg (pow_nonneg hn.le _) (sum_nonneg fun _ _ => Nat.cast_nonneg _))
        (by positivity)
      _ = 4*N^3*t^(d+1) := by ring
      _ ≤ N^6*t^(d+1) := mul_le_mul_of_nonneg_right
        (by linarith only [s.room (i:=3) (j:=6) (by decide),pow_pos hn 3]) (by positivity)
  rw [← sum_sdiff (show Y ⊆ P from filter_subset _ _)] at first
  linarith only [first,cost]

end
end Ulam.Odd.Align
