import Conjectures.RohrbachTable
import Conjectures.RohrbachDigits
import Conjectures.RohrbachProfile

namespace Rohrbach.Witness
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


theorem cast_sum (f : ℕ → ℕ) (n : ℕ) :
    ((sumTo f n:ℕ):ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo,Nat.cast_add,ih,sum_range_succ]

theorem below (hc : checked n = true) (hi : i < n) :
    999998310262 ≤ 2*538647*height i + prior i ∧
    999998310262 ≤ 2*538647*height i + digit i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checked,Bool.and_eq_true] at hc
    by_cases he : i = n
    · subst i
      exact of_decide_eq_true hc.2
    exact ih hc.1 (by omega)

def density (i : ℕ) : ℝ := height i

theorem sum_nat (f : ℕ → ℕ) (n : ℕ) :
    sumTo f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo,ih,sum_range_succ]

theorem digit_bound {x : ℕ → ℕ} {R : ℕ} (hs : s < n)
    (hm : (∑ i ∈ range n, x i)^2 < R) :
    column x R n s ≤
      ∑ i ∈ range (s+1), x i*x (s-i) := by
  rw [column,sum_nat]
  exact digit_lower hs hm

theorem digit_le (hi : i < 648) : (digit i:ℝ) ≤ square density i := by
  have hm : (∑ j ∈ range 648, height j)^2 < radix := by
    rw [← sum_nat]
    have h : sumTo height 648 = 27809952 := by
      have := mass
      omega
    rw [h,radix]
    decide
  have hn : digit i ≤ ∑ k ∈ range (i+1), height k * height (i-k) := by
    exact digit_bound (x:=height) (R:=radix) hi hm
  have h := (Nat.cast_le (α:=ℝ)).mpr hn
  rw [Nat.cast_sum] at h
  simp only [Nat.cast_mul] at h
  exact h

theorem prior_le (hi : i < 648) : (prior i:ℝ) ≤ prev density i := by
  by_cases h : i = 0
  · subst i; simp [prior,prev]
  rw [prior,ite_eq_right h,prev]
  have hl := digit_le (show i-1 < 648 by omega)
  rw [square,show i-1+1=i by omega] at hl
  exact hl

theorem certified : Profile 648 538647 density 999998310262 := by
  refine ⟨by decide,by norm_num,fun i => Nat.cast_nonneg _,fun i hi => ?_,fun i hi => ?_⟩
  · apply le_trans _ (add_le_add_right (prior_le hi) _)
    unfold density
    exact_mod_cast (below all_cells hi).1
  apply le_trans _ (add_le_add_right (digit_le hi) _)
  unfold density
  exact_mod_cast (below all_cells hi).2

theorem sum_height : 538647 + total 648 density = 28348599 := by
  have ht := congrArg (Nat.cast : ℕ → ℝ) mass
  rw [Nat.cast_add,cast_sum] at ht
  norm_num only [Nat.cast_ofNat] at ht
  exact ht

end
end Rohrbach.Witness
