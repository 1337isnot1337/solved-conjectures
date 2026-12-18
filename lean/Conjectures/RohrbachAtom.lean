import Conjectures.RohrbachCore

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


def atom (a : ℝ) (w : ℕ → ℝ) (i : ℕ) := w i + if i=0 then a else 0

theorem total_atom (a : ℝ) (w : ℕ → ℝ) (hn : 0 < n) :
    total n (atom a w) = total n w + a := by
  simp [total,atom,sum_add_distrib,hn]

theorem at_point (a : ℝ) (w : ℕ → ℝ) (hi : i ≤ s) :
    w i * w (s-i) + (if i = 0 then a*w s else 0) +
      (if i = s then a*w s else 0) ≤ atom a w i * atom a w (s-i) := by
  unfold atom
  by_cases hx : i = 0
  · subst i
    by_cases hs : s = 0
    · subst s; simp; nlinarith [sq_nonneg a]
    simp [hs,Ne.symm hs]
    linarith
  by_cases he : i = s
  · subst i
    simp [hx]
    linarith
  have : s-i ≠ 0 := by omega
  simp [hx,he,this]

theorem square_atom (a : ℝ) (w : ℕ → ℝ) (s : ℕ) :
    2*a*w s + square w s ≤ square (atom a w) s := by
  have h := sum_le_sum (s:=range (s+1))
    (fun i hi => at_point a w (show i ≤ s from Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [sum_add_distrib,sum_add_distrib] at h
  have h₁ : (∑ i ∈ range (s+1), if i=0 then a*w s else 0) = a*w s := by simp
  have h₂ : (∑ i ∈ range (s+1), if i=s then a*w s else 0) = a*w s := by simp
  rw [h₁,h₂] at h
  unfold square
  linarith

theorem divide_sum (n : ℕ) (f : ℕ → ℝ) (a : ℝ) :
    (∑ i ∈ range n, f i) / a = ∑ i ∈ range n, f i / a := by
  simp only [div_eq_mul_inv,sum_mul]

theorem square_div (w : ℕ → ℝ) (a : ℝ) (s : ℕ) :
    square (fun i => w i / a) s = square w s / a^2 := by
  rw [square,square,divide_sum]
  exact sum_congr rfl (fun _ _ => by rw [div_mul_div_comm,sq])

theorem total_div (w : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    total n (fun i => w i / a) = total n w / a := by
  rw [total,total,divide_sum]

end
end Rohrbach
