import Conjectures.RohrbachCore

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


variable {R : ℕ}

def flat (R : ℕ) (w : ℕ → ℝ) (i : ℕ) := w (i/R)

def prev (w : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ range j, w i * w (j-1-i)

theorem split_sum (m R : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (m*R), f i = ∑ j ∈ range m, ∑ i ∈ range R, f (j*R+i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem flat_at (w : ℕ → ℝ) (i : ℕ) (hs : s < R) : flat R w (i*R+s) = w i := by
  rw [flat,Nat.div_eq_of_lt_le (by omega : i*R ≤ i*R+s) (by rw [Nat.succ_mul];omega)]

theorem total_flat (w : ℕ → ℝ) (n R : ℕ) :
    total (n*R) (flat R w) = R * total n w := by
  rw [total,total,split_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr (s₂:=range R) (g:=fun _ => w i) rfl (fun t ht =>
    flat_at w i (mem_range.mp ht)),sum_const,card_range,nsmul_eq_mul]

theorem no_carry (w : ℕ → ℝ) (hi : i ≤ j) (hr : r < R) (ht : t ≤ r) :
    flat R w (j*R+r-(i*R+t)) = w (j-i) := by
  have hu := Nat.mul_le_mul_right R hi
  rw [show j*R+r-(i*R+t) = (j-i)*R+(r-t) by rw [Nat.sub_mul];omega]
  exact flat_at _ _ (by omega)

theorem carry (w : ℕ → ℝ) (hi : i < j) (hr : r < R) (ht : t < R-(r+1)) :
    flat R w (j*R+r-(i*R+(r+1+t))) = w (j-1-i) := by
  have hu := Nat.mul_le_mul_right R (show i+1 ≤ j from hi)
  rw [Nat.succ_mul] at hu
  rw [show j*R+r-(i*R+(r+1+t)) = (j-1-i)*R+(R-1-t) by
    rw [Nat.sub_mul,Nat.sub_mul,one_mul];omega]
  exact flat_at _ _ (by omega)

end
end Rohrbach
