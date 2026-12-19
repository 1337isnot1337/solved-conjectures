import Conjectures.SumCurveCore

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open Rohrbach

variable {T : Type} [Fintype T] (f : T → ℕ)

def capacity (K i : ℕ) := min K (num (edge f i))

def realRow (u : Rows n K) := u.2.val < capacity f K u.1.val

def shortage (n K : ℕ) := num (fun u : Rows n K => ¬ realRow f u)

theorem count_real (n K : ℕ) :
    num (fun u : Rows n K => realRow f u) =
      ∑ i ∈ range n, capacity f K i := by
  rw [num_pair,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  have hle : capacity f K i.val ≤ K := min_le_left _ _
  let p := fun j : Fin K => realRow f (i,j)
  let e : {j // p j} ≃ Fin (capacity f K i.val) :=
    { toFun := fun j => ⟨j.val.val,j.property⟩
      invFun := fun j => ⟨⟨j.val,j.isLt.trans_le hle⟩,j.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [num_card,Fintype.card_congr e,Fintype.card_fin]

theorem Profile.shortage_bound (h : Profile n w) (t : ℕ) :
    (shortage (mark (n:=n) w t) (2*n) (t^2):ℝ) ≤ (2*n-score n w)*(t:ℝ)^2 := by
  let u := mark (n:=n) w t
  have he := num_eq (fun p : Rows (2*n) (t^2) => realRow u p)
  rw [count_real,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at he
  have hh : (∑ i ∈ range (2*n), capacity u (t^2) i : ℕ) +
      shortage u (2*n) (t^2) = (2*n)*(t^2) := he
  have hx : score n w * (t:ℝ)^2 ≤
      ((∑ i ∈ range (2*n), capacity u (t^2) i : ℕ):ℝ) := by
    rw [score,sum_mul,Nat.cast_sum]
    apply sum_le_sum
    intro i _
    rw [capacity,Nat.cast_min,Nat.cast_pow]
    have hl := h.representations t i
    change square w i * (t:ℝ)^2 ≤ 2*(num (edge u i):ℝ) at hl
    exact le_min ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans_eq
      (one_mul _)) ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      (by linarith))
  have hc := congrArg (Nat.cast : ℕ → ℝ) hh
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at hc
  change (shortage u (2*n) (t^2):ℝ) ≤ _
  linarith

end
end SumCurve
