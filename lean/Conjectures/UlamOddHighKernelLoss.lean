import Conjectures.UlamOddHighHeavy
import Conjectures.UlamOddHighLinks

/-! Each retained target link keeps at least half its edges after all previously used vertices and future petals are excluded. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real
variable {V : Type} [DecidableEq V] {n m d r j k i h b : ℕ} {A B J : System V}
  {S T I U : Finset V} {x : V} {t z : ℝ}

variable [Fintype V]

theorem target_left {H : ℕ} (a : Uniform (arity d) A) (b : Uniform (arity d) B)
    (same : A.card = B.card) (pos : 0 < B.card)
    (no : ¬ Hit A B h) (miss : d ∉ sizes A (arity d) h) (hh : h ≤ H)
    (room : 8*(arity d)^(d+2)*H^(d+3)*((Fintype.card V)^d)^2 ≤ B.card^2)
    (size : S.card = d) (mass : B.card ≤ 2*(arity d*h)^d*codegree B S)
    (few : U.card ≤ 2*(arity d * H)) :
    codegree B S ≤ 2*(avoid (around B S) U).card := by
  let R := (arity d*H)^d
  let L := (Fintype.card V)^d * (arity d * H) * (H*(Fintype.card V)^d)
  have bound (x) (_ : x ∈ U) : degree (around B S) x * B.card ≤ L := by
    by_cases hx : x ∈ S
    · have e : ((around B S).filter fun e => x ∈ e) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun e he => disjoint_left.mp
          (mem_around.mp (mem_filter.mp he).1).1 (mem_filter.mp he).2 hx
      rw [degree,e,card_empty,zero_mul]
      exact Nat.zero_le _
    rw [← outside_degree B hx,← same]
    refine (target_cost a b no miss (by rw [card_insert_of_notMem hx,size])).trans ?_
    unfold L
    gcongr
  let loss := ∑ x ∈ U, degree (around B S) x
  have total : loss * B.card ≤ 2*(arity d*H)*L := by
    unfold loss
    rw [sum_mul]
    refine (sum_le_sum bound).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ few
  have paid : 4*R*loss ≤ B.card := by
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      _ ≤ 4*R*(2*(arity d*H)*L) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ total
      _ = 8*(arity d)^(d+2)*H^(d+3)*((Fintype.card V)^d)^2 := by
        unfold R L
        rw [mul_pow,pow_add,pow_add]
        ring
      _ ≤ _ := room.trans_eq (sq _)
  have lower : B.card ≤ 2*R*codegree B S := mass.trans (by unfold R; gcongr)
  have p : 0 < 2*R := Nat.pos_of_mul_pos_right (pos.trans_le lower)
  have le : 2*loss ≤ codegree B S :=
    Nat.le_of_mul_le_mul_left ((show 2*R*(2*loss) = 4*R*loss by ring).trans_le
      (paid.trans lower)) p
  have u := avoid_loss (around B S) U
  rw [around_card] at u
  unfold loss at le
  omega

end
end Ulam.Odd.High
