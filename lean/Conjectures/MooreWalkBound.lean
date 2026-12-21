import Conjectures.MooreWalkMatrix

/-! Branching counts, allowing irregular degrees. -/

namespace MooreGap.Walk
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]

def volume (k : ℕ) (u : V) : ℕ := ∑ v, (ball G k u v).card

theorem volume_eq (k : ℕ) (u : V) :
    volume G k u = 1 + ∑ j ∈ range k, ∑ v, count G (j+1) u v := by
  induction k with
  | zero =>
    have eq (v) : ball G 0 u v = paths G 0 u v := by ext; simp [mem_ball,mem_paths]
    simp only [volume,eq]
    change (∑ v, count G 0 u v) = _
    simp [count_zero]
  | succ k ih =>
    rw [sum_range_succ,← add_assoc, ← ih]
    simp only [volume,ball_step,sum_add_distrib]

variable {G} {d : ℕ}

theorem tail_min (h : ∀ v, d ≤ G.degree v) (n : ℕ) {z u : V} (e : G.Adj z u) :
    (d-1)^n ≤ ∑ v, tailCount G n z u v := by
  induction n generalizing z u with
  | zero => simp [tail_zero e.symm.ne]
  | succ n ih =>
    simp only [tail_step]
    rw [sum_comm,pow_succ']
    have l : d-1 ≤ ((G.neighborFinset u).erase z).card := by
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr e.symm),card_neighborFinset_eq_degree]
      exact Nat.sub_le_sub_right (h u) _
    refine (Nat.mul_le_mul_right _ l).trans ?_
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s := (G.neighborFinset u).erase z) (fun w hw =>
        ih ((G.mem_neighborFinset _ _).mp (mem_erase.mp hw).2)))

theorem tail_max (h : ∀ v, G.degree v ≤ d) (n : ℕ) {z u : V} (e : G.Adj z u) :
    ∑ v, tailCount G n z u v ≤ (d-1)^n := by
  induction n generalizing z u with
  | zero => simp [tail_zero e.symm.ne]
  | succ n ih =>
    simp only [tail_step]
    rw [sum_comm,pow_succ']
    have l : ((G.neighborFinset u).erase z).card ≤ d-1 := by
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr e.symm),card_neighborFinset_eq_degree]
      exact Nat.sub_le_sub_right (h u) _
    refine le_trans ?_ (Nat.mul_le_mul_right _ l)
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s := (G.neighborFinset u).erase z) (fun w hw =>
        ih ((G.mem_neighborFinset _ _).mp (mem_erase.mp hw).2)))

theorem volume_min (h : ∀ v, d ≤ G.degree v) (k : ℕ) (u : V) :
    1 + G.degree u * (∑ j ∈ range k, (d-1)^j) ≤ volume G k u := by
  rw [volume_eq,mul_sum]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro j _
  simp only [count_step]
  rw [sum_comm]
  simpa only [sum_const,smul_eq_mul,card_neighborFinset_eq_degree] using
    (sum_le_sum (s := G.neighborFinset u) (fun w hw =>
      tail_min h j ((G.mem_neighborFinset _ _).mp hw)))

theorem volume_max (h : ∀ v, G.degree v ≤ d) (k : ℕ) (u : V) :
    volume G k u ≤ 1 + G.degree u * (∑ j ∈ range k, (d-1)^j) := by
  rw [volume_eq,mul_sum]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro j _
  simp only [count_step]
  rw [sum_comm]
  simpa only [sum_const,smul_eq_mul,card_neighborFinset_eq_degree] using
    (sum_le_sum (s := G.neighborFinset u) (fun w hw =>
      tail_max h j ((G.mem_neighborFinset _ _).mp hw)))

end
end MooreGap.Walk
