import Conjectures.MooreGapDefs

namespace MooreGap.EvenWalk
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d m : ℕ}

theorem T_zero (d : ℕ) : T d 0 = 1 := by simp [T]

theorem T_step (d m : ℕ) : T d (m+1) = T d m + (d-1)^(m+1) :=
  sum_range_succ _ _

theorem T_one (hd : 1 ≤ d) : T d 1 = d := by
  rw [T_step,T_zero,pow_one]
  omega

theorem T_two (hd : 1 ≤ d) (m : ℕ) :
    T d (m+2) = T d m + d*(d-1)^(m+1) := by
  rw [T_step,T_step,pow_succ' _ (m+1),Nat.sub_mul,one_mul]
  have h := Nat.mul_le_mul_right ((d-1)^(m+1)) hd
  rw [one_mul] at h
  omega

theorem term_le {n : ℕ} (d : ℕ) (hn : n ≤ m) : (d-1)^n ≤ T d m :=
  single_le_sum (f:=fun i => (d-1)^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hn))

theorem count_min (mind : ∀ v, d ≤ G.degree v) (j : ℕ) (u : V) :
    G.degree u*(d-1)^j ≤ ∑ v, count G (j+1) u v := by
  simp only [count_step]
  rw [sum_comm]
  simpa only [sum_const,smul_eq_mul,card_neighborFinset_eq_degree] using
    (sum_le_sum (s := G.neighborFinset u) (fun w hw =>
      tail_min mind j ((G.mem_neighborFinset _ _).mp hw)))

theorem count_max (maxd : ∀ v, G.degree v ≤ d) (j : ℕ) (u : V) :
    ∑ v, count G (j+1) u v ≤ G.degree u*(d-1)^j := by
  simp only [count_step]
  rw [sum_comm]
  simpa only [sum_const,smul_eq_mul,card_neighborFinset_eq_degree] using
    (sum_le_sum (s := G.neighborFinset u) (fun w hw =>
      tail_max maxd j ((G.mem_neighborFinset _ _).mp hw)))

theorem vzero (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    volume G 0 u = 1 := by simp [volume,row_zero]

theorem vone (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    volume G 1 u = G.degree u := by
  rw [← card_neighborFinset_eq_degree,neighborFinset_eq_filter]
  simp [volume,row_one,count_one]

theorem vstep (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (u : V) :
    volume G (m+2) u = volume G m u + ∑ v, count G (m+2) u v := by
  simp only [volume,row_steps,sum_add_distrib]

theorem lower (hd : 1 ≤ d) (mind : ∀ v, d ≤ G.degree v) (m : ℕ) (u : V) :
    T d m ≤ volume G m u := by
  induction m using Nat.twoStepInduction with
  | zero => rw [vzero,T_zero]
  | one => rw [vone,T_one hd]; exact mind u
  | more n ih _ =>
    rw [T_two hd,vstep]
    exact Nat.add_le_add ih
      ((Nat.mul_le_mul_right _ (mind u)).trans (count_min mind _ _))

theorem upper (hd : 1 ≤ d) (maxd : ∀ v, G.degree v ≤ d) (m : ℕ) (u : V) :
    volume G m u ≤ T d m := by
  induction m using Nat.twoStepInduction with
  | zero => rw [vzero,T_zero]
  | one => rw [vone,T_one hd]; exact maxd u
  | more n ih _ =>
    rw [T_two hd,vstep]
    exact Nat.add_le_add ih
      ((count_max maxd _ _).trans (Nat.mul_le_mul_right _ (maxd u)))

theorem regular_volume (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d) (m : ℕ) (u : V) :
    volume G m u = T d m :=
  (upper hd (fun v => (reg v).le) m u).antisymm (lower hd (fun v => (reg v).ge) m u)

end
end MooreGap.EvenWalk
