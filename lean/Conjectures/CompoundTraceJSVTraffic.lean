import Conjectures.CompoundTraceJSVEnergy

/-! # Summing the energy along a one-ended route -/

namespace CompoundTrace.RandomTape.JSV
open Finset
noncomputable section

variable {n : ℕ} (M : Input n) (H : Holes n) (g : State n → ℝ)

def closing (a : Fin n) (s : Track n) :=
  if s.2.2 a = s.2.1 s.1 then fee M H g (none,s.2.1) else 0

def visit (a : Fin n) (s : Track n) :=
  load M H a s * (2*fee M H g (current s) + closing M H g a s)

def routeCharge (a : Fin n) (p : Duo n) :=
  openMass M H a p.1 * full M p.2 *
    (g (some a,p.1) - g (none,(exchange {a} p).1))^2

namespace Balanced

variable {M H} (b : Balanced M H)
include b

theorem closing_nn (a : Fin n) (s : Track n) : 0 ≤ closing M H g a s :=
  ite_nonneg (b.fee_nn _ _) le_rfl

theorem visit_nn (a : Fin n) (s : Track n) : 0 ≤ visit M H g a s :=
  mul_nonneg (b.load_pos _ _).le
    (add_nonneg (mul_nonneg (by norm_num) (b.fee_nn _ _)) (b.closing_nn _ _ _))

private theorem route_cost (a : Fin n) (p : Duo n) {d : ℕ} (c : Circuit (next p) a d) :
    (g (some a,p.1) - g (none,(exchange {a} p).1))^2 ≤
      n * ∑ i ∈ range (d+1), (2 * fee M H g (current (walk a p i)) +
        closing M H g a (walk a p i)) := by
  let endpt : State n := (none,(exchange {a} p).1)
  let f := fun i => if i ≤ d then current (walk a p i) else endpt
  let u := fun i => fee M H g (f i)
  have e : ∀ i ≤ d, f i = current (walk a p i) := fun i hi => ite_eq_left hi
  have ed : f (d+1) = endpt := ite_eq_right (by omega)
  have h (i : ℕ) (hi : i ≤ d) : (g (f i) - g (f (i+1)))^2 ≤ u i + u (i+1) := by
    unfold u
    rw [e i hi]
    rcases eq_or_lt_of_le hi with eq|lt
    · subst i
      rw [ed]
      let x := (walk a p d).1
      apply b.move_fee _ x x
      simp [current,move,x,endpt,c.finish.1]
    rw [e _ lt,walk_step]
    rcases current_step a (walk a p i) with eq|step
    · rw [eq,sub_self,zero_pow (by decide : 2 ≠ 0)]
      exact add_nonneg (b.fee_nn _ _) (b.fee_nn _ _)
    exact b.move_fee _ _ _ step
  have r := path_cost (fun i => g (f i)) u (fun i => b.fee_nn _ _) c.bound h
  have init : f 0 = (some a,p.1) := e _ (Nat.zero_le _)
  rw [init,ed] at r
  refine r.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
  rw [sum_add_distrib,← mul_sum]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sum_le_sum
    intro i hi
    unfold u
    rw [e i (Nat.le_of_lt_succ (mem_range.mp hi))]
  refine le_trans ?_ (single_le_sum (f:=fun i => closing M H g a (walk a p i))
    (fun _ _ => b.closing_nn _ _ _) (self_mem_range_succ d))
  unfold u closing
  rw [ed,c.finish.2,walk_hole,ite_eq_left rfl,c.finish.1]

theorem route_visit (a : Fin n) (p : Duo n) :
    routeCharge M H g a p ≤ (n:ℝ) * ∑ i ∈ range n, visit M H g a (walk a p i) := by
  obtain ⟨d,c⟩ := circuit_exists (next p) a
  have w := mul_nonneg (b.open_pos a p.1).le (b.full_pos p.2).le
  refine (mul_le_mul_of_nonneg_left (b.route_cost g a p c) w).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono c.bound)
    (fun i _ _ => b.visit_nn g a (walk a p i)))
  apply sum_le_sum
  intro i hi
  rw [visit,load_eq M H a p c (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem all_visits (a : Fin n) :
    ∑ p, routeCharge M H g a p ≤
      n * (n:ℝ) * ∑ s, visit M H g a s := by
  refine (sum_le_sum (fun p _ => b.route_visit g a p)).trans ?_
  rw [← mul_sum,sum_comm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h (i : ℕ) : ∑ p, visit M H g a (walk a p i) ≤ ∑ s, visit M H g a s := by
    rw [← sum_image (f:=visit M H g a) (walk_injective a i).injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => b.visit_nn _ _ _
  refine (sum_le_sum (s:=range n) fun i _ => h i).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]

end Balanced
end
end CompoundTrace.RandomTape.JSV
