import Conjectures.NonpowerWordSurplus

/-! Count each cycle with weight at least t. Merging a cycle of mass
at most t/2 costs at least t/2 in this statistic. A split can increase
it only at a pair of endpoints at directed distance at most tN. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {N : ℕ} {t : ℝ}

def floorMass (t : ℝ) (W : Perm (Fin (N+1))) : ℝ :=
  t * cycleStatistic (N+1) W + surplus t W

def arcLoss (t : ℝ) (W : Perm (Fin (N+1))) (u v : Fin (N+1)) : ℝ :=
  2*t * (arcFlag t W u v + arcFlag t W v u)

variable {W : Perm (Fin (N+1))} {u v : Fin (N+1)}

theorem floor_merge (ht : 0 < t) (hd : ¬ W.SameCycle u v) :
    floorMass t (W * swap u v) - floorMass t W +
      t/2 * atMost (t/2) (localMass W u) ≤ 0 := by
  have hc : cycleStatistic (N+1) (W * swap u v) - cycleStatistic (N+1) W = -1 := by
    have hn : u ≠ v := fun h => hd (h ▸ SameCycle.refl _ _)
    rw [cycleStatistic,cycleStatistic,cycle_step,ite_eq_right hn,ite_eq_right hd]
  have h := (excess_gain ht (localMass_bounds W u).1.le (localMass_bounds W v).1.le).2
  have he := additive_merge hd (excess t)
  have hct := congrArg (fun r : ℝ => t * r) hc
  unfold floorMass surplus atMost
  split
  · linarith [h.trans (min_le_right _ _)]
  · linarith [h.trans (min_le_left _ _)]

theorem floor_split (ht : 0 < t) (hn : u ≠ v) (hs : W.SameCycle u v) :
    floorMass t (W * swap u v) - floorMass t W +
      t/2 * atMost (t/2) (localMass W u) ≤ arcLoss t W u v := by
  let Q := W * swap u v
  have hd := split_separation hn hs
  have he : localMass W u = localMass Q u + localMass Q v := by
    have hh := merged_mass hd
    rwa [mul_swap_mul_self] at hh
  have hc : cycleStatistic (N+1) Q - cycleStatistic (N+1) W = 1 := by
    rw [cycleStatistic,cycleStatistic,cycle_step,ite_eq_right hn,ite_eq_left hs]
  have hf : floorMass t Q - floorMass t W =
      t + (excess t (localMass Q u) + excess t (localMass Q v) -
        excess t (localMass W u)) := by
    have hd' : surplus t Q - surplus t W =
        excess t (localMass Q u) + excess t (localMass Q v) - excess t (localMass W u) :=
      additive_split hn hs (excess t)
    unfold floorMass
    linarith [congrArg (fun r : ℝ => t * r) hc]
  rw [hf]
  have h' := (excess_gain ht (localMass_bounds Q u).1.le (localMass_bounds Q v).1.le).1
  have hlo : 0 ≤ arcFlag t W u v + arcFlag t W v u :=
    add_nonneg (arcFlag_nonneg _ _ _ _) (arcFlag_nonneg _ _ _ _)
  unfold arcLoss
  by_cases h : localMass Q u ≤ t ∨ localMass Q v ≤ t
  · have hb : 1 ≤ arcFlag t W u v + arcFlag t W v u := by
      rcases h with h|h
      · have hr : ¬ (W * swap v u).SameCycle v u := by
          rw [swap_comm]
          exact fun e => hd e.symm
        rw [show arcFlag t W v u = 1 from arcFlag_of_split ht hr (by rw [swap_comm]; exact h)]
        exact le_add_of_nonneg_left (arcFlag_nonneg _ _ _ _)
      · rw [arcFlag_of_split ht hd h]
        exact le_add_of_nonneg_right (arcFlag_nonneg _ _ _ _)
    have hm := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*t)
    rw [he]
    unfold atMost
    split <;> linarith
  · push Not at h
    have hv : t ≤ localMass W u := by linarith [h.1,h.2]
    rw [excess_full h.1.le,excess_full h.2.le,excess_full hv, atMost,
      ite_eq_right (by linarith : ¬ localMass W u ≤ t/2)]
    linarith [mul_nonneg (by positivity : 0 ≤ 2*t) hlo]

theorem floor_step (ht : 0 < t) (W : Perm (Fin (N+1))) (u v : Fin (N+1)) :
    floorMass t (W * swap u v) - floorMass t W +
      t/2 * atMost (t/2) (localMass W u) ≤ arcLoss t W u v := by
  by_cases hn : u = v
  · subst v
    have h : arcFlag t W u u = 1 := ite_eq_left (mem_arc.mpr ⟨0,Nat.succ_pos _,by simp⟩)
    rw [show swap u u = (1 : Perm (Fin (N+1))) from swap_self u,mul_one,arcLoss,h]
    unfold atMost
    split <;> linarith
  by_cases hs : W.SameCycle u v
  · exact floor_split ht hn hs
  · exact (floor_merge ht hs).trans (mul_nonneg (by positivity)
      (add_nonneg (arcFlag_nonneg _ _ _ _) (arcFlag_nonneg _ _ _ _)))

end
end FerayNonpower
