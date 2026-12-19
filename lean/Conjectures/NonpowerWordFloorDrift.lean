import Conjectures.NonpowerWordFloorMass

/-! Average the floor-mass inequality over the two endpoints and then the
whole stack. The first cut alone detects the initial small-cycle mass. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {N n : ℕ} {t : ℝ}

def arcCost (t : ℝ) (N : ℕ) := 4*t * (t + 1 / (N+1))

theorem mean_arcLoss (ht : 0 < t) (W : Perm (Fin (N+1))) :
    pairMean (arcLoss t W) ≤ arcCost t N := by
  have hu : pairMean (arcFlag t W) ≤ t + 1 / (N+1) :=
    (mean_mono (fun x => arcFlag_mean ht W x)).trans_eq (mean_const _)
  have he : pairMean (arcLoss t W) = 4*t * pairMean (arcFlag t W) := by
    unfold arcLoss pairMean
    simp only [mean_smul,mean_add]
    rw [← mean_comm (arcFlag t W)]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem floor_one (ht : 0 < t) (W : Perm (Fin (N+1))) :
    oneCut (floorMass t) W - floorMass t W +
      t/2 * localTest (atMost (t/2)) W ≤ arcCost t N := by
  have ha := mean_mono (fun u => mean_mono (floor_step ht W u))
  have hh := ha.trans (mean_arcLoss ht W)
  simp only [mean_add,mean_smul,mean_sub,mean_const] at hh
  exact hh

theorem floor_upper (ht : 0 < t) (W : Perm (Fin (N+1))) :
    oneCut (floorMass t) W - floorMass t W ≤ arcCost t N := by
  have hp : 0 ≤ localTest (atMost (t/2)) W := by
    rw [← mean_const (X := Fin (N+1)) 0]
    refine mean_mono (g := fun z => atMost (t/2) (localMass W z)) ?_
    intro z
    unfold atMost
    split <;> norm_num
  exact (le_add_of_nonneg_right (mul_nonneg (half_pos ht).le hp)).trans (floor_one ht W)

theorem floor_increment (ht : 0 < t) (r : ℕ) (W : Perm (Fin (N+1))) :
    (oneCut^[r+1] (floorMass t)) W - (oneCut^[r] (floorMass t)) W ≤ arcCost t N := by
  induction r generalizing W with
  | zero => exact floor_upper ht W
  | succ r ih =>
    rw [Function.iterate_succ_apply' oneCut (r+1)]
    conv => lhs; rhs; rw [Function.iterate_succ_apply' oneCut r]
    have hh := mean_mono (fun u : Fin (N+1) =>
      mean_mono (fun v : Fin (N+1) => ih (W * swap u v)))
    simp only [mean_const,mean_sub] at hh
    exact hh

theorem floor_stack (ht : 0 < t) {r : ℕ} (hr : 0 < r) (W : Perm (Fin (N+1))) :
    (oneCut^[r] (floorMass t)) W - floorMass t W +
      t/2 * localTest (atMost (t/2)) W ≤ (r : ℝ) * arcCost t N := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with e|h
    · subst r
      simpa using floor_one ht W
    · rw [Nat.cast_succ]
      linarith [floor_increment ht r W, ih h]

variable [NeZero n]

theorem word_small_bound (w : Fin n → Bool) (b : Bool) (hr : 0 < occurrences w b n)
    (ht : 0 < t) (N : ℕ) :
    drift w b (floorMass (N := N) t) + t/2 * wordMark w (atMost (t/2)) N ≤
      (occurrences w b n : ℝ) * arcCost t N := by
  have h := mean_mono (fun g : Bool → Perm (Fin (N+1)) =>
    floor_stack ht hr (prefixPerm w g n))
  rw [mean_add,mean_smul,mean_const] at h
  rw [drift_iterate,wordMark,← mean_mark_word]
  exact h

theorem floor_drift {w : Fin n → Bool} (hw : NonPower w) (b : Bool) (ht : 0 < t) :
    Tendsto (fun N => drift w b (floorMass (N := N) t)) atTop (𝓝 0) := by
  have hl : Tendsto (fun N : ℕ => N+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  have h := (((cycle_drift_tendsto_zero hw b).comp hl).const_mul t).add (surplus_drift hw b ht)
  rw [mul_zero,zero_add] at h
  refine h.congr fun N => ?_
  simp only [Function.comp_apply]
  unfold drift referenceChange pairMean cutChange floorMass cycleStatistic
  simp only [mean_sub,mean_smul,mean_add]
  ring

end
end FerayNonpower
