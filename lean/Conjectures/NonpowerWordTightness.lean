import Conjectures.NonpowerWordSmallCycles

/-! No mass is lost in a ranked subsequential limit. For any accuracy,
some fixed number of ranks carries all but that much of the expected
mass in all sufficiently large degrees. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {n N : ℕ}

def headSum (m : ℕ) (x : ℕ → ℝ) := ∑ i ∈ range m, x i

theorem continuous_headSum (m : ℕ) : Continuous (headSum m) :=
  continuous_finsetSum _ fun i _ => continuous_apply i

theorem head_mono (W : Perm (Fin (N+1))) {a b : ℕ} (h : a ≤ b) :
    headSum a (rankedCycles N W) ≤ headSum b (rankedCycles N W) := by
  rw [← blockRanks_eq_rankedCycles]
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun i _ _ => (blockRanks_bounds _ i).1

theorem head_le_one (W : Perm (Fin (N+1))) (m : ℕ) :
    headSum m (rankedCycles N W) ≤ 1 := by
  have hh : headSum (firstLetters W).card (rankedCycles N W) = 1 := by
    simpa only [headSum,mean_const,mul_one] using (mean_by_ranks W (fun _ => 1)).symm
  rcases le_total m (firstLetters W).card with h|h
  · exact (head_mono W h).trans_eq hh
  rw [← hh]
  exact (sum_subset (range_mono h) (fun i _ hi =>
    ranked_zero W (Nat.le_of_not_gt (mt mem_range.mpr hi)))).symm.le

theorem cutoff_head {s : ℝ} (hs : 0 < s) :
    ∃ m : ℕ, ∀ N : ℕ, ∀ W : Perm (Fin (N+1)),
      1 - localTest (atMost s) W ≤ headSum m (rankedCycles N W) := by
  let f : ℝ → ℝ := fun x => 1 - atMost s x
  obtain ⟨m,hm⟩ := cutoff_mark (f := f) hs fun x hx => by
    simp only [f,atMost,ite_eq_left hx, sub_self]
  refine ⟨m,?_⟩
  intro N W
  have he := hm N W
  simp only [f,mean_sub,mean_const] at he
  unfold localTest
  rw [he]
  refine sum_le_sum (fun i _ => ?_)
  have hp : 0 ≤ rankedCycles N W i := by
    rw [← blockRanks_eq_rankedCycles]
    exact (blockRanks_bounds _ _).1
  apply mul_le_of_le_one_right hp
  apply sub_le_self
  unfold atMost
  split <;> norm_num

variable [NeZero n] {w : Fin n → Bool}

theorem expected_head (w : Fin n → Bool) {s : ℝ} (hs : 0 < s) :
    ∃ m : ℕ, ∀ N : ℕ, ∀ k ≥ m,
      1 - wordMark w (atMost s) N ≤ wordRanks w (headSum k) N := by
  obtain ⟨m,hm⟩ := cutoff_head hs
  refine ⟨m,?_⟩
  intro N k hk
  have h := mean_mono fun g : Bool → Perm (Fin (N+1)) =>
    (hm N (prefixPerm w g n)).trans (head_mono _ hk)
  unfold localTest at h
  rw [mean_sub,mean_const,mean_mark_word] at h
  exact h

/-- A fixed initial segment carries arbitrarily close to unit mass in mean,
uniformly over all longer segments, once the degree is large. -/
theorem ranked_tight (hw : NonPower w) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ᶠ N in atTop, ∀ k ≥ m,
      wordRanks w (headSum k) N ∈ Set.Icc (1 - ε) 1 := by
  obtain ⟨s,hs,he⟩ := small_cycles_tight hw hε
  obtain ⟨m,hm⟩ := expected_head w hs
  refine ⟨m,?_⟩
  filter_upwards [he] with N hN
  intro k hk
  refine ⟨(sub_le_sub_left hN 1).trans (hm N k hk),?_⟩
  exact (mean_mono fun g : Bool → Perm (Fin (N+1)) =>
    head_le_one (prefixPerm w g n) k).trans_eq (mean_const _)

theorem growing_head (hw : NonPower w) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun N => wordRanks w (headSum (k N)) N) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,hm⟩ := ranked_tight hw (half_pos hε)
  filter_upwards [hm,hk.eventually (eventually_ge_atTop m)] with N hN hk'
  obtain ⟨hl,hu⟩ := hN _ hk'
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu)]
  linarith

end
end FerayNonpower
