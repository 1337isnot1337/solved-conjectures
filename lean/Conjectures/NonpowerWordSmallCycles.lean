import Conjectures.NonpowerWordFloorDrift

/-! A direct small-cycle bound for positive non-power words. For a chosen
letter of multiplicity r > 0, the limiting upper probability of seeing a
cycle of relative size at most s at the mark is at most 16 r s. The proof
is entirely finite apart from the previously established drift limits. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {n : ℕ} [NeZero n] {w : Fin n → Bool} {b : Bool}

theorem small_cycle_bound (hw : NonPower w) (hr : 0 < occurrences w b n)
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ N in atTop, wordMark w (atMost s) N ≤ 16 * occurrences w b n * s + ε := by
  let r : ℝ := occurrences w b n
  have hl : Tendsto (fun N : ℕ => (r * arcCost (2*s) N -
      drift w b (floorMass (N := N) (2*s))) / s) atTop (𝓝 (16*r*s)) := by
    have hz := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have he := (((hz.const_add (2*s)).const_mul (4*(2*s))).const_mul r).sub
      (floor_drift hw b (show 0 < 2*s by positivity))
    unfold arcCost
    convert he.div_const s using 2
    field_simp
    ring
  filter_upwards [hl.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with N hN
  refine le_trans ?_ hN.le
  rw [le_div_iff₀ hs,le_sub_iff_add_le,add_comm,mul_comm (wordMark _ _ _) s]
  have h := word_small_bound w b hr (show 0 < 2*s by positivity) N
  rwa [show 2*s/2 = s by ring] at h

theorem small_cycles_tight (hw : NonPower w) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ N in atTop, wordMark w (atMost s) N ≤ ε := by
  let b := w 0
  have hr : 0 < occurrences w b n := occurrences_positive (i := 0) rfl
  let s := ε / (32 * (occurrences w b n : ℝ))
  have hs : 0 < s := by unfold s; positivity
  refine ⟨s,hs,?_⟩
  filter_upwards [small_cycle_bound hw hr hs (half_pos hε)] with N h
  refine h.trans_eq ?_
  unfold s
  field_simp
  ring

theorem vanishing_threshold (hw : NonPower w) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun N => wordMark w (atMost (s N)) N) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨t,ht,he⟩ := small_cycles_tight hw (half_pos hε)
  filter_upwards [he,hs.eventually (gt_mem_nhds ht)] with N hN hst
  have hn : 0 ≤ wordMark w (atMost (s N)) N := by
    unfold wordMark
    refine (mean_const (X := Bool → Perm (Fin (N+1))) 0).symm.le.trans (mean_mono ?_)
    intro g
    unfold atMost
    split <;> norm_num
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
  refine lt_of_le_of_lt ?_ (hN.trans_lt (half_lt_self hε))
  unfold wordMark
  apply mean_mono
  intro g
  unfold atMost
  split_ifs <;> linarith

end
end FerayNonpower
