import Conjectures.JointWordDrift
import Conjectures.NonpowerWordRankedStationarity

/-! Marginal stationarity for each signed circuit. The count and the ranked
statistics use the same positive-word cycle geometry after the order and
multiplicity of the selected signed generator have been determined. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology
open scoped Classical
noncomputable section

namespace Circuits

variable {I A : Type*} [Fintype I] [Fintype A] {c : Circuits I A}
    {target : A → Bool} {len : I → ℕ} {s : c.Starts} {i : I}
    (ht : ∀ a, target (c.flip a) = !target a) (b : {a // target a = true})
    {n N : ℕ} [NeZero n]

/-- Signed multiplicity in the circuit based at i. -/
def multiplicityAt (c : Circuits I A) (b : {a // target a = true}) (i : I)
    (n : ℕ) [NeZero n] := occurrences (c.mask (n := n) b i) true n

omit [Fintype I] in
theorem drift_iterated [NeZero N] (i : I) (F : Perm (Fin N) → ℝ) :
    drift ht b i n F = uniformMean (fun g : {a // target a = true} → Perm (Fin N) =>
      (oneCut^[c.multiplicityAt b i n] F) (walk ht g i n) - F (walk ht g i n)) := by
  have hh (g : {a // target a = true} → Perm (Fin N)) :
      reference ht b g i n F = (oneCut^[c.multiplicityAt b i n] F) (walk ht g i n) -
        F (walk ht g i n) := by
    unfold multiplicityAt
    rw [← iterate_cut (c.mask (n := n) b i) true F (walk ht g i n) le_rfl]
    unfold reference cutChange pairMean
    simp only [mean_sub,mean_const]
    congr!
  unfold drift
  rw [← funext hh]
  congr!

theorem Roots.count_stationary (h : c.Roots len) (hi : s.base i = i) (hn : len i = n) :
    Tendsto (fun N => uniformMean (fun g : {a // target a = true} → Perm (Fin N) =>
      (oneCut^[c.multiplicityAt b i n] (cycleStatistic N)) (walk ht g i n) -
        cycleStatistic N (walk ht g i n))) atTop (𝓝 0) := by
  have hd := h.drift_limit ht b hi hn (Nat.cast_nonneg n)
    (Eventually.of_forall (cycles_bounded _ true)) (cycle_covers _ true)
  refine hd.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have : NeZero N := ⟨hN.ne'⟩
  exact drift_iterated ht b i (cycleStatistic N)

variable {F : (ℕ → ℝ) → ℝ}

theorem Roots.sample_rank_drift (h : c.Roots len) (hi : s.base i = i) (hn : len i = n)
    (m : ℕ) (hF : Continuous F) :
    Tendsto (fun N => drift ht b i n (sampleRankTest (N := N) m F)) atTop (𝓝 0) := by
  obtain ⟨M,hM,hb⟩ := rank_bound hF
  let H := fun r : Fin m → Fin m → Prop => F (blockRanks r)
  have hH : ∀ r, |H r| ≤ M := fun _ => hb _ (blockRanks_bounds _)
  refine h.drift_limit ht b hi hn (M := 2*M) (by positivity) ?_
    (sample_covers (c.mask (n := n) b i) true hM hH)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have : NeZero N := ⟨hN.ne'⟩
  exact sample_change_bound _ true hH

omit [Fintype I] in
theorem drift_difference [NeZero N] (i : I) (n : ℕ) [NeZero n]
    {f g : Perm (Fin N) → ℝ} {η : ℝ}
    (h : ∀ W, |f W - g W| ≤ η) : |drift ht b i n f - drift ht b i n g| ≤ η + η := by
  rw [drift_iterated,drift_iterated]
  refine mean_diff ?_
  intro a
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (iterated_diff h _ _) (h _))

theorem Roots.ranked_stationary (h : c.Roots len) (hi : s.base i = i) (hn : len i = n)
    (hF : Continuous F) :
    Tendsto (fun N => uniformMean (fun g : {a // target a = true} → Perm (Fin N) =>
      (oneCut^[c.multiplicityAt b i n] (rankTest F)) (walk ht g i n) -
        rankTest F (walk ht g i n))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,_,hm⟩ := rank_uniform_approx hF (show 0 < ε / 4 by positivity)
  have hs := (Metric.tendsto_nhds.mp (h.sample_rank_drift ht b hi hn m hF)) _ (half_pos hε)
  filter_upwards [eventually_gt_atTop (0 : ℕ),hs] with N hN hsmall
  have : NeZero N := ⟨hN.ne'⟩
  have hd := drift_difference ht b i n (hm N hN)
  rw [abs_sub_comm] at hd
  rw [Real.dist_eq,sub_zero] at hsmall ⊢
  rw [← drift_iterated ht b i (rankTest F)]
  have ha := (abs_sub_abs_le_abs_sub _ _).trans hd
  linarith only [ha,hsmall]

end Circuits

end
end FerayNonpower.Joint
