import Conjectures.JointWordRanked
import Conjectures.NonpowerWordKernelPowers

/-! No loss of mass in the signed marginal problem. Only one generator
at a time is needed. We average over labels directly, so no invariance
under conjugation is needed to estimate the mass in short cycles. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

namespace Circuits

variable {I A : Type*} [Fintype I] [Fintype A] {c : Circuits I A}
    {target : A → Bool} {len : I → ℕ} {s : c.Starts} {i : I}
    (ht : ∀ a, target (c.flip a) = !target a) (b : {a // target a = true})
    {n : ℕ} [NeZero n]

/-- Averages with degree N+1 so the measured partitions have unit mass. -/
def ranks (i : I) (n : ℕ) (F : (ℕ → ℝ) → ℝ) (N : ℕ) : ℝ :=
  uniformMean fun g : {a // target a = true} → Perm (Fin (N+1)) =>
    F (rankedCycles N (walk ht g i n))

def smallMass (i : I) (n : ℕ) (t : ℝ) (N : ℕ) : ℝ :=
  uniformMean fun g : {a // target a = true} → Perm (Fin (N+1)) =>
    localTest (atMost t) (walk ht g i n)

omit [Fintype I] [Fintype A] in
theorem positive_steps (ht : ∀ a, target (c.flip a) = !target a) (i : I) (n : ℕ) [NeZero n] :
    ∃ d : {a // target a = true}, 0 < c.multiplicityAt d i n := by
  have hit : ∃ d : {a // target a = true}, c.hit d i := by
    cases ha : target (c.name i) with
    | true => exact ⟨⟨_,ha⟩,Or.inl rfl⟩
    | false => exact ⟨⟨c.flip (c.name i),by rw [ht,ha]; rfl⟩,Or.inr (c.invol _).symm⟩
  obtain ⟨d,hd⟩ := hit
  refine ⟨d,occurrences_positive (i := (0 : Fin n)) ?_⟩
  exact decide_eq_true (by simpa using hd)

theorem Roots.original_drift (h : c.Roots len) (hi : s.base i = i) (hn : len i = n)
    {F : (ℕ → ℝ) → ℝ} (hF : Continuous F) :
    Tendsto (fun N => drift ht b i n (fun W : Perm (Fin (N+1)) => F (rankedCycles N W)))
      atTop (𝓝 0) := by
  have hl : Tendsto (fun N : ℕ => N+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  refine ((h.ranked_stationary ht b hi hn hF).comp hl).congr ?_
  intro N
  rw [drift_iterated]
  have he : rankTest (N := N+1) F = fun W => F (rankedCycles N W) := by
    funext W
    rw [rankTest,blockRanks_eq_rankedCycles]
  simp only [Function.comp_apply,he]

theorem Roots.floor_drift (h : c.Roots len) (hi : s.base i = i) (hn : len i = n)
    {t : ℝ} (hp : 0 < t) :
    Tendsto (fun N => drift ht b i n (floorMass (N := N) t)) atTop (𝓝 0) := by
  obtain ⟨F,hF,he⟩ := surplus_rank hp
  have hs : Tendsto (fun N => drift ht b i n (surplus (N := N) t)) atTop (𝓝 0) := by
    simp_rw [he]
    exact h.original_drift ht b hi hn hF
  have hl : Tendsto (fun N : ℕ => N+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  have hd : Tendsto (fun N => drift ht b i n (cycleStatistic (N+1))) atTop (𝓝 0) := by
    refine ((h.count_stationary ht b hi hn).comp hl).congr ?_
    intro N
    exact (drift_iterated ht b i (cycleStatistic (N+1))).symm
  have hu := (hd.const_mul t).add hs
  rw [mul_zero,zero_add] at hu
  refine hu.congr fun N => ?_
  unfold drift reference pairMean cutChange floorMass cycleStatistic
  simp only [mean_sub,mean_smul,mean_add]
  ring

omit [Fintype I] in
theorem floor_estimate {t : ℝ} (hp : 0 < t) (hr : 0 < c.multiplicityAt b i n) (N : ℕ) :
    drift ht b i n (floorMass (N := N) t) + t/2 * smallMass ht i n (t/2) N ≤
      (c.multiplicityAt b i n : ℝ) * arcCost t N := by
  have hh := mean_mono fun g : {a // target a = true} → Perm (Fin (N+1)) =>
    floor_stack hp hr (walk ht g i n)
  rw [mean_add,mean_smul,mean_const] at hh
  rw [drift_iterated]
  exact hh

theorem Roots.short_bound (h : c.Roots len) (hi : s.base i = i) (hn : len i = n)
    (hr : 0 < c.multiplicityAt b i n) {t ε : ℝ} (hp : 0 < t) (he : 0 < ε) :
    ∀ᶠ N in atTop, smallMass ht i n t N ≤ 16 * c.multiplicityAt b i n * t + ε := by
  let r : ℝ := c.multiplicityAt b i n
  have hl : Tendsto (fun N : ℕ => (r * arcCost (2*t) N -
      drift ht b i n (floorMass (N := N) (2*t))) / t) atTop (𝓝 (16*r*t)) := by
    have hz := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hf := (((hz.const_add (2*t)).const_mul (4*(2*t))).const_mul r).sub
      (h.floor_drift ht b hi hn (show 0 < 2*t by positivity))
    unfold arcCost
    convert hf.div_const t using 2
    field_simp
    ring
  filter_upwards [hl.eventually (gt_mem_nhds (lt_add_of_pos_right _ he))] with N hN
  refine le_trans ?_ hN.le
  rw [le_div_iff₀ hp,le_sub_iff_add_le,add_comm,mul_comm (smallMass _ _ _ _ _) t]
  have hu := floor_estimate ht b (show 0 < 2*t by positivity) hr N
  rwa [show 2*t/2 = t by ring] at hu

theorem Roots.tight (h : c.Roots len) (hi : s.base i = i) (hn : len i = n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ᶠ N in atTop, ∀ k ≥ m, ranks ht i n (headSum k) N ∈ Set.Icc (1 - ε) 1 := by
  obtain ⟨d,hd⟩ := positive_steps ht i n
  let t := ε / (32 * (c.multiplicityAt d i n : ℝ))
  have hp : 0 < t := by unfold t; positivity
  obtain ⟨m,hm⟩ := cutoff_head hp
  refine ⟨m,?_⟩
  filter_upwards [h.short_bound ht d hi hn hd hp (half_pos hε)] with N hN
  have hs : smallMass ht i n t N ≤ ε := by
    refine hN.trans_eq ?_
    unfold t
    field_simp
    ring
  intro k hk
  have lb := mean_mono fun g : {a // target a = true} → Perm (Fin (N+1)) =>
    (hm N (walk ht g i n)).trans (head_mono _ hk)
  rw [mean_sub,mean_const] at lb
  have ub := mean_mono fun g : {a // target a = true} → Perm (Fin (N+1)) =>
    head_le_one (walk ht g i n) k
  rw [mean_const] at ub
  exact ⟨(sub_le_sub_left hs _).trans lb,ub⟩

end Circuits

end
end FerayNonpower.Joint
