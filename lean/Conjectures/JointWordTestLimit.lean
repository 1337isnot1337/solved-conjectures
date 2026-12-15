import Conjectures.JointWordMatches

/-! A sequential criterion for passing a test through an arbitrary
fixed number of transitions. The discrete test itself may vary with
the degree of the permutation. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {P G : Type} {F : ℕ → SlotTest P G} {L : SlotTest P G}

def TestLimit (F : ℕ → SlotTest P G) (L : SlotTest P G) :=
  ∀ {φ : ℕ → ℕ}, Tendsto φ atTop atTop → ∀ {Z z}, Matches Z z →
    Tendsto (fun n => F (φ n) (Z n)) atTop (𝓝 (L z))

def StableTest (L : SlotTest P G) :=
  ∀ {Z z}, Matches Z z → Tendsto (fun n => L (Z n)) atTop (𝓝 (L z))

theorem StableTest.fixed (h : StableTest L) : TestLimit (fun _ => L) L :=
  fun _ => h

theorem TestLimit.stable (h : TestLimit F L) : StableTest L := by
  intro Z z hz
  have he (n : ℕ) : ∃ k ≥ n, dist (F k (Z n)) (L (Z n)) < 1 / ((n : ℝ) + 1) := by
    have hc := h tendsto_id (static_match (hz.good n))
    exact ((eventually_ge_atTop n).and ((Metric.tendsto_nhds.mp hc) _ (by positivity))).exists
  choose d hd hh using he
  have hd' : Tendsto d atTop atTop := tendsto_atTop_mono hd tendsto_id
  have hu := h hd' hz
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [(Metric.tendsto_nhds.mp hu) _ (half_pos hε),
    ht.eventually (gt_mem_nhds (half_pos hε))] with n hn hs
  exact lt_of_le_of_lt (dist_triangle _ (F (d n) (Z n)) _)
    (by rw [dist_comm (L (Z n))]; linarith only [hn,hs,hh n])

variable [AddCommGroup G] (e : Option P ≃ P) (p : P × P)
    {Z : ℕ → SlotState P G} {z : SlotState P G}

theorem TestLimit.play_close (h : TestLimit F L) (hz : Matches Z z)
    (h₁ : 0 < z.1 p.1) (h₂ : 0 < z.1 p.2)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (a : G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |F (φ n) (play e p (Z n) u a) - L (play e p z u a)| ≤ ε := by
  by_contra hbad
  rw [eventually_atTop] at hbad
  push Not at hbad
  choose d hd u hu hdist using hbad
  obtain ⟨v,hv,ψ,hψ,ht⟩ := isCompact_Icc.tendsto_subseq hu
  have hd' : Tendsto d atTop atTop := tendsto_atTop_mono hd tendsto_id
  have hq := hd'.comp hψ.tendsto_atTop
  have hu' : ∀ n, (u ∘ ψ) n ∈ Set.Icc (0 : ℝ) 1 := fun n => hu _
  have hA := h (hφ.comp hq) ((hz.along hq).play e p a h₁ h₂ hu' hv ht)
  have hB := h.stable ((static_match hz.limit).play e p a h₁ h₂ hu' hv ht)
  have hh := hA.sub hB
  rw [sub_self] at hh
  obtain ⟨k,hk⟩ := ((Metric.tendsto_nhds.mp hh) _ hε).exists
  rw [Real.dist_eq,sub_zero] at hk
  exact (hdist (ψ k)).not_ge hk.le

theorem StableTest.split_continuous (h : StableTest L) (hz : GoodMass z.1)
    (h₁ : 0 < z.1 p.1) (h₂ : 0 < z.1 p.2) (a : G) :
    Continuous (fun u => L (play e p z (min (max u 0) 1) a)) := by
  apply continuous_iff_seqContinuous.mpr
  intro u v hu
  have hc : Continuous (fun t : ℝ => min (max t 0) 1) :=
    (continuous_id.max continuous_const).min continuous_const
  have hh (t : ℝ) : min (max t 0) 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩
  exact h ((static_match hz).play e p a h₁ h₂ (fun n => hh (u n)) (hh v)
    ((hc.tendsto v).comp hu))

end
end FerayNonpower.Joint
