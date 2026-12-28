import Conjectures.SuitableSetExtensions.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Completely metrizable normal subgroups: Theorem 3

`exists_tendsto_of_cauchy` shows that in a completely metrizable group a sequence that is Cauchy
for the left and for the right uniformity has a convergent subsequence. (So the sequence
converges.) The written proof uses this well-known fact without proof.
-/

universe u

open Set Filter Topology Pointwise

namespace SuitableSetExtensions

/-- In a completely metrizable group every sequence that is Cauchy for both the left and the right
uniformity has a convergent subsequence. -/
theorem exists_tendsto_of_cauchy {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [TopologicalSpace.IsCompletelyMetrizableSpace H] (x : ℕ → H)
    (hl : ∀ V ∈ 𝓝 (1 : H), ∃ k, ∀ n ≥ k, ∀ m ≥ n, (x n)⁻¹ * x m ∈ V)
    (hr : ∀ V ∈ 𝓝 (1 : H), ∃ k, ∀ n ≥ k, ∀ m ≥ n, x n * (x m)⁻¹ ∈ V) :
    ∃ (a : H) (φ : ℕ → ℕ), (∀ j, j ≤ φ j) ∧ Tendsto (fun j => x (φ j)) atTop (𝓝 a) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable H
  -- `x n * b` is finally in the ball with center `c` and radius `ε`
  let Q : H → H → ℝ → Prop := fun b c ε => ∀ᶠ n in atTop, dist (x n * b) c < ε
  have hstep (b c : H) (ε δ : ℝ) (hδ : 0 < δ) (h : Q b c ε) :
      ∃ b' c', dist b b' < δ ∧ dist c c' < ε ∧ Q b' c' δ := by
    have h1 : {h : H | dist b (h⁻¹ * b) < δ} ∈ 𝓝 (1 : H) := by
      have hc : ContinuousAt (fun h : H => dist b (h⁻¹ * b)) 1 := by fun_prop
      exact hc.preimage_mem_nhds (Iio_mem_nhds (by simpa using hδ))
    obtain ⟨k, hk⟩ := hl _ h1
    obtain ⟨n, hnk, hn⟩ := ((eventually_ge_atTop k).and h).exists
    have h2 : {h : H | dist (h⁻¹ * (x n * b)) (x n * b) < δ} ∈ 𝓝 (1 : H) := by
      have hc : ContinuousAt (fun h : H => dist (h⁻¹ * (x n * b)) (x n * b)) 1 := by fun_prop
      exact hc.preimage_mem_nhds (Iio_mem_nhds (by simpa using hδ))
    obtain ⟨j, hj⟩ := hr _ h2
    refine ⟨(x (max j n))⁻¹ * (x n * b), x n * b, ?_, by rwa [dist_comm], ?_⟩
    · have := hk n hnk (max j n) (le_max_right _ _)
      simpa [mul_assoc] using this
    · filter_upwards [eventually_ge_atTop (max j n)] with i hi
      have := hj _ (le_max_left j n) i hi
      simpa [mul_assoc] using this
  -- iterate
  let St := {p : (H × H) × ℕ // Q p.1.1 p.1.2 ((1 / 2) ^ p.2)}
  have hnext (p : St) : ∃ q : St, q.1.2 = p.1.2 + 1 ∧ dist p.1.1.1 q.1.1.1 < (1 / 2) ^ p.1.2 ∧
      dist p.1.1.2 q.1.1.2 < (1 / 2) ^ p.1.2 := by
    obtain ⟨b', c', h1, h2, h3⟩ := hstep _ _ _ ((1 / 2) ^ (p.1.2 + 1)) (by positivity) p.2
    exact ⟨⟨((b', c'), p.1.2 + 1), h3⟩, rfl,
      h1.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)), h2⟩
  choose f hf1 hf2 hf3 using hnext
  obtain ⟨p₀, hp₀⟩ : ∃ p : St, p.1.2 = 0 := by
    have h2 : {h : H | dist h⁻¹ 1 < 1} ∈ 𝓝 (1 : H) := by
      have hc : ContinuousAt (fun h : H => dist h⁻¹ 1) 1 := by fun_prop
      exact hc.preimage_mem_nhds (Iio_mem_nhds (by simp))
    obtain ⟨j, hj⟩ := hr _ h2
    refine ⟨⟨(((x j)⁻¹, 1), 0), ?_⟩, rfl⟩
    filter_upwards [eventually_ge_atTop j] with i hi
    simpa using hj j le_rfl i hi
  let p : ℕ → St := fun n => f^[n] p₀
  have hp n : p (n + 1) = f (p n) := Function.iterate_succ_apply' _ _ _
  have hpn n : (p n).1.2 = n := by
    induction n with
    | zero => exact hp₀
    | succ n ih => rw [hp, hf1, ih]
  have hcb : CauchySeq fun n => (p n).1.1.1 :=
    cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun n => by
      have := hf2 (p n)
      rw [← hp, hpn] at this
      simpa using this.le
  have hcc : CauchySeq fun n => (p n).1.1.2 :=
    cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun n => by
      have := hf3 (p n)
      rw [← hp, hpn] at this
      simpa using this.le
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hcb
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcc
  have hφ n : ∃ k ≥ n, dist (x k * (p n).1.1.1) (p n).1.1.2 < (1 / 2) ^ n := by
    have h1 := (p n).2
    have h2 := ((eventually_ge_atTop n).and h1).exists
    simpa only [hpn] using h2
  choose φ hφ1 hφ2 using hφ
  refine ⟨c * b⁻¹, φ, hφ1, ?_⟩
  have h1 : Tendsto (fun n => x (φ n) * (p n).1.1.1) atTop (𝓝 c) := by
    refine (tendsto_iff_of_dist ?_).2 hc
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hφ2 n).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  simpa using h1.mul hb.inv

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Lifting to `G` from the quotient by a completely metrizable closed normal subgroup. -/
theorem exists_section_complete (N : Subgroup G) [N.Normal]
    [TopologicalSpace.IsCompletelyMetrizableSpace N] :
    ∃ σ : G ⧸ N → G, (∀ z, (σ z : G ⧸ N) = z) ∧ Tendsto σ (𝓝 1) (𝓝 1) := by
  obtain ⟨U, hU, hUN⟩ : ∃ U : ℕ → Set G, NhdSeq U ∧
      ∀ V ∈ 𝓝 (1 : N), ∃ n, ∀ y : N, (y : G) ∈ U n → y ∈ V := by
    let := TopologicalSpace.upgradeIsCompletelyMetrizable N
    obtain ⟨B, hB⟩ := (𝓝 (1 : N)).exists_antitone_basis
    have h1 n : ∃ W ∈ 𝓝 (1 : G), Subtype.val ⁻¹' W ⊆ B n :=
      (mem_nhds_subtype _ _ _).1 (hB.1.mem_of_mem trivial)
    choose W hW hWB using h1
    obtain ⟨U, hU, hUW⟩ := exists_nhdSeq_subset hW
    refine ⟨U, hU, fun V hV => ?_⟩
    obtain ⟨n, -, hn⟩ := hB.1.mem_iff.1 hV
    exact ⟨n, fun y hy => hn (hWB n (hUW n hy))⟩
  have h1 (z : G ⧸ N) : ∃ x : G, (x : G ⧸ N) = z ∧
      ∀ n, (∃ y ∈ U n, (y : G ⧸ N) = z) → x ∈ U n := by
    refine exists_mem_of_antitone hU.antitone (P := {y : G | (y : G ⧸ N) = z})
      ⟨Quotient.out z, Quotient.out_eq z⟩ fun h => ?_
    choose v hv hvz using h
    have hvz n : ((v n : G) : G ⧸ N) = z := hvz n
    let x : ℕ → N := fun n => ⟨(v 0)⁻¹ * v n, QuotientGroup.eq.1 ((hvz 0).trans (hvz n).symm)⟩
    obtain ⟨a, φ, hφ, ha⟩ := exists_tendsto_of_cauchy x (fun V hV => by
        obtain ⟨k, hk⟩ := hUN V hV
        refine ⟨k + 1, fun n hn m hm => hk _ ?_⟩
        have := hU.mul k _ (hU.inv _ _ (hU.antitone hn (hv n))) _
          (hU.antitone (hn.trans hm : k + 1 ≤ m) (hv m))
        simpa [x, mul_assoc] using this)
      (fun V hV => by
        let c : N → N := fun y => ⟨(v 0)⁻¹ * y * v 0, by
          simpa using (inferInstance : N.Normal).conj_mem y y.2 (v 0)⁻¹⟩
        have hc : Continuous c := by
          refine Continuous.subtype_mk ?_ _
          fun_prop
        have hc1 : c 1 = 1 := by ext; simp [c]
        obtain ⟨k, hk⟩ := hUN _ (hc.continuousAt.preimage_mem_nhds (by rwa [hc1]))
        refine ⟨k + 1, fun n hn m hm => ?_⟩
        have h2 := hU.mul k _ (hU.antitone hn (hv n)) _
          (hU.inv _ _ (hU.antitone (hn.trans hm : k + 1 ≤ m) (hv m)))
        have h3 : v n * (v m)⁻¹ ∈ N := by
          have := (inferInstance : N.Normal).mem_comm
            (QuotientGroup.eq.1 ((hvz m).trans (hvz n).symm))
          exact this
        have h4 := hk ⟨_, h3⟩ h2
        have h5 : x n * (x m)⁻¹ = c ⟨_, h3⟩ := by
          ext
          simp [x, c, mul_assoc]
        rw [h5]
        exact h4)
    have hlim : Tendsto (fun j => v (φ j)) atTop (𝓝 (v 0 * a)) := by
      have := ((continuous_subtype_val.tendsto a).comp ha).const_mul (v 0)
      simpa [x, Function.comp_def] using this
    refine ⟨v 0 * a, ?_, fun n => ?_⟩
    · rw [mem_ofPred_eq, ← hvz 0]
      exact (QuotientGroup.eq.2 (by simp)).symm
    · refine (hU.closed n).mem_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop n] with j hj
      exact hU.antitone (hj.trans (hφ j)) (hv _)
  choose σ hσ hσU using h1
  refine ⟨σ, hσ, fun V hV => ?_⟩
  obtain ⟨V', hV', hVV⟩ := exists_nhds_one_split hV
  obtain ⟨n, hn⟩ := hUN _ (continuous_subtype_val.continuousAt.preimage_mem_nhds
    (show V' ∈ 𝓝 ((1 : N) : G) from hV'))
  have h2 : (QuotientGroup.mk '' (V' ∩ U (n + 1)) : Set (G ⧸ N)) ∈ 𝓝 (1 : G ⧸ N) :=
    QuotientGroup.isOpenMap_coe.image_mem_nhds (inter_mem hV' (hU.mem_nhds _))
  rw [mem_map]
  filter_upwards [h2] with z ⟨v, ⟨hv, hvU⟩, hvz⟩
  have h3 := hU.mul n _ (hU.inv _ _ hvU) _ (hσU z (n + 1) ⟨v, hvU, hvz⟩)
  have h4 : v⁻¹ * σ z ∈ N := QuotientGroup.eq.1 (hvz.trans (hσ z).symm)
  have h5 : v⁻¹ * σ z ∈ V' := hn ⟨_, h4⟩ h3
  simpa using hVV v hv _ h5

/-- **Theorem 3.** Let `N` be a completely metrizable closed normal subgroup of a Hausdorff group
`G`. If `G ⧸ N` has a suitable set, then so has `G`. If `N` and `G ⧸ N` have suitable sets that
generate them, then so has `G`. -/
theorem theorem_3 [T2Space G] (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G))
    [TopologicalSpace.IsCompletelyMetrizableSpace N] :
    (InS (G ⧸ N) → InS G) ∧ (InSg N → InSg (G ⧸ N) → InSg G) := by
  have h1 : InS N := by
    let := TopologicalSpace.upgradeIsCompletelyMetrizable N
    exact inS_of_firstCountable
  obtain ⟨σ, h2, h3⟩ := exists_section_complete N
  exact extension_of_lift hN h1 fun S₀ _ _ =>
    ⟨σ, fun z _ => h2 z, h3.mono_left nhdsWithin_le_nhds⟩

end SuitableSetExtensions
