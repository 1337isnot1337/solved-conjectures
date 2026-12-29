import Conjectures.WiredMinimalSpanningForestEnds.Intervals
import Conjectures.WiredMinimalSpanningForestEnds.Lines
import Mathlib.Probability.Independence.InfinitePi

/-!
# One end in every tree

The proof of Theorem 2, first under the general condition of Remark 2: assumption (A) holds and
countably many intervals `(q, q']` that satisfy condition (1) cover `(p_c, 1]`.
-/

open MeasureTheory Set ProbabilityTheory

namespace WiredMinimalSpanningForestEnds

variable {V : Type*} {G : SimpleGraph V}

/-- Two different edges almost surely have different labels. -/
private lemma ae_ne {e f : G.edgeSet} (hef : e ≠ f) : ∀ᵐ U ∂law G, U e ≠ U f := by
  have hind : IndepFun (fun U : Labels G ↦ U e) (fun U ↦ U f) (law G) :=
    (iIndepFun_infinitePi (P := fun _ : G.edgeSet ↦ (volume : Measure unitInterval))
      (X := fun _ u ↦ u) fun _ ↦ measurable_id).indepFun hef
  have hmap : ∀ a : G.edgeSet, (law G).map (fun U : Labels G ↦ U a) = volume := fun a ↦
    Measure.infinitePi_map_eval (fun _ : G.edgeSet ↦ (volume : Measure unitInterval)) a
  have h := hind.map_prod_eq_prod_map_map (measurable_pi_apply e).aemeasurable
    (measurable_pi_apply f).aemeasurable
  rw [hmap, hmap] at h
  have hdiag : MeasurableSet {z : unitInterval × unitInterval | z.1 = z.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have h0 : ((volume : Measure unitInterval).prod volume) {z | z.1 = z.2} = 0 := by
    rw [Measure.measure_prod_null hdiag]
    refine Filter.Eventually.of_forall fun u ↦ ?_
    have : Prod.mk u ⁻¹' {z : unitInterval × unitInterval | z.1 = z.2} = {u} := by
      ext v
      exact eq_comm
    change volume (Prod.mk u ⁻¹' {z : unitInterval × unitInterval | z.1 = z.2}) = 0
    rw [this]
    exact measure_singleton u
  rw [← h, Measure.map_apply (by fun_prop) hdiag] at h0
  rw [ae_iff]
  simpa using h0

/-- Almost surely all labels are different. -/
theorem ae_injective (hc : G.Connected) (hG : LocallyFinite G) :
    ∀ᵐ U ∂law G, Function.Injective U := by
  have : Countable V := countable_of_connected hc hG
  have : Countable (Sym2 V) := Quot.mk_surjective.countable
  have h : ∀ᵐ U ∂law G, ∀ e f : G.edgeSet, e ≠ f → U e ≠ U f := by
    rw [ae_all_iff]
    refine fun e ↦ ae_all_iff.2 fun f ↦ ?_
    by_cases hef : e = f
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hef h
    · exact (ae_ne hef).mono fun _ h _ ↦ h
  exact h.mono fun U hU e f hef ↦ by_contra fun hne ↦ hU e f hne hef

/-- Almost surely all labels are in `(0, 1)`. -/
theorem ae_mem_Ioo (hc : G.Connected) (hG : LocallyFinite G) :
    ∀ᵐ U ∂law G, ∀ e, (U e : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have : Countable V := countable_of_connected hc hG
  have : Countable (Sym2 V) := Quot.mk_surjective.countable
  rw [ae_all_iff]
  intro e
  have hne : ∀ u : unitInterval, ∀ᵐ U ∂law G, U e ≠ u := fun u ↦ by
    have h : law G ((fun U : Labels G ↦ U e) ⁻¹' {u}) = 0 := by
      rw [← Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton u)]
      have := Measure.infinitePi_map_eval
        (fun _ : G.edgeSet ↦ (volume : Measure unitInterval)) e
      rw [law, this]
      exact measure_singleton u
    rw [ae_iff]
    refine (congrArg _ (Set.ext fun U ↦ ?_)).trans h
    exact not_not
  filter_upwards [hne 0, hne 1] with U h0 h1
  exact ⟨lt_of_le_of_ne (U e).2.1 fun h ↦ h0 (Subtype.ext h.symm),
    lt_of_le_of_ne (U e).2.2 fun h ↦ h1 (Subtype.ext h)⟩

/-- Almost surely all trees of the wired minimal spanning forest are infinite. -/
theorem ae_supp_infinite [Infinite V] (hc : G.Connected) (hG : LocallyFinite G) :
    ∀ᵐ U ∂law G, ∀ c : (wmsf G U).ConnectedComponent, c.supp.Infinite :=
  (ae_injective hc hG).mono fun _ hU c ↦ wmsf_supp_infinite hc hG hU c

/-- **Remark 2.** Let `G` be an infinite connected graph with bounded degrees that satisfies (A).
If countably many intervals `(q, q']` that satisfy condition (1) cover `(p_c, 1]`, then almost
surely every tree of the wired minimal spanning forest has one end. -/
theorem ae_oneEnd_of_cover [Infinite V] {d : ℕ} (hc : G.Connected) (hd : DegreeLE G d)
    (hA : NoInfiniteClusterAtCriticality G) {P : Set (ℝ × ℝ)} (hP : P.Countable)
    (hP1 : ∀ z ∈ P, 0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ 1 ∧ ∀ x, SumFinite G d z.1 z.2 x)
    (hcov : Ioc (criticalValue G) 1 ⊆ ⋃ z ∈ P, Ioc z.1 z.2) :
    ∀ᵐ U ∂law G, ∀ c : (wmsf G U).ConnectedComponent, OneEnd c := by
  have hD : ∀ᵐ U ∂law G, ∀ z ∈ P, ∀ x, {y | (joinedGraph U z.1 z.2).Reachable x y}.Finite :=
    (ae_ball_iff hP).2 fun z hz ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hP1 z hz
      exact joinedGraph_finite hc hd h1 h2 h3 h4
  filter_upwards [hA, hD, ae_supp_infinite hc hd.locallyFinite] with U h1 h2 h3 c
  refine ⟨h3 c, fun ⟨γ, hγ, _⟩ ↦ not_isLine hd.locallyFinite h1 (fun M hM hM1 ↦ ?_) h2 γ hγ⟩
  obtain ⟨z, hz, hMz⟩ := mem_iUnion₂.1 (hcov ⟨hM, hM1⟩)
  exact ⟨z, hz, hMz.1, hMz.2⟩

/-- **Theorem 2.** Let `G` be an infinite connected graph with bounded degrees and positive Cheeger
constant that satisfies the assumptions (A) and (B). Then almost surely every tree of the wired
minimal spanning forest on `G` has one end. -/
theorem ae_oneEnd_of_exponentialTails [Infinite V] {d : ℕ} (hc : G.Connected) (hd : DegreeLE G d)
    (hh : 0 < cheeger G) (hA : NoInfiniteClusterAtCriticality G) (hB : ExponentialTails G) :
    ∀ᵐ U ∂law G, ∀ c : (wmsf G U).ConnectedComponent, OneEnd c := by
  have hd' : DegreeLE G (max d 2) := fun v ↦ ⟨(hd v).1, (hd v).2.trans (le_max_left _ _)⟩
  obtain ⟨-, q₁, hq₁, hq₁1, hs₁⟩ := exists_last_interval hc hd' (le_max_right _ _) hh
  have key : ∀ r ∈ Ioo (criticalValue G) 1, ∃ z : ℝ × ℝ, criticalValue G < z.1 ∧ z.1 < r ∧
      r < z.2 ∧ z.2 < 1 ∧ ∀ x, SumFinite G (max d 2) z.1 z.2 x := fun r hr ↦ by
    obtain ⟨c, C, hc0, -, hB⟩ := hB r hr.1 hr.2
    obtain ⟨q, q', h⟩ := exists_interval hc hd' criticalValue_nonneg hr.1 hr.2 le_rfl hc0 hB
    exact ⟨(q, q'), h⟩
  choose! z hz using key
  obtain ⟨T, hT, hTc, hTU⟩ := TopologicalSpace.isOpen_biUnion_countable (Ioo (criticalValue G) 1)
    (fun r ↦ Ioo (z r).1 (z r).2) fun _ _ ↦ isOpen_Ioo
  refine ae_oneEnd_of_cover hc hd' hA (P := insert (q₁, 1) (z '' T)) ((hTc.image z).insert _) ?_ ?_
  · rintro _ (rfl | ⟨r, hr, rfl⟩)
    · exact ⟨criticalValue_nonneg.trans_lt hq₁, hq₁1, le_rfl, hs₁⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hz r (hT hr)
      exact ⟨criticalValue_nonneg.trans_lt h1, h2.trans h3, h4.le, h5⟩
  · intro r hr
    rcases hr.2.lt_or_eq with hr1 | rfl
    · have hrU : r ∈ ⋃ r ∈ T, Ioo (z r).1 (z r).2 := by
        rw [hTU]
        obtain ⟨-, h2, h3, -⟩ := hz r ⟨hr.1, hr1⟩
        exact mem_iUnion₂.2 ⟨r, ⟨hr.1, hr1⟩, h2, h3⟩
      obtain ⟨t, ht, h⟩ := mem_iUnion₂.1 hrU
      exact mem_iUnion₂.2 ⟨z t, mem_insert_of_mem _ (mem_image_of_mem z ht), h.1, h.2.le⟩
    · exact mem_iUnion₂.2 ⟨(q₁, 1), mem_insert _ _, hq₁1, le_rfl⟩

end WiredMinimalSpanningForestEnds
