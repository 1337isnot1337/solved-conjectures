import Conjectures.CompactPerfectSetSquare.Cells
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Pi.Interval
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Topology.Perfect

/-!
# No compact perfect set has a differentiable map onto its square

Let `P` be a compact subset of a finite-dimensional real normed space `E` with at least two points
and let `h : P → E × E` satisfy

  `limsup_{s → t, s ∈ P} ‖h s - h t‖ / ‖s - t‖ < ∞` for every `t ∈ P`.

Then `h` does not cover `P × P` (`not_prod_subset_range`). Every map which is differentiable within
`P` at every point of `P` satisfies the condition (`not_prod_subset_image_of_differentiableOn`).
`no_compact_perfect_square` is the negative answer to the question of Ciesielski and Jasinski
whether a compact perfect `P ⊆ ℝ` can be mapped onto `P × P` by a map with differentiable
coordinates. `cantorSet_continuous_square` shows that continuity is not enough.

The proof follows `results/compact-perfect-set-square/PROOF.md` with two changes. The fixed point
theorem of Kakutani, Fan and Glicksberg is replaced by a fixed point theorem for smooth maps of a
simplex and a limit of discrete measures. For countable `P` the Cantor–Bendixson argument is
replaced by the measure argument of the uncountable case, with single points as cells.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

namespace CompactPerfectSetSquare

/-- In a compact space, small balls have uniformly small mass if there are no atoms. -/
lemma exists_ball_measure_le {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν] (h0 : ∀ x, ν {x} = 0) {η : ℝ≥0∞}
    (hη : 0 < η) : ∃ δ > 0, ∀ x, ν (ball x δ) ≤ η := by
  have h1 : ∀ x : X, ∃ U, {x} ⊆ U ∧ IsOpen U ∧ ν U < η := fun x ↦
    Set.exists_isOpen_lt_of_lt {x} η (by rw [h0]; exact hη)
  choose U hxU hU hνU using h1
  obtain ⟨δ, hδ, hδ'⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU
    fun x _ ↦ mem_iUnion.2 ⟨x, hxU x rfl⟩
  refine ⟨δ, hδ, fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ := hδ' x (mem_univ x)
  exact (measure_mono hy).trans (hνU y).le

/-- An uncountable compact metric space carries a probability measure without atoms. -/
lemma exists_noAtoms_measure (X : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (hX : ¬ Countable X) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ x, μ {x} = 0 := by
  let φ : ℝ ≃ᵐ X := PolishSpace.measurableEquivOfNotCountable (not_countable (α := ℝ)) hX
  have h1 : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine ⟨(volume.restrict (Icc (0 : ℝ) 1)).map φ, inferInstance, fun x ↦ ?_⟩
  rw [φ.map_apply, ← φ.image_symm, image_singleton]
  exact measure_singleton _

section goodSet

variable {X Q : Type*} [MetricSpace X] [MetricSpace Q]

/-- The points at which `H` has the constant `n` on the ball of radius `1 / (n + 1)`. -/
def goodSet (H : Q → X × X) (n : ℕ) : Set Q :=
  {t | ∀ s, dist s t < 1 / ((n : ℝ) + 1) → dist (H s) (H t) ≤ n * dist s t}

lemma isClosed_goodSet {H : Q → X × X} (hH : Continuous H) (n : ℕ) : IsClosed (goodSet H n) := by
  have : goodSet H n = ⋂ s, ({t | 1 / ((n : ℝ) + 1) ≤ dist s t} ∪
      {t | dist (H s) (H t) ≤ n * dist s t}) := by
    ext t
    rw [mem_iInter]
    refine forall_congr' fun s ↦ ?_
    change (_ → _) ↔ (1 / ((n : ℝ) + 1) ≤ dist s t ∨ dist (H s) (H t) ≤ n * dist s t)
    rw [← not_lt (a := dist s t), imp_iff_not_or]
  rw [this]
  exact isClosed_iInter fun s ↦ (isClosed_le (by fun_prop) (by fun_prop)).union
    (isClosed_le (by fun_prop) (by fun_prop))

lemma goodSet_mono (H : Q → X × X) : Monotone (goodSet H) := by
  intro m n hmn t ht s hst
  have hc : (m : ℝ) ≤ n := by exact_mod_cast hmn
  refine (ht s (hst.trans_le ?_)).trans (by gcongr)
  gcongr

lemma exists_mem_goodSet {H : Q → X × X} {t : Q}
    (h : ∃ C : ℝ, ∀ᶠ s in 𝓝 t, dist (H s) (H t) ≤ C * dist s t) : ∃ n, t ∈ goodSet H n := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 hC
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge C
  obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt hr
  refine ⟨max n₁ n₂, fun s hs ↦ ?_⟩
  have h1 : (n₁ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_left _ _
  have h2 : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_right _ _
  refine (hr' (hs.trans (lt_of_le_of_lt ?_ hn₂))).trans ?_
  · gcongr
  · gcongr
    exact hn₁.trans h1

end goodSet

section core

variable {X Q : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]

/-- The case of a countable set `X`. The cells are the points. -/
theorem false_of_countable [Countable X] [Nontrivial X] {i : Q → X} {H : Q → X × X}
    (hi : Continuous i) (hinj : Function.Injective i) (hH : Continuous H)
    (hs : Function.Surjective H) : False := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let μ : Measure X := (2⁻¹ : ℝ≥0∞) • Measure.dirac x + (2⁻¹ : ℝ≥0∞) • Measure.dirac y
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hm : ∀ z, μ.real {z} ≤ 1 / 2 := by
    intro z
    have : μ {z} ≤ 2⁻¹ := by
      by_cases hz : x = z
      · have hz' : y ≠ z := fun h ↦ hxy (hz.trans h.symm)
        simp [μ, hz, hz']
      · by_cases hz' : y = z <;> simp [μ, hz, hz']
    have := ENNReal.toReal_mono (by simp) this
    simpa [Measure.real] using this
  obtain ⟨ν', hν', hν⟩ := exists_selfConsistent hi hH hs μ (κ := 1 / 32) (by norm_num) (by norm_num)
  obtain ⟨a, ha0, ha1, ha, ha'⟩ := atom_bound hi.measurable hinj hH.measurable hν hm
  have ha2 : a ≤ 1 / 64 := by nlinarith
  refine false_of_local_inequality hi.measurable hH.measurable hν (c := id) measurable_id
    (b := fun k ↦ ν' (H ⁻¹' {k})) (R := 1) le_rfl (by simp) ?_ (E := ∅) (by simp) ?_ ?_
  · refine (tsum_measure_le_measure_univ
      (fun k ↦ (hH.measurable (measurableSet_singleton k)).nullMeasurableSet)
      fun k l hkl ↦ Disjoint.aedisjoint ?_).trans prob_le_one
    exact Disjoint.preimage _ (by simpa using hkl)
  · intro q _
    change ν'.map i {i q} ≤ ν' (H ⁻¹' {H q})
    rw [Measure.map_apply hi.measurable (measurableSet_singleton _)]
    refine measure_mono fun s hs ↦ ?_
    rw [show s = q from hinj hs]
    rfl
  · intro g
    have h1 := ENNReal.ofReal_le_ofReal ((ha g).trans ha2)
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1
    calc _ ≤ 32 * 1 * ENNReal.ofReal (1 / 64) := by gcongr; exact h1
      _ = 1 / 2 := by
        rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
        simp
        norm_num

/-- The case of an uncountable set `X`. The space `X` is embedded in `ℝᵈ` by a map `e` which
changes distances by bounded factors. The cells are the traces of the cubes of a fine grid. -/
theorem false_of_uncountable (hX : ¬ Countable X) {d : ℕ} {e : X → Fin d → ℝ} {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (he1 : ∀ x y, dist x y ≤ L * dist (e x) (e y))
    (he2 : ∀ x y, dist (e x) (e y) ≤ M * dist x y)
    {i : Q → X} {H : Q → X × X}
    (hi : Isometry i) (hH : Continuous H) (hs : Function.Surjective H)
    (hlip : ∀ t, ∃ C : ℝ, ∀ᶠ s in 𝓝 t, dist (H s) (H t) ≤ C * dist s t) : False := by
  obtain ⟨μ, hμ, hμ0⟩ := exists_noAtoms_measure X hX
  obtain ⟨ν', hν', hν⟩ := exists_selfConsistent hi.continuous hH hs μ (κ := 1 / 32)
    (by norm_num) (by norm_num)
  have hν0 : ∀ x, ν'.map i {x} = 0 := by
    obtain ⟨a, ha0, ha1, ha, ha'⟩ := atom_bound hi.continuous.measurable hi.injective
      hH.measurable hν (m := 0) (fun x ↦ by simp [Measure.real, hμ0])
    have ha2 : a = 0 := by nlinarith
    intro x
    have := le_antisymm ((ha x).trans ha2.le) measureReal_nonneg
    simpa [Measure.real, ENNReal.toReal_eq_zero_iff] using this
  -- a uniform constant outside a small set
  obtain ⟨n, hn⟩ : ∃ n, ν' (goodSet H n)ᶜ ≤ 1 / 32 := by
    have h1 : Tendsto (ν' ∘ fun n ↦ (goodSet H n)ᶜ) atTop (𝓝 (ν' (⋂ n, (goodSet H n)ᶜ))) :=
      tendsto_measure_iInter_atTop
        (fun n ↦ (isClosed_goodSet hH n).measurableSet.compl.nullMeasurableSet)
        (fun a b hab ↦ compl_subset_compl.2 (goodSet_mono H hab)) ⟨0, measure_ne_top _ _⟩
    have h2 : ⋂ n, (goodSet H n)ᶜ = ∅ := by
      rw [← compl_iUnion, compl_empty_iff]
      exact eq_univ_of_forall fun t ↦ mem_iUnion.2 (exists_mem_goodSet (hlip t))
    rw [h2, measure_empty] at h1
    obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds
      (show (0 : ℝ≥0∞) < 1 / 32 by simp))).exists
    exact ⟨n, hn.le⟩
  obtain ⟨K, hK⟩ := exists_nat_ge (M * (n * L))
  -- the neighbouring cells
  let N₀ : Finset (Fin d → ℤ) := Finset.Icc (fun _ ↦ -(K : ℤ)) (fun _ ↦ (K : ℤ))
  let N : Finset ((Fin d → ℤ) × (Fin d → ℤ)) := N₀ ×ˢ N₀
  have h0N : (0 : (Fin d → ℤ) × (Fin d → ℤ)) ∈ N := by
    simp [N, N₀, Pi.le_def]
  let R : ℝ≥0∞ := N.card
  have hR1 : 1 ≤ R := by
    simp only [R]
    exact_mod_cast Finset.card_pos.2 ⟨0, h0N⟩
  have hR : R ≠ ∞ := ENNReal.natCast_ne_top _
  have hRη : 0 < (64 * R)⁻¹ := ENNReal.inv_pos.2 (by finiteness)
  obtain ⟨δ, hδ, hball⟩ := exists_ball_measure_le (ν'.map i) hν0 hRη
  -- the side of the cubes
  obtain ⟨ε, hε, hεL⟩ : ∃ ε : ℝ, 0 < ε ∧ L * ε < min δ (1 / ((n : ℝ) + 1)) := by
    have hm : 0 < min δ (1 / ((n : ℝ) + 1)) := by positivity
    refine ⟨min δ (1 / ((n : ℝ) + 1)) / (L + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  let c : X → Fin d → ℤ := fun x j ↦ ⌊e x j / ε⌋
  have hecont : Continuous e := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨M, hM⟩) fun x y ↦ he2 x y).continuous
  have hc : Measurable c := Measurable.of_eval fun j ↦
    Int.measurable_floor.comp (((measurable_pi_apply j).comp hecont.measurable).div_const ε)
  have hcell : ∀ x y, c x = c y → dist x y < min δ (1 / ((n : ℝ) + 1)) := by
    intro x y hxy
    refine lt_of_le_of_lt ((he1 x y).trans ?_) hεL
    refine mul_le_mul_of_nonneg_left ((dist_pi_le_iff hε.le).2 fun j ↦ ?_) hL
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun hxy j)
    rw [← sub_div, abs_div, abs_of_pos hε, div_lt_one hε] at h1
    exact h1.le
  have hfloor : ∀ x y, dist x y ≤ n * (L * ε) → ∀ j, |c x j - c y j| ≤ K := by
    intro x y hxy j
    have h1 : |e x j - e y j| ≤ K * ε := by
      calc |e x j - e y j| ≤ dist (e x) (e y) := by
            rw [← Real.dist_eq]; exact dist_le_pi_dist _ _ j
        _ ≤ M * (n * (L * ε)) := (he2 x y).trans (by gcongr)
        _ = M * (n * L) * ε := by ring
        _ ≤ K * ε := by gcongr
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    have e1 : e x j / ε ≤ e y j / ε + (K : ℤ) := by
      rw [div_add' _ _ _ hε.ne']
      push_cast
      gcongr
      linarith
    have e2 : e y j / ε ≤ e x j / ε + (K : ℤ) := by
      rw [div_add' _ _ _ hε.ne']
      push_cast
      gcongr
      linarith
    have e3 := Int.floor_mono e1
    have e4 := Int.floor_mono e2
    rw [Int.floor_add_intCast] at e3 e4
    rw [abs_le]
    constructor
    · simp only [c]; linarith
    · simp only [c]; linarith
  let c2 : X × X → (Fin d → ℤ) × (Fin d → ℤ) := fun z ↦ (c z.1, c z.2)
  have hc2 : Measurable c2 := (hc.comp measurable_fst).prodMk (hc.comp measurable_snd)
  let l : (Fin d → ℤ) × (Fin d → ℤ) → ℝ≥0∞ := fun k ↦ ν' (H ⁻¹' (c2 ⁻¹' {k}))
  have hl : ∑' k, l k ≤ 1 := by
    refine (tsum_measure_le_measure_univ
      (fun k ↦ (hH.measurable (hc2 (measurableSet_singleton k))).nullMeasurableSet)
      fun k m hkm ↦ Disjoint.aedisjoint ?_).trans prob_le_one
    exact Disjoint.preimage _ (Disjoint.preimage _ (by simpa using hkm))
  refine false_of_local_inequality hi.continuous.measurable hH.measurable hν hc
    (b := fun k ↦ ∑ v ∈ N, l (k + v)) hR1 hR ?_ hn ?_ ?_
  · rw [Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
    calc _ = ∑ v ∈ N, ∑' k, l k :=
          Finset.sum_congr rfl fun v _ ↦ (Equiv.addRight v).tsum_eq l
      _ ≤ ∑ v ∈ N, 1 := Finset.sum_le_sum fun _ _ ↦ hl
      _ = R := by simp [R]
  · intro q hq
    have hq' : q ∈ goodSet H n := not_not.1 hq
    rw [Measure.map_apply hi.continuous.measurable (hc (measurableSet_singleton _))]
    refine (measure_mono (t := ⋃ v ∈ N, H ⁻¹' (c2 ⁻¹' {c2 (H q) + v})) fun s hs ↦ ?_).trans
      (measure_biUnion_finset_le _ _)
    have h1 : c (i s) = c (i q) := hs
    have h2 := hcell _ _ h1
    have h3 : dist s q ≤ L * ε := by
      rw [← hi.dist_eq]
      refine (he1 _ _).trans (mul_le_mul_of_nonneg_left
        ((dist_pi_le_iff hε.le).2 fun j ↦ ?_) hL)
      have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun h1 j)
      rw [← sub_div, abs_div, abs_of_pos hε, div_lt_one hε] at h1
      exact h1.le
    rw [hi.dist_eq] at h2
    have h4 : dist (H s) (H q) ≤ n * (L * ε) :=
      (hq' s (h2.trans_le (min_le_right _ _))).trans (by gcongr)
    have h5 := hfloor _ _ ((le_max_left _ _).trans h4)
    have h6 := hfloor _ _ ((le_max_right _ _).trans h4)
    refine mem_iUnion₂.2 ⟨c2 (H s) - c2 (H q), ?_, by simp⟩
    simp only [N, N₀, Finset.mem_product, Finset.mem_Icc, Pi.le_def]
    exact ⟨⟨fun j ↦ (abs_le.1 (h5 j)).1, fun j ↦ (abs_le.1 (h5 j)).2⟩,
      ⟨fun j ↦ (abs_le.1 (h6 j)).1, fun j ↦ (abs_le.1 (h6 j)).2⟩⟩
  · intro g
    have h1 : ν'.map i (c ⁻¹' {g}) ≤ (64 * R)⁻¹ := by
      rcases (c ⁻¹' {g}).eq_empty_or_nonempty with h | ⟨x, hx⟩
      · rw [h, measure_empty]; exact zero_le
      · refine (measure_mono fun y hy ↦ ?_).trans (hball x)
        exact (hcell y x (hy.trans hx.symm)).trans_le (min_le_left _ _)
    calc _ ≤ 32 * R * (64 * R)⁻¹ := by gcongr
      _ = 32 * 64⁻¹ * (R * R⁻¹) := by
        rw [ENNReal.mul_inv (by simp) (by simp)]; ring
      _ = 1 / 2 := by
        rw [ENNReal.mul_inv_cancel (zero_lt_one.trans_le hR1).ne' hR, mul_one,
          ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
        simp
        norm_num

end core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The theorem for maps defined on the subtype, with the hypothesis in the form of a local
Lipschitz estimate at each point. -/
theorem not_prod_subset_range_of_eventually {P : Set E} (hP : IsCompact P) (hP2 : P.Nontrivial)
    {h : P → E × E}
    (hh : ∀ t, ∃ C : ℝ, ∀ᶠ s in 𝓝 t, dist (h s) (h t) ≤ C * dist s t) :
    ¬ P ×ˢ P ⊆ range h := by
  intro hsub
  borelize E
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP
  have : Nontrivial P := hP2.coe_sort
  have hcont : Continuous h := by
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    obtain ⟨C, hC⟩ := hh t
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) hC ?_)
    have : Continuous fun s ↦ C * dist s t := by fun_prop
    simpa using this.tendsto t
  let D : Set P := h ⁻¹' (P ×ˢ P)
  have : CompactSpace D := isCompact_iff_compactSpace.1
    ((hP.prod hP).isClosed.preimage hcont).isCompact
  let H : D → P × P := fun q ↦ (⟨(h q).1, q.2.1⟩, ⟨(h q).2, q.2.2⟩)
  have hH : Continuous H := by
    have : Continuous fun q : D ↦ h q := hcont.comp continuous_subtype_val
    exact (this.fst.subtype_mk _).prodMk (this.snd.subtype_mk _)
  have hs : Function.Surjective H := by
    rintro ⟨x, y⟩
    obtain ⟨t, ht⟩ := hsub (show (x.1, y.1) ∈ P ×ˢ P from ⟨x.2, y.2⟩)
    refine ⟨⟨t, by simp only [D, mem_preimage, ht]; exact ⟨x.2, y.2⟩⟩, ?_⟩
    simp [H, ht]
  by_cases hc : Countable P
  · exact false_of_countable (i := ((↑) : D → P)) continuous_subtype_val
      Subtype.val_injective hH hs
  · let φ : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    refine false_of_uncountable hc (e := fun x : P ↦ φ x)
      (L := ‖(φ.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E)‖)
      (M := ‖(φ : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))‖)
      (norm_nonneg _) (norm_nonneg _) (fun x y ↦ ?_) (fun x y ↦ ?_)
      (i := ((↑) : D → P)) isometry_subtype_coe hH hs fun t ↦ ?_
    · have := (φ.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E).le_opNorm (φ x - φ y)
      rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      simpa using this
    · have := (φ : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)).le_opNorm (x.1 - y.1)
      rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      simpa using this
    · obtain ⟨C, hC⟩ := hh t
      exact ⟨C, continuous_subtype_val.continuousAt.eventually hC⟩

/-- **The theorem.** Let `P` be a compact subset, with at least two points, of a finite-dimensional
real normed space `E`, and let `h : P → E × E` satisfy
`limsup_{s → t, s ∈ P} ‖h s - h t‖ / ‖s - t‖ < ∞` for every `t ∈ P`. Then `P × P ⊄ h(P)`.
The limit superior is taken over `s ≠ t` in `P` and in `[0, ∞]`. -/
theorem not_prod_subset_range {P : Set E} (hP : IsCompact P) (hP2 : P.Nontrivial) {h : P → E × E}
    (hh : ∀ t : P, limsup (fun s : P ↦ ENNReal.ofReal (‖h s - h t‖ / ‖(s : E) - t‖)) (𝓝[≠] t) < ∞) :
    ¬ P ×ˢ P ⊆ range h := by
  refine not_prod_subset_range_of_eventually hP hP2 fun t ↦ ?_
  obtain ⟨C, hC, hC'⟩ := exists_between (hh t)
  refine ⟨C.toReal, ?_⟩
  have h1 := eventually_lt_of_limsup_lt hC
  filter_upwards [eventually_nhdsWithin_iff.1 h1] with s hs
  by_cases hst : s = t
  · subst hst; simp
  have h2 := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hC'.ne).1 (hs hst)
  have h3 : 0 < ‖(s : E) - t‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hst (Subtype.ext h))
  rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  exact ((div_lt_iff₀ h3).1 h2).le

/-- A map which is differentiable within `P` at every point of `P` does not cover `P × P`. -/
theorem not_prod_subset_image_of_differentiableOn {P : Set E} (hP : IsCompact P)
    (hP2 : P.Nontrivial) {h : E → E × E} (hh : DifferentiableOn ℝ h P) :
    ¬ P ×ˢ P ⊆ h '' P := by
  rw [← range_domRestrict]
  refine not_prod_subset_range_of_eventually hP hP2 fun t ↦ ?_
  obtain ⟨C, hC⟩ := (hh t t.2).hasFDerivWithinAt.isBigO_sub.bound
  refine ⟨C, ?_⟩
  rw [nhds_subtype_eq_comap_nhdsWithin]
  filter_upwards [hC.comap ((↑) : P → E)] with s hs
  rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  exact hs

/-- **Answer to the question of Ciesielski and Jasinski** (Problem 6.3 of the survey of Ciesielski
and Seoane-Sepúlveda): there is no nonempty compact perfect set `P ⊆ ℝ` with a map from `P` onto
`P × P` whose two coordinates are differentiable at every point of `P`. The coordinates are
functions on `P`; differentiability at `t` means that the difference quotients at `t` have a
finite limit along `P`. -/
theorem no_compact_perfect_square :
    ¬ ∃ (P : Set ℝ) (f g : P → ℝ), P.Nonempty ∧ IsCompact P ∧ Perfect P ∧
      (∀ t : P, ∃ a, Tendsto (fun s : P ↦ (f s - f t) / ((s : ℝ) - t)) (𝓝[≠] t) (𝓝 a)) ∧
      (∀ t : P, ∃ a, Tendsto (fun s : P ↦ (g s - g t) / ((s : ℝ) - t)) (𝓝[≠] t) (𝓝 a)) ∧
      range (fun t ↦ (f t, g t)) = P ×ˢ P := by
  rintro ⟨P, f, g, hne, hP, hperf, hf, hg, hr⟩
  have hP2 : P.Nontrivial := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, ⟨-, hy⟩, hyx⟩ := preperfect_iff_nhds.1 hperf.acc x hx univ univ_mem
    exact ⟨x, hx, y, hy, hyx.symm⟩
  have key : ∀ (f : P → ℝ) (t : P),
      (∃ a, Tendsto (fun s : P ↦ (f s - f t) / ((s : ℝ) - t)) (𝓝[≠] t) (𝓝 a)) →
      ∃ C : ℝ, ∀ᶠ s in 𝓝 t, dist (f s) (f t) ≤ C * dist s t := by
    rintro f t ⟨a, ha⟩
    refine ⟨|a| + 1, ?_⟩
    filter_upwards [eventually_nhdsWithin_iff.1
      (ha.abs.eventually (gt_mem_nhds (lt_add_one |a|)))] with s hs
    by_cases hst : s = t
    · subst hst; simp
    have h3 : 0 < |(s : ℝ) - t| := abs_pos.2 (sub_ne_zero.2 fun h ↦ hst (Subtype.ext h))
    have h4 := hs hst
    rw [abs_div, div_lt_iff₀ h3] at h4
    rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    exact h4.le
  refine not_prod_subset_range_of_eventually hP hP2 (h := fun t ↦ (f t, g t)) (fun t ↦ ?_) hr.ge
  obtain ⟨C, hC⟩ := key f t (hf t)
  obtain ⟨D, hD⟩ := key g t (hg t)
  refine ⟨max C D, ?_⟩
  filter_upwards [hC, hD] with s h1 h2
  rw [Prod.dist_eq]
  refine max_le (h1.trans ?_) (h2.trans ?_)
  · gcongr; exact le_max_left _ _
  · gcongr; exact le_max_right _ _

/-- Continuity is not enough: the Cantor set `P` is a compact perfect set with a continuous map
onto `P × P`. -/
theorem cantorSet_continuous_square :
    cantorSet.Nonempty ∧ IsCompact cantorSet ∧ Perfect cantorSet ∧
      ∃ h : cantorSet → ℝ × ℝ, Continuous h ∧ range h = cantorSet ×ˢ cantorSet := by
  let e : cantorSet ≃ₜ (ℕ → Bool) := cantorSetHomeomorphNatToBool
  refine ⟨⟨_, (e.symm fun _ ↦ true).2⟩, isCompact_cantorSet, ⟨isClosed_cantorSet, ?_⟩, ?_⟩
  · refine preperfect_iff_nhds.2 fun x hx U hU ↦ ?_
    let b : ℕ → ℕ → Bool := fun n ↦ Function.update (e ⟨x, hx⟩) n (!e ⟨x, hx⟩ n)
    have hb : Tendsto b atTop (𝓝 (e ⟨x, hx⟩)) := by
      refine tendsto_pi_nhds.2 fun k ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop k] with n hn
      simp [b, Function.update_of_ne hn.ne]
    have h1 : Tendsto (fun n ↦ (e.symm (b n) : ℝ)) atTop (𝓝 x) := by
      have := (continuous_subtype_val.comp e.symm.continuous).continuousAt.tendsto.comp hb
      simpa [Function.comp_def] using this
    obtain ⟨n, hn⟩ := (h1.eventually hU).exists
    refine ⟨_, ⟨hn, (e.symm (b n)).2⟩, fun h ↦ ?_⟩
    have h2 : e.symm (b n) = ⟨x, hx⟩ := Subtype.ext h
    have h3 : b n = e ⟨x, hx⟩ := by rw [← h2, e.apply_symm_apply]
    have h4 := congrFun h3 n
    simp [b] at h4
  · have hc : ∀ r : ℕ → ℕ, Continuous fun t : cantorSet ↦ (e.symm fun n ↦ e t (r n) : ℝ) :=
      fun r ↦ continuous_subtype_val.comp (e.symm.continuous.comp
        (continuous_pi fun n ↦ (continuous_apply (r n)).comp e.continuous))
    refine ⟨fun t ↦ (e.symm fun n ↦ e t (2 * n), e.symm fun n ↦ e t (2 * n + 1)),
      (hc _).prodMk (hc _), ?_⟩
    ext ⟨x, y⟩
    constructor
    · rintro ⟨t, ht⟩
      rw [← ht]
      exact ⟨Subtype.prop _, Subtype.prop _⟩
    · rintro ⟨hx, hy⟩
      refine ⟨e.symm fun m ↦ if m % 2 = 0 then e ⟨x, hx⟩ (m / 2) else e ⟨y, hy⟩ (m / 2), ?_⟩
      have h1 : ∀ n, (2 * n + 1) / 2 = n := fun n ↦ by omega
      have h2 : ∀ n, (2 * n + 1) % 2 = 1 := fun n ↦ by omega
      simp [h1, h2]

section continuousSquares

/-- A compact, totally disconnected, uncountable metric space has a continuous map onto the
Cantor space. -/
lemma exists_continuous_surjective_nat_bool (X : Type*) [MetricSpace X] [CompactSpace X]
    [TotallyDisconnectedSpace X] (hX : ¬ Countable X) :
    ∃ r : X → ℕ → Bool, Continuous r ∧ Function.Surjective r := by
  classical
  obtain ⟨g, -, hg, hinj⟩ := isClosed_univ.exists_nat_bool_injection_of_not_countable
    (C := (univ : Set X)) (by rwa [countable_univ_iff])
  have hcl : ∀ (n : ℕ) (b : Bool), IsClosed (g '' {x | x n = b}) := fun n b ↦
    ((isClosed_singleton.preimage (continuous_apply n)).isCompact.image hg).isClosed
  have hC : ∀ n : ℕ, ∃ C : Set X, IsClopen C ∧ g '' {x | x n = true} ⊆ C ∧
      C ⊆ (g '' {x | x n = false})ᶜ := fun n ↦ by
    refine exists_clopen_of_closed_subset_open (hcl n true) (hcl n false).isOpen_compl ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    rw [hinj hxy] at hy
    exact Bool.false_ne_true (hy.symm.trans hx)
  choose C hC h1 h2 using hC
  refine ⟨fun x n ↦ decide (x ∈ C n), continuous_pi fun n ↦ ?_, fun x ↦ ⟨g x, funext fun n ↦ ?_⟩⟩
  · exact (IsLocallyConstant.iff_continuous _).1 ((IsLocallyConstant.iff_exists_open _).2
      fun x ↦ by
      by_cases hx : x ∈ C n
      · exact ⟨C n, (hC n).isOpen, hx, fun y hy ↦ by simp [hx, hy]⟩
      · exact ⟨(C n)ᶜ, (hC n).compl.isOpen, hx, fun y hy ↦ by
          simp [hx, show y ∉ C n from hy]⟩)
  · cases hx : x n
    · exact decide_eq_false fun h ↦ h2 n h ⟨x, hx, rfl⟩
    · exact decide_eq_true (h1 n ⟨x, hx, rfl⟩)

/-- Continuity is not enough for any totally disconnected `P`: every compact, perfect, totally
disconnected `P ⊆ ℝ` has a continuous map onto `P × P`. -/
theorem exists_continuous_range_eq_prod {P : Set ℝ} (hP : IsCompact P) (hperf : Perfect P)
    (hd : IsTotallyDisconnected P) :
    ∃ h : P → ℝ × ℝ, Continuous h ∧ range h = P ×ˢ P := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ 0, continuous_const, by simp [range_eq_empty]⟩
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP
  have : Nonempty P := hne.to_subtype
  have : TotallyDisconnectedSpace P := totallyDisconnectedSpace_subtype_iff.2 hd
  have hunc : ¬ Countable P := fun hc ↦ by
    obtain ⟨g, hgP, -, hinj⟩ := hperf.exists_nat_bool_injection hne
    have h1 : Function.Injective fun x ↦ (⟨g x, hgP ⟨x, rfl⟩⟩ : P) := fun x y hxy ↦
      hinj (congrArg Subtype.val hxy)
    refine absurd (Cardinal.mk_le_aleph0_iff.2 h1.countable) (not_le.2 ?_)
    rw [← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat]
    exact Cardinal.cantor _
  obtain ⟨r, hr, hrs⟩ := exists_continuous_surjective_nat_bool P hunc
  obtain ⟨f, hf, hfs⟩ := exists_nat_bool_continuous_surjective_of_compact (P × P)
  refine ⟨fun t ↦ ((f (r t)).1, (f (r t)).2), by fun_prop, ?_⟩
  ext ⟨x, y⟩
  constructor
  · rintro ⟨t, ht⟩
    rw [← ht]
    exact ⟨Subtype.prop _, Subtype.prop _⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨t, ht⟩ := (hfs.comp hrs) (⟨x, hx⟩, ⟨y, hy⟩)
    exact ⟨t, by simp only [Function.comp_apply] at ht; simp [ht]⟩

/-- The Cantor set is homeomorphic to its square. -/
theorem nonempty_cantorSet_homeomorph_prod : Nonempty (cantorSet ≃ₜ cantorSet × cantorSet) :=
  let e := cantorSetHomeomorphNatToBool
  ⟨e.trans (((Homeomorph.piCongrLeft (Y := fun _ ↦ Bool) Equiv.natSumNatEquivNat).symm.trans
    Homeomorph.sumArrowHomeomorphProdArrow).trans (e.symm.prodCongr e.symm))⟩

end continuousSquares

end CompactPerfectSetSquare
