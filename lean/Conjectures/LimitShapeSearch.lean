import Conjectures.LimitShapeRound

/-!
# A finite search over rational laws

A test consists of one bound on the probability of low costs and finitely many groups of bounds on
means of capped costs. At each stage all rational laws of a family on a finite grid are run
against finitely many tests. If every law of the family passes some test, then at some stage every
rational law passes one of the tests already listed.
-/

namespace LimitShapes

open MeasureTheory ProbabilityTheory Filter Topology Set AhlbergHoffman AhlbergHoffman.Shape
open scoped NNReal ENNReal

/-- A finite test of an edge law. An entry `(t, A, c, d)` of a group asks that the mean of the cost
`t` capped at `A` plus `c` is less than `d`. One entry of each group has to hold. -/
structure Test where
  /-- The costs with their thresholds. -/
  low : List (Cost × ℚ≥0)
  /-- The bound for the probability of a low cost. -/
  level : ℚ≥0
  /-- The groups of bounds for means of capped costs. -/
  up : List (List (Cost × ℕ × ℚ≥0 × ℚ≥0))

/-- A rational number as an extended nonnegative real. -/
noncomputable def toE (q : ℚ≥0) : ℝ≥0∞ := ((q : ℝ≥0) : ℝ≥0∞)

theorem toE_add (p q : ℚ≥0) : toE (p + q) = toE p + toE q := by simp [toE]

theorem toE_lt {p q : ℚ≥0} : toE p < toE q ↔ p < q := by simp [toE]

theorem toE_mono {p q : ℚ≥0} (h : p ≤ q) : toE p ≤ toE q := by simpa [toE] using h

/-- A law passes a test. -/
def Holds (ν : Measure ℝ≥0) (T : Test) : Prop :=
  lowProb ν T.low < toE T.level ∧
    ∀ g ∈ T.up, ∃ w ∈ g, capMean ν w.1 w.2.1 + toE w.2.2.1 < toE w.2.2.2

instance {R : Type*} [Zero R] [Add R] [Min R] [LE R] [DecidableLE R] (l : List (Cost × R))
    (w : Site → R) : Decidable (Low l w) := by
  unfold Low; infer_instance

/-- The allowance for rounding at mesh `1/N`. -/
def slack (N : ℕ) (t : Cost) (A : ℕ) : ℚ≥0 :=
  t.edges.length / N + A * t.edges.length / N ^ 2

/-- The rational form of a test, with an allowance for rounding. -/
def GridHolds (N : ℕ) {K : ℕ} (v : Fin K → ℚ≥0) (T : Test) : Prop :=
  gridAvg v (lowEdges T.low) (fun w => if Low T.low w then 1 else 0) < T.level ∧
    ∀ g ∈ T.up, ∃ w ∈ g, w.2.1 ≤ N ∧
      gridAvg v w.1.edges.toFinset (fun x => min (w.1.eval x) w.2.1) + slack N w.1 w.2.1 +
        w.2.2.1 < w.2.2.2

instance (N : ℕ) {K : ℕ} (v : Fin K → ℚ≥0) (T : Test) : Decidable (GridHolds N v T) := by
  unfold GridHolds; infer_instance

section Grid

variable {K : ℕ} [NeZero K] (v : Fin K → ℚ≥0)

theorem lowProb_gridLaw (l : List (Cost × ℚ≥0)) : lowProb (gridLaw v) l =
    toE (gridAvg v (lowEdges l) (fun w => if Low l w then 1 else 0)) := by
  classical
  have hm : Measurable fun w : lowEdges l → ℝ≥0 =>
      (if Low (castList l) (extend (lowEdges l) w) then 1 else 0 : ℝ≥0) :=
    Measurable.ite (isClosed_low _ l).measurableSet measurable_const measurable_const
  rw [toE, ← lintegral_gridLaw v (lowEdges l)
    (Φ := fun w => if Low (castList l) w then 1 else 0)
    (fun w => by simp only [low_extend_iff]) hm (fun w => ?_)]
  · rw [lowProb, ← lintegral_indicator_one (measurableSet_low l)]
    refine lintegral_congr fun ω => ?_
    by_cases h : Low (castList l) (coord ω) <;> simp [indicator, h]
  · have : Low (castList l) (fun e => (w e : ℝ≥0)) ↔ Low l w := by
      rw [low_castList_iff]
      refine exists_congr fun x => and_congr_right fun _ => ?_
      rw [← Cost.eval_cast, NNRat.cast_le]
    simp only [this]
    split_ifs <;> simp

theorem capMean_gridLaw (t : Cost) (A : ℕ) : capMean (gridLaw v) t A =
    toE (gridAvg v t.edges.toFinset (fun x => min (t.eval x) A)) := by
  rw [toE, ← lintegral_gridLaw v t.edges.toFinset (Φ := fun w => min (t.eval w) A)
    (fun w => by rw [t.eval_extend (by simp)])
    ((t.continuous_eval_extend _).min continuous_const).measurable
    (fun w => by rw [← Cost.eval_cast, NNRat.cast_min, NNRat.cast_natCast])]
  rfl

/-- A rational law that passes the rational form of a test passes the test. -/
theorem GridHolds.holds {N : ℕ} {T : Test} (h : GridHolds N v T) : Holds (gridLaw v) T := by
  refine ⟨by rw [lowProb_gridLaw, toE_lt]; exact h.1, fun g hg => ?_⟩
  obtain ⟨w, hw, -, h⟩ := h.2 g hg
  refine ⟨w, hw, ?_⟩
  rw [capMean_gridLaw, ← toE_add, toE_lt]
  refine lt_of_le_of_lt ?_ h
  gcongr
  exact le_self_add

end Grid

/-- Every law of the family has a rounding whose tests it passes as well. -/
theorem exists_grid {j : ℕ} (hj : 3 ≤ j) (s : ℕ) {ν : ProbabilityMeasure ℝ≥0}
    (hν : ν ∈ Family j) : ∃ g : Fin (mesh j s ^ 4) → Fin (mesh j s ^ 2 + 1),
      GridFamily j (gridPt _ g) ∧ ∀ T, GridHolds (mesh j s) (gridPt _ g) T → Holds ν T := by
  obtain ⟨g, h1, h2, h3⟩ := exists_rounding hj s hν
  have hN : 0 < mesh j s := by simp only [mesh]; positivity
  have : NeZero (mesh j s ^ 4) := ⟨(pow_pos hN 4).ne'⟩
  refine ⟨g, h1, fun T hT => ⟨(h2 _).trans_lt hT.holds.1, fun G hG => ?_⟩⟩
  obtain ⟨w, hw, hA, h⟩ := hT.2 G hG
  refine ⟨w, hw, ?_⟩
  refine lt_of_le_of_lt (add_le_add_left (h3 w.1 w.2.1 hA) _) ?_
  rw [capMean_gridLaw]
  change toE _ + toE (slack _ _ _) + _ < _
  rw [← toE_add, ← toE_add, toE_lt]
  exact h

theorem tendsto_slack {j : ℕ} (hj : 0 < j) (t : Cost) (A : ℕ) :
    Tendsto (fun s => toE (slack (mesh j s) t A)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun s => mesh j s) atTop atTop := by
    refine tendsto_atTop_mono (fun s => ?_) tendsto_id
    simp only [mesh, id]
    nlinarith [Nat.zero_le s]
  have h1 : Tendsto (fun s => ((mesh j s : ℕ) : ℝ≥0)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).comp h0
  have h2 : Tendsto (fun s => ((t.edges.length : ℝ≥0) * ((mesh j s : ℕ) : ℝ≥0)⁻¹ +
      A * t.edges.length * (((mesh j s : ℕ) : ℝ≥0)⁻¹) ^ 2)) atTop
      (𝓝 ((t.edges.length : ℝ≥0) * 0 + A * t.edges.length * 0 ^ 2)) :=
    (tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul (h1.pow 2))
  rw [mul_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h2
  have h3 := (ENNReal.continuous_coe.tendsto _).comp h2
  refine h3.congr fun s => ?_
  simp [toE, slack, div_eq_mul_inv]

/-- At a given stage, every rational law of the family passes one of the first tests. -/
def Stage (tests : ℕ → Option Test) (j s : ℕ) : Prop :=
  ∀ g : Fin (mesh j s ^ 4) → Fin (mesh j s ^ 2 + 1), GridFamily j (gridPt _ g) →
    ∃ n ∈ List.range s, ∃ T ∈ (tests n).toList, GridHolds (mesh j s) (gridPt _ g) T

instance (tests : ℕ → Option Test) (j s : ℕ) : Decidable (Stage tests j s) := by
  unfold Stage; infer_instance

/-- **Termination of the search.** -/
theorem exists_stage {tests : ℕ → Option Test} {j : ℕ} (hj : 3 ≤ j)
    (h : ∀ ν ∈ Family j, ∃ n, ∃ T ∈ tests n, Holds ν T) : ∃ s, Stage tests j s := by
  by_contra hc
  push Not at hc
  have hN : ∀ s, 0 < mesh j s := fun s => by simp only [mesh]; positivity
  have hz : ∀ s, NeZero (mesh j s ^ 4) := fun s => ⟨(pow_pos (hN s) 4).ne'⟩
  simp only [Stage, not_forall] at hc
  choose g hg hfail using hc
  obtain ⟨ν, hν, hcl⟩ := (isCompact_family j).exists_mapClusterPt (f := atTop)
    (u := fun s => gridProb (gridPt _ (g s)))
    (tendsto_principal.2 (Eventually.of_forall fun s => gridProb_mem (by omega) (hg s)))
  obtain ⟨n, T, hT, hlow, hup⟩ := h ν hν
  have h1 : ∀ᶠ p : ProbabilityMeasure ℝ≥0 × ℕ in 𝓝 ν ×ˢ atTop,
      lowProb p.1 T.low < toE T.level := (eventually_lowProb_lt hlow).prod_inl _
  have h2 : ∀ᶠ p : ProbabilityMeasure ℝ≥0 × ℕ in 𝓝 ν ×ˢ atTop, ∀ G ∈ {G | G ∈ T.up},
      ∃ w ∈ G, w.2.1 ≤ mesh j p.2 ∧
        capMean p.1 w.1 w.2.1 + toE (slack (mesh j p.2) w.1 w.2.1) + toE w.2.2.1 <
          toE w.2.2.2 := by
    rw [eventually_all_finite T.up.finite_toSet]
    intro G hG
    obtain ⟨w, hw, hlt⟩ := hup G hG
    have ht : Tendsto (fun p : ProbabilityMeasure ℝ≥0 × ℕ =>
        capMean p.1 w.1 w.2.1 + toE (slack (mesh j p.2) w.1 w.2.1) + toE w.2.2.1)
        (𝓝 ν ×ˢ atTop) (𝓝 (capMean ν w.1 w.2.1 + 0 + toE w.2.2.1)) :=
      ((((continuous_capMean w.1 w.2.1).tendsto ν).comp tendsto_fst).add
        ((tendsto_slack (by omega) w.1 w.2.1).comp tendsto_snd)).add tendsto_const_nhds
    have hA : ∀ᶠ s in atTop, w.2.1 ≤ mesh j s := by
      filter_upwards [eventually_ge_atTop w.2.1] with s hs
      refine hs.trans ?_
      simp only [mesh]
      nlinarith [Nat.zero_le s]
    filter_upwards [ht.eventually (gt_mem_nhds (by rwa [add_zero])), hA.prod_inr (𝓝 ν)]
      with p hp hp'
    exact ⟨w, hw, hp', hp⟩
  obtain ⟨V, hV, W, hW, hVW⟩ := eventually_prod_iff.1 (h1.and h2)
  obtain ⟨s, hs1, hs2, hs3⟩ := ((hcl.frequently hV).and_eventually
    (hW.and (eventually_gt_atTop n))).exists
  obtain ⟨h3, h4⟩ := hVW hs1 hs2
  have := hz s
  refine hfail s ⟨n, List.mem_range.2 hs3, T, Option.mem_toList.2 hT, ?_, fun G hG => ?_⟩
  · have h5 : lowProb (gridLaw (gridPt _ (g s))) T.low < toE T.level := h3
    rwa [lowProb_gridLaw, toE_lt] at h5
  · obtain ⟨w, hw, hA, h5⟩ := h4 G hG
    refine ⟨w, hw, hA, ?_⟩
    have h6 : capMean (gridLaw (gridPt _ (g s))) w.1 w.2.1 +
      toE (slack (mesh j s) w.1 w.2.1) + toE w.2.2.1 < toE w.2.2.2 := h5
    rwa [capMean_gridLaw, ← toE_add, ← toE_add, toE_lt] at h6

/-- A test passed by a law is passed by all nearby laws. -/
theorem eventually_holds {ν : ProbabilityMeasure ℝ≥0} {T : Test} (h : Holds ν T) :
    ∀ᶠ ν' : ProbabilityMeasure ℝ≥0 in 𝓝 ν, Holds ν' T := by
  refine (eventually_lowProb_lt h.1).and ?_
  have : ∀ᶠ ν' : ProbabilityMeasure ℝ≥0 in 𝓝 ν, ∀ G ∈ {G | G ∈ T.up}, ∃ w ∈ G,
      capMean ν' w.1 w.2.1 + toE w.2.2.1 < toE w.2.2.2 := by
    rw [eventually_all_finite T.up.finite_toSet]
    intro G hG
    obtain ⟨w, hw, hlt⟩ := h.2 G hG
    filter_upwards [(((continuous_capMean w.1 w.2.1).tendsto ν).add
      (tendsto_const_nhds (x := toE w.2.2.1))).eventually (gt_mem_nhds hlt)] with ν' h'
    exact ⟨w, hw, h'⟩
  exact this

end LimitShapes
