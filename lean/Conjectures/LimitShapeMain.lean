import Conjectures.LimitShapeAvail
import Conjectures.LimitShapeSearch
import Conjectures.LimitShapeSupport

/-!
# Realizable limit shapes in planar first-passage percolation

The compact convex sets that occur as limit shapes for independent edge times with a common law
are characterized by support inequalities against finite lists of rational polygons. The lists are
computed from two integers. They approximate the limit shapes of a whole class of laws from both
sides.

* `polygons`: the lists;
* `isLimitShape_iff`: the characterization of limit shapes;
* `class_iff`: the characterization for one class of laws;
* `exists_near_polygon`: every shape of a class is approximated by a listed polygon;
* `exists_near_law`: every listed polygon approximates the shape of a finitely supported rational
  law of the class.
-/

namespace LimitShapes

open MeasureTheory ProbabilityTheory Filter Topology AhlbergHoffman AhlbergHoffman.Shape
open scoped NNReal ENNReal RealInnerProductSpace Pointwise

/-! ### Every law of a class has a certificate -/

/-- A nonempty open set contains a rational point. -/
theorem exists_ratPoint_mem {U : Set Plane} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ v, ratPoint v ∈ U := by
  by_contra hc
  push Not at hc
  obtain ⟨x, hx⟩ := hne
  refine eq_univ_of_rational hU.isClosed_compl (fun z n hn => ?_) x hx
  have h : (n : ℝ)⁻¹ • toPlane z = ratPoint ((n : ℚ)⁻¹ * z.1, (n : ℚ)⁻¹ * z.2) := by
    ext i
    fin_cases i <;> simp [toPlane, ratPoint]
  rw [h]
  exact hc _

theorem mem_dirs_of_mem_axes {r : ℕ} (hr : 1 ≤ r) {u : ℤ × ℤ} (hu : u ∈ axes) : u ∈ dirs r := by
  rw [mem_dirs]
  simp only [axes, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> refine ⟨by simp, ?_⟩ <;> simp [supNorm, hr]

/-- Constants for the lower test that depend only on the norm. -/
theorem exists_constants (μ : PlaneNorm) : ∃ A b : ℕ, 0 < A ∧
    (∀ u ∈ axes, 2 * supportFun (unitBall μ) (toPlane u) ≤ A) ∧
    ∀ u : ℤ × ℤ, u ≠ 0 → 2 * (supNorm u : ℝ) ≤ b * (supportFun (unitBall μ) (toPlane u) / 2) := by
  have h0 : ∀ u : ℤ × ℤ, u ≠ 0 → 0 < supportFun (unitBall μ) (toPlane u) := fun u hu =>
    supportFun_unitBall_pos μ (toPlane_ne_zero hu)
  obtain ⟨A, hA⟩ := exists_nat_ge (2 * (supportFun (unitBall μ) (toPlane (1, 0)) +
    supportFun (unitBall μ) (toPlane (-1, 0)) + supportFun (unitBall μ) (toPlane (0, 1)) +
    supportFun (unitBall μ) (toPlane (0, -1))))
  have p1 := h0 (1, 0) (by simp)
  have p2 := h0 (-1, 0) (by simp)
  have p3 := h0 (0, 1) (by simp)
  have p4 := h0 (0, -1) (by simp)
  set K : ℝ := μ.1 (EuclideanSpace.single 0 1) + μ.1 (EuclideanSpace.single 1 1)
  have hK : 0 ≤ K := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  obtain ⟨b, hb⟩ := exists_nat_ge (4 * K)
  refine ⟨A, b, ?_, fun u hu => ?_, fun u hu => ?_⟩
  · have : (0 : ℝ) < A := by linarith
    exact_mod_cast this
  · simp only [axes, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> linarith
  · have hpos := h0 u hu
    have hn : (0 : ℝ) < supNorm u := by
      have : supNorm u ≠ 0 := by
        intro h
        refine hu ?_
        simp only [supNorm] at h
        ext <;> simp <;> omega
      exact Nat.cast_pos.2 (Nat.pos_of_ne_zero this)
    have h1 : (supNorm u : ℝ) ^ 2 ≤ ⟪toPlane u, toPlane u⟫ := by
      rw [inner_toPlane, toPlane_apply_zero, toPlane_apply_one]
      have h2 : (supNorm u : ℤ) ^ 2 ≤ u.1 * u.1 + u.2 * u.2 := by
        have h3 : (supNorm u : ℤ) = |u.1| ∨ (supNorm u : ℤ) = |u.2| := by
          simp only [supNorm, Int.abs_eq_natAbs]; omega
        rcases h3 with h3 | h3 <;> rw [h3, sq_abs] <;> nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      exact_mod_cast h2
    have h2 := inner_le_mul μ (toPlane u) (toPlane u)
    have h3 : supportFun (unitBall μ) (toPlane u) * μ.1 (toPlane u) ≤
        supportFun (unitBall μ) (toPlane u) * (K * supNorm u) := by
      gcongr
      exact planeNorm_le μ u
    have h4 : (supNorm u : ℝ) * supNorm u ≤
        (supportFun (unitBall μ) (toPlane u) * K) * supNorm u := by
      rw [← pow_two]; linarith
    have h5 := le_of_mul_le_mul_right h4 hn
    have h6 : supportFun (unitBall μ) (toPlane u) * (4 * K) ≤
        supportFun (unitBall μ) (toPlane u) * b := by gcongr
    linarith

/-- Every law of a class passes the tests of a valid certificate, at every level of precision. -/
theorem exists_certificate {j : ℕ} (hj : 3 ≤ j) (r : ℕ) {ν : ProbabilityMeasure ℝ≥0}
    (hν : ν ∈ Family j) : ∃ c : Certificate, ValidLow r c ∧ Holds ν (toTest j r c) := by
  have hm : moment ν < ∞ := hν.2.trans_lt (ENNReal.natCast_lt_top j)
  obtain ⟨μ, hμ⟩ := exists_isShapeNorm (atom_lt_half hj hν) hm
  have hμt := IsTimeConstant.of_isShapeNorm hμ
  obtain ⟨A, b, hA, hA', hb⟩ := exists_constants μ
  have hp0 : (0 : ℝ) < prec r := by exact_mod_cast prec_pos r
  have hp1 : (prec r : ℝ) ≤ 1 := by exact_mod_cast prec_le_one r
  have hq0 : (0 : ℝ) < prec (r + 1) := by exact_mod_cast prec_pos (r + 1)
  have hq1 : (prec (r + 1) : ℝ) ≤ 1 := by exact_mod_cast prec_le_one (r + 1)
  -- the size of the directions used for the gauge
  obtain ⟨R, hR⟩ := exists_nat_ge (3 * (b : ℚ≥0) / (prec (r + 1) * (A : ℚ≥0)⁻¹) + 1)
  have hA0 : (0 : ℚ≥0) < A := Nat.cast_pos.2 hA
  have ha0 : (0 : ℚ≥0) < (A : ℚ≥0)⁻¹ := inv_pos.2 hA0
  have hR1 : 1 ≤ R := by
    have : (1 : ℚ≥0) ≤ R := le_add_self.trans hR
    exact_mod_cast this
  have hbR : 3 * (b : ℚ≥0) ≤ prec (r + 1) * (A : ℚ≥0)⁻¹ * R := by
    have h1 := le_self_add.trans hR
    rwa [div_le_iff₀' (mul_pos (prec_pos _) ha0)] at h1
  -- rational points of the enlarged unit ball that are almost extreme in the given directions
  have hv : ∀ u : ℤ × ℤ, u ∈ dirs R → ∃ v : ℚ × ℚ, μ.1 (ratPoint v) < 1 + (prec r : ℝ) ∧
      (1 - (prec (r + 1) : ℝ) / 8) * supportFun (unitBall μ) (toPlane u) < (dot u v : ℝ) := by
    intro u hu
    have hpos := supportFun_unitBall_pos μ (toPlane_ne_zero (mem_dirs.1 hu).1)
    obtain ⟨x, hx, hxu⟩ := exists_eq_supportFun (isCompact_unitBall μ) (unitBall_nonempty μ)
      (toPlane u)
    obtain ⟨v, hv1, hv2⟩ := exists_ratPoint_mem
      (U := {y | μ.1 y < 1 + (prec r : ℝ)} ∩
        {y | (1 - (prec (r + 1) : ℝ) / 8) * supportFun (unitBall μ) (toPlane u) <
          ⟪toPlane u, y⟫})
      ((isOpen_lt (continuous_planeNorm μ) continuous_const).inter
        (isOpen_lt continuous_const (continuous_inner_left _)))
      ⟨x, lt_of_le_of_lt (show μ.1 x ≤ 1 from hx) (lt_add_of_pos_right 1 hp0), by
        rw [Set.mem_ofPred_eq, ← hxu]
        nlinarith⟩
    exact ⟨v, hv1, by rw [← inner_ratPoint]; exact hv2⟩
  choose! f hf1 hf2 using hv
  set P := (dirs R).map f with hP
  have hdir : ∀ u ∈ dirs R, f u ∈ P := fun u hu => List.mem_map_of_mem hu
  have hP0 : P ≠ [] :=
    List.ne_nil_of_mem (hdir (1, 0) (mem_dirs_of_mem_axes hR1 (by simp [axes])))
  have hsup : ∀ u ∈ dirs R,
      (1 - (prec (r + 1) : ℝ) / 8) * supportFun (unitBall μ) (toPlane u) < support P u :=
    fun u hu => (hf2 u hu).trans_le (by exact_mod_cast dot_le_support (hdir u hu) u)
  have hs : ∀ u ∈ dirs R, supportFun (unitBall μ) (toPlane u) / 2 < support P u := fun u hu => by
    have h1 := supportFun_unitBall_pos μ (toPlane_ne_zero (mem_dirs.1 hu).1)
    have h2 := hsup u hu
    nlinarith
  have hsb : ∀ u ∈ dirs R, 0 < support P u ∧ 2 * supNorm u ≤ ((b : ℚ≥0) : ℚ) * support P u := by
    intro u hu
    have h1 := supportFun_unitBall_pos μ (toPlane_ne_zero (mem_dirs.1 hu).1)
    have h2 := hs u hu
    constructor
    · have h3 : (0 : ℝ) < support P u := by linarith
      exact_mod_cast h3
    · have h3 : 2 * (supNorm u : ℝ) ≤ b * support P u :=
        (hb u (mem_dirs.1 hu).1).trans (by gcongr)
      rw [NNRat.cast_natCast]
      exact_mod_cast h3
  have hax : ∀ u ∈ axes, (((A : ℚ≥0)⁻¹ : ℚ≥0) : ℚ) * support P u ≤ 1 := fun u hu => by
    have hA1 : (0 : ℚ) < A := Nat.cast_pos.2 hA
    push_cast
    rw [inv_mul_le_iff₀ hA1, mul_one]
    obtain ⟨v, hv, hvu⟩ := exists_dot_eq_support hP0 u
    obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hv
    have h1 := inner_le_mul μ (toPlane u) (ratPoint (f u'))
    have h2 := supportFun_unitBall_pos μ
      (toPlane_ne_zero (mem_dirs.1 (mem_dirs_of_mem_axes le_rfl hu)).1)
    have h3 : (support P u : ℝ) ≤ A := by
      rw [hvu, ← inner_ratPoint]
      refine h1.trans (le_trans ?_ (hA' u hu))
      have h4 := hf1 u' hu'
      nlinarith
    exact_mod_cast h3
  have hle : ∀ z, (1 - (prec (r + 1) : ℝ) / 8) * (gauge R P z : ℚ≥0) ≤ μ.1 (toPlane z) := by
    intro z
    have hμ0 : 0 ≤ μ.1 (toPlane z) := apply_nonneg _ _
    have hc : (0 : ℝ) < 1 - (prec (r + 1) : ℝ) / 8 := by linarith
    have key : ∀ l : List (ℤ × ℤ), (∀ u ∈ l, u ∈ dirs R) →
        ((supl (fun u => ((idot u z : ℚ) / support P u).toNNRat) l : ℚ≥0) : ℝ) ≤
          μ.1 (toPlane z) / (1 - (prec (r + 1) : ℝ) / 8) := by
      intro l hl
      induction l with
      | nil => simpa [supl] using div_nonneg hμ0 hc.le
      | cons u l ih =>
        have hu := hl u List.mem_cons_self
        have ih' := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
        have hsu : (0 : ℝ) < support P u := by exact_mod_cast (hsb u hu).1
        have h1 : (((((idot u z : ℚ) / support P u).toNNRat : ℚ≥0) : ℚ) : ℝ) ≤
            μ.1 (toPlane z) / (1 - (prec (r + 1) : ℝ) / 8) := by
          rcases le_total ((idot u z : ℚ) / support P u) 0 with h0 | h0
          · rw [Rat.toNNRat_of_nonpos h0]
            simpa using div_nonneg hμ0 hc.le
          rw [Rat.coe_toNNRat _ h0, Rat.cast_div, div_le_div_iff₀ hsu hc]
          have h2 := inner_le_mul μ (toPlane u) (toPlane z)
          have h3 : ⟪toPlane u, toPlane z⟫ = ((idot u z : ℚ) : ℝ) := by
            rw [inner_toPlane, toPlane_apply_zero, toPlane_apply_one]
            simp [idot]
          rw [h3] at h2
          calc ((idot u z : ℚ) : ℝ) * (1 - (prec (r + 1) : ℝ) / 8)
              ≤ supportFun (unitBall μ) (toPlane u) * μ.1 (toPlane z) *
                  (1 - (prec (r + 1) : ℝ) / 8) := by gcongr
            _ = μ.1 (toPlane z) * ((1 - (prec (r + 1) : ℝ) / 8) *
                  supportFun (unitBall μ) (toPlane u)) := by ring
            _ ≤ _ := by gcongr; exact (hsup u hu).le
        change ((max _ _ : ℚ≥0) : ℝ) ≤ _
        rw [NNRat.cast_max]
        refine max_le ?_ ih'
        exact_mod_cast h1
    have h := key (dirs R) fun u hu => hu
    rwa [le_div_iff₀ hc, mul_comm] at h
  obtain ⟨M, m, L, hM, hL, hη, hlow⟩ :=
    exists_low hμ (isGauge_gauge hR1 hsb hax) ha0 hle
  have hup : ∀ v : ℚ × ℚ, v ∈ P → ∃ w, ValidUp v w ∧ capMean ν (upEntry j r w).1
      (upEntry j r w).2.1 + toE (upEntry j r w).2.2.1 < toE (upEntry j r w).2.2.2 := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    refine exists_up hμt hν.2 r (fun h0 => ?_) (hf1 u hu)
    have h1 := supportFun_unitBall_pos μ (toPlane_ne_zero (mem_dirs.1 hu).1)
    have h2 := (mul_pos (show (0 : ℝ) < 1 - (prec (r + 1) : ℝ) / 8 by linarith) h1).trans
      (hf2 u hu)
    rw [h0] at h2
    simp [dot] at h2
  choose! w hw1 hw2 using hup
  refine ⟨(P, ((A : ℚ≥0)⁻¹, b, M, m, L, R), P.map w),
    ⟨hP0, ha0, hM, hL, hR1, hbR, hsb, hax, hη⟩, hlow, ?_⟩
  intro g hg
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hg
  exact ⟨upEntry j r (w v), List.mem_map_of_mem (List.mem_filter.2
    ⟨List.mem_map_of_mem hv, decide_eq_true (hw1 v hv)⟩), hw2 v hv⟩

/-! ### The lists of polygons -/

/-- The certificate with a given number, if it is valid. -/
def certificate (r n : ℕ) : Option Certificate :=
  (Encodable.decode n : Option Certificate).filter fun c => decide (ValidLow r c)

theorem certificate_encode {r : ℕ} {c : Certificate} (h : ValidLow r c) :
    certificate r (Encodable.encode c) = some c := by
  rw [certificate, Encodable.encodek, Option.filter_eq_some_iff]
  exact ⟨rfl, decide_eq_true h⟩

/-- The test with a given number. -/
def tests (j r n : ℕ) : Option Test := (certificate r n).map (toTest j r)

theorem exists_stage_tests {j : ℕ} (hj : 3 ≤ j) (r : ℕ) : ∃ s, Stage (tests j r) j s :=
  exists_stage hj fun ν hν => by
    obtain ⟨c, h1, h2⟩ := exists_certificate hj r hν
    exact ⟨Encodable.encode c, toTest j r c,
      Option.map_eq_some_iff.2 ⟨c, certificate_encode h1, rfl⟩, h2⟩

/-- **The list of rational polygons.** It is computed from two integers: enumerate the
certificates until every law on the current grid passes one of them, and keep the certificates
that some law on the grid passes. -/
def polygons (j r : ℕ) : List (List (ℚ × ℚ)) :=
  if hj : 3 ≤ j then
    let s := Nat.find (exists_stage_tests hj r)
    (((List.range s).filterMap (certificate r)).filter fun c => decide
      (∃ g : Fin (mesh j s ^ 4) → Fin (mesh j s ^ 2 + 1), GridFamily j (gridPt _ g) ∧
        GridHolds (mesh j s) (gridPt _ g) (toTest j r c))).map Prod.fst
  else []

theorem certificate_eq_some {r n : ℕ} {c : Certificate} (h : certificate r n = some c) :
    ValidLow r c := by
  rw [certificate, Option.filter_eq_some_iff] at h
  exact of_decide_eq_true h.2

/-- Every polygon in a list belongs to a valid certificate that some finitely supported rational
law of the class passes. -/
theorem of_mem_polygons {j r : ℕ} (hj : 3 ≤ j) {P : List (ℚ × ℚ)} (hP : P ∈ polygons j r) :
    ∃ c : Certificate, c.1 = P ∧ ValidLow r c ∧ ∃ (K : ℕ) (_ : NeZero K) (v : Fin K → ℚ≥0),
      gridProb v ∈ Family j ∧ Holds (gridProb v) (toTest j r c) := by
  rw [polygons, dite_eq_left hj] at hP
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hP
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hc
  obtain ⟨n, -, hn⟩ := List.mem_filterMap.1 h1
  obtain ⟨g, hg1, hg2⟩ := of_decide_eq_true h2
  have hN : 0 < mesh j (Nat.find (exists_stage_tests hj r)) := by
    simp only [mesh]; positivity
  have hK : NeZero (mesh j (Nat.find (exists_stage_tests hj r)) ^ 4) := ⟨(pow_pos hN 4).ne'⟩
  exact ⟨c, rfl, certificate_eq_some hn, _, hK, gridPt _ g, gridProb_mem (by omega) hg1,
    hg2.holds⟩

/-- Every law of the class passes a certificate whose polygon is in the list. -/
theorem exists_mem_polygons {j : ℕ} (hj : 3 ≤ j) (r : ℕ) {ν : ProbabilityMeasure ℝ≥0}
    (hν : ν ∈ Family j) : ∃ c : Certificate, c.1 ∈ polygons j r ∧ ValidLow r c ∧
      Holds ν (toTest j r c) := by
  set s := Nat.find (exists_stage_tests hj r) with hs
  have hstage : Stage (tests j r) j s := Nat.find_spec (exists_stage_tests hj r)
  obtain ⟨g, hg1, hg2⟩ := exists_grid hj s hν
  obtain ⟨n, hn, T, hT, hgT⟩ := hstage g hg1
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hT)
  refine ⟨c, ?_, certificate_eq_some hc, hg2 _ hgT⟩
  rw [polygons, dite_eq_left hj]
  exact List.mem_map_of_mem (List.mem_filter.2
    ⟨List.mem_filterMap.2 ⟨n, hn, hc⟩, decide_eq_true ⟨g, hg1, hgT⟩⟩)

/-! ### Approximation of the shapes of a class -/

/-- Every law of a class has a time constant. -/
theorem exists_isTimeConstant {j : ℕ} (hj : 3 ≤ j) {ν : ProbabilityMeasure ℝ≥0}
    (hν : ν ∈ Family j) : ∃ μ : PlaneNorm, IsTimeConstant ν μ := by
  obtain ⟨μ, hμ⟩ := exists_isShapeNorm (atom_lt_half hj hν)
    (hν.2.trans_lt (ENNReal.natCast_lt_top j))
  exact ⟨μ, IsTimeConstant.of_isShapeNorm hμ⟩

/-- **Every shape is approximated.** For each law of the class, some polygon in the list contains
`(1 - 2⁻ʳ) B` and is contained in `(1 + 2⁻ʳ) B`, where `B` is the limit shape. -/
theorem exists_near_polygon {j : ℕ} (hj : 3 ≤ j) (r : ℕ) {ν : ProbabilityMeasure ℝ≥0}
    (hν : ν ∈ Family j) {μ : PlaneNorm} (hμ : IsTimeConstant ν μ) :
    ∃ P ∈ polygons j r, Near r P μ := by
  obtain ⟨c, h1, h2, h3⟩ := exists_mem_polygons hj r hν
  exact ⟨c.1, h1, near_of_holds hν.2 h2 h3 hμ⟩

/-- **No polygon is spurious.** Each polygon in the list approximates in the same way the limit
shape of the uniform law on finitely many rational numbers, listed with repetitions, that belongs
to the class. -/
theorem exists_near_law {j r : ℕ} (hj : 3 ≤ j) {P : List (ℚ × ℚ)} (hP : P ∈ polygons j r) :
    ∃ (K : ℕ) (_ : NeZero K) (v : Fin K → ℚ≥0), gridProb v ∈ Family j ∧
      ∃ μ : PlaneNorm, IsTimeConstant (gridProb v) μ ∧ Near r P μ := by
  obtain ⟨c, rfl, hc, K, hK, v, hv, hT⟩ := of_mem_polygons hj hP
  obtain ⟨μ, hμ⟩ := exists_isTimeConstant hj hv
  exact ⟨K, hK, v, hv, μ, hμ, near_of_holds hv.2 hc hT hμ⟩

/-- **Continuity.** At every precision one polygon approximates the limit shapes of all laws of
the class near a given law. -/
theorem exists_near_eventually {j : ℕ} (hj : 3 ≤ j) (r : ℕ) {ν : ProbabilityMeasure ℝ≥0}
    (hν : ν ∈ Family j) : ∃ P : List (ℚ × ℚ), ∀ᶠ ν' in 𝓝 ν, ν' ∈ Family j →
      ∀ μ : PlaneNorm, IsTimeConstant ν' μ → Near r P μ := by
  obtain ⟨c, hc, hT⟩ := exists_certificate hj r hν
  refine ⟨c.1, ?_⟩
  filter_upwards [eventually_holds hT] with ν' hT' hν' μ hμ
  exact near_of_holds hν'.2 hc hT' hμ

/-- The lists are nonempty, since the constant law belongs to every class. -/
theorem polygons_ne_nil {j : ℕ} (hj : 3 ≤ j) (r : ℕ) : polygons j r ≠ [] := by
  have hmem : (⟨Measure.dirac 1, inferInstance⟩ : ProbabilityMeasure ℝ≥0) ∈ Family j := by
    have hj' : (3 : ℝ) ≤ j := by exact_mod_cast hj
    have hj0 : (0 : ℝ≥0) < j := Nat.cast_pos.2 (by omega)
    constructor
    · have h1 : (1 : ℝ≥0) ∉ Set.Iio (1 / (j : ℝ≥0)) := by
        rw [Set.mem_Iio, not_lt, div_le_iff₀ hj0, one_mul]
        exact_mod_cast (by omega : 1 ≤ j)
      change (Measure.dirac (1 : ℝ≥0)).real _ ≤ _
      rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_notMem h1,
        ENNReal.toReal_zero, sub_nonneg]
      gcongr
      linarith
    · change moment (Measure.dirac 1) ≤ j
      rw [moment, law, Measure.infinitePi_dirac,
        lintegral_dirac' _ (measurable_minEdge.coe_nnreal_ennreal.pow_const 2)]
      simp only [minEdge, min_self, ENNReal.coe_one, one_pow]
      exact_mod_cast (by omega : 1 ≤ j)
  obtain ⟨c, hc, -⟩ := exists_mem_polygons hj r hmem
  exact List.ne_nil_of_mem hc

/-! ### The characterization -/

/-- A set is a limit shape if it is the unit ball of the time constant for independent edge
times with a common law. The law has mass less than `1/2` at zero, and the minimum of four
independent times has a finite second moment. -/
def IsLimitShape (B : Set Plane) : Prop :=
  ∃ ν : Measure ℝ≥0, IsProbabilityMeasure ν ∧ ν {0} < 1 / 2 ∧
    ∫⁻ x : Fin 4 → ℝ≥0, ((⨅ i, x i : ℝ≥0) : ℝ≥0∞) ^ 2 ∂Measure.pi (fun _ => ν) < ∞ ∧
    ∃ μ : PlaneNorm, IsTimeConstant ν μ ∧ B = {x | μ.1 x ≤ 1}

theorem moment_eq (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] : moment ν =
    ∫⁻ x : Fin 4 → ℝ≥0, ((⨅ i, x i : ℝ≥0) : ℝ≥0∞) ^ 2 ∂Measure.pi (fun _ => ν) := by
  have h1 := (isIIDWeights_law ν).1.precomp (g := originEdges) originEdges_injective
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (originEdges i)).aemeasurable)).1 h1
  have h3 : (law ν).map (fun ω i => ω (originEdges i)) = Measure.pi fun _ : Fin 4 => ν := by
    refine h2.trans ?_
    congr 1
    funext i
    exact ((isIIDWeights_law ν).2 (originEdges i)).map_eq
  have hmeas : Measurable fun x : Fin 4 → ℝ≥0 => ((⨅ i, x i : ℝ≥0) : ℝ≥0∞) ^ 2 :=
    (Measurable.iInf fun i => measurable_pi_apply i).coe_nnreal_ennreal.pow_const 2
  rw [← h3, lintegral_map hmeas (show Measurable fun (ω : Config) i => ω (originEdges i) from
    Measurable.of_eval fun i => measurable_pi_apply _)]
  refine lintegral_congr fun ω => ?_
  congr 2
  refine le_antisymm (le_ciInf fun i => ?_) ?_
  · fin_cases i
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  · exact le_min (le_min (ciInf_le (OrderBot.bddBelow _) 0) (ciInf_le (OrderBot.bddBelow _) 1))
      (le_min (ciInf_le (OrderBot.bddBelow _) 2) (ciInf_le (OrderBot.bddBelow _) 3))

theorem isLimitShape_iff_family {B : Set Plane} : IsLimitShape B ↔
    ∃ j, 3 ≤ j ∧ ∃ ν ∈ Family j, ∃ μ : PlaneNorm, IsTimeConstant ν μ ∧ B = unitBall μ := by
  constructor
  · rintro ⟨ν, hν, h0, hm, μ, hμ, hB⟩
    obtain ⟨j, hj, h⟩ := exists_family ⟨ν, hν⟩ h0 (by
      change moment ν < ∞
      rwa [moment_eq])
    exact ⟨j, hj, _, h, μ, hμ, hB⟩
  · rintro ⟨j, hj, ν, hν, μ, hμ, hB⟩
    refine ⟨ν, inferInstance, atom_lt_half hj hν, ?_, μ, hμ, hB⟩
    rw [← moment_eq]
    exact hν.2.trans_lt (ENNReal.natCast_lt_top j)

theorem tendsto_prec : Tendsto (fun r => ((prec r : ℚ≥0) : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  refine h.congr fun r => ?_
  simp [prec]

theorem prec_anti {r s : ℕ} (h : r ≤ s) : ((prec s : ℚ≥0) : ℝ) ≤ (prec r : ℚ≥0) := by
  have : prec s ≤ prec r := pow_le_pow_right_of_le_one' (by norm_num) h
  exact_mod_cast this

/-- Values that agree up to a factor close to one at every level of precision are equal. -/
theorem le_of_near {b w : ℝ} {R : ℕ}
    (h : ∀ r ≥ R, (1 - (prec r : ℝ)) ^ 2 * b ≤ (1 + (prec r : ℝ)) ^ 2 * w) : b ≤ w := by
  have h1 : Tendsto (fun r => (1 - (prec r : ℝ)) ^ 2 * b) atTop (𝓝 ((1 - 0) ^ 2 * b)) :=
    ((tendsto_const_nhds.sub tendsto_prec).pow 2).mul_const b
  have h2 : Tendsto (fun r => (1 + (prec r : ℝ)) ^ 2 * w) atTop (𝓝 ((1 + 0) ^ 2 * w)) :=
    ((tendsto_const_nhds.add tendsto_prec).pow 2).mul_const w
  have h3 := le_of_tendsto_of_tendsto h1 h2 (eventually_atTop.2 ⟨R, h⟩)
  simpa using h3

/-- A set passes the tests of a class if at every level `r ≥ 1` some polygon in the finite list
`polygons j r` agrees with it up to the factors `1 ± 2⁻ʳ` in the support values of all nonzero
integer directions with entries at most `r`. -/
def PassesTests (j : ℕ) (B : Set Plane) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ P ∈ polygons j r, ∀ u : ℤ × ℤ, u ≠ 0 → |u.1| ≤ r → |u.2| ≤ r →
    (1 - (1 / 2) ^ r) * supportFun B (toPlane u) ≤ supportFun (polygon P) (toPlane u) ∧
      supportFun (polygon P) (toPlane u) ≤ (1 + (1 / 2) ^ r) * supportFun B (toPlane u)

/-- **The shapes of one class.** A nonempty compact convex set is the limit shape of a law of the
class if and only if it passes the tests of the class. -/
theorem class_iff {j : ℕ} (hj : 3 ≤ j) {B : Set Plane} (hne : B.Nonempty) (hB : IsCompact B)
    (hconv : Convex ℝ B) :
    (∃ ν ∈ Family j, ∃ μ : PlaneNorm, IsTimeConstant ν μ ∧ B = unitBall μ) ↔
      PassesTests j B := by
  constructor
  · rintro ⟨ν, hν, μ, hμ, rfl⟩ r -
    obtain ⟨P, hP, h⟩ := exists_near_polygon hj r hν hμ
    exact ⟨P, hP, fun u _ _ _ => h.support _⟩
  · intro h
    have h' : ∀ r : ℕ, ∃ ν ∈ Family j, ∃ μ : PlaneNorm, IsTimeConstant ν μ ∧
        ∃ P : List (ℚ × ℚ), Near (r + 1) P μ ∧ ∀ u : ℤ × ℤ, u ≠ 0 → supNorm u ≤ r →
          (1 - (1 / 2) ^ (r + 1)) * supportFun B (toPlane u) ≤ supportFun (polygon P) (toPlane u) ∧
          supportFun (polygon P) (toPlane u) ≤
            (1 + (1 / 2) ^ (r + 1)) * supportFun B (toPlane u) := by
      intro r
      obtain ⟨P, hP, hu⟩ := h (r + 1) (by omega)
      obtain ⟨K, hK, v, hv, μ, hμ, hPμ⟩ := exists_near_law hj hP
      refine ⟨_, hv, μ, hμ, P, hPμ, fun u hu0 hur => hu u hu0 ?_ ?_⟩
      · obtain ⟨⟨h1, h2⟩, -⟩ := supNorm_le_iff.1 hur
        push_cast
        exact abs_le.2 ⟨by omega, by omega⟩
      · obtain ⟨-, h1, h2⟩ := supNorm_le_iff.1 hur
        push_cast
        exact abs_le.2 ⟨by omega, by omega⟩
    choose ν hν μ' hμ' P hPμ hPB using h'
    obtain ⟨ν₀, hν₀, hcl⟩ := (isCompact_family j).exists_mapClusterPt (f := atTop) (u := ν)
      (tendsto_principal.2 (Eventually.of_forall hν))
    obtain ⟨μ, hμ⟩ := exists_isTimeConstant hj hν₀
    refine ⟨ν₀, hν₀, μ, hμ, ?_⟩
    -- the support values of the set and of the unit ball agree at every level of precision
    have key : ∀ u : ℤ × ℤ, u ≠ 0 → ∀ r ≥ 1,
        (1 - (prec r : ℝ)) ^ 2 * supportFun B (toPlane u) ≤
          (1 + (prec r : ℝ)) ^ 2 * supportFun (unitBall μ) (toPlane u) ∧
        (1 - (prec r : ℝ)) ^ 2 * supportFun (unitBall μ) (toPlane u) ≤
          (1 + (prec r : ℝ)) ^ 2 * supportFun B (toPlane u) := by
      intro u hu r hr
      obtain ⟨Q, hQ⟩ := exists_near_eventually hj r hν₀
      obtain ⟨s, hs1, hs2⟩ := ((hcl.frequently hQ).and_eventually
        (eventually_ge_atTop (max r (supNorm u)))).exists
      obtain ⟨a1, a2⟩ := (hQ.self_of_nhds hν₀ μ hμ).support (toPlane u)
      obtain ⟨b1, b2⟩ := (hs1 (hν s) _ (hμ' s)).support (toPlane u)
      obtain ⟨d1, d2⟩ := (hPμ s).support (toPlane u)
      obtain ⟨e1, e2⟩ := hPB s u hu ((le_max_right _ _).trans hs2)
      have hw := supportFun_unitBall_pos μ (toPlane_ne_zero hu)
      have hw' := supportFun_unitBall_pos (μ' s) (toPlane_ne_zero hu)
      have hδ0 : (0 : ℝ) < prec (s + 1) := by exact_mod_cast prec_pos (s + 1)
      have hδ : ((prec (s + 1) : ℚ≥0) : ℝ) ≤ prec r :=
        prec_anti (((le_max_left _ _).trans hs2).trans (Nat.le_succ s))
      have hδ1 : ((prec r : ℚ≥0) : ℝ) ≤ 1 / 2 := by
        have := prec_anti hr
        rwa [cast_prec 1, pow_one] at this
      simp only [← cast_prec] at a1 a2 b1 b2 d1 d2 e1 e2
      generalize supportFun B (toPlane u) = β at *
      generalize supportFun (unitBall μ) (toPlane u) = w at *
      generalize supportFun (unitBall (μ' s)) (toPlane u) = w' at *
      generalize ((prec (s + 1) : ℚ≥0) : ℝ) = ε at *
      generalize ((prec r : ℚ≥0) : ℝ) = δ at *
      have hb : 0 < β := by
        have h1 : 0 < (1 + ε) * β := lt_of_lt_of_le (mul_pos (by linarith) hw') (d1.trans e2)
        exact pos_of_mul_pos_right h1 (by linarith)
      have h1 : (1 - δ) * β ≤ (1 + δ) * w' :=
        calc (1 - δ) * β ≤ (1 - ε) * β := by gcongr
          _ ≤ (1 + ε) * w' := e1.trans d2
          _ ≤ (1 + δ) * w' := by gcongr
      have h2 : (1 - δ) * w' ≤ (1 + δ) * β :=
        calc (1 - δ) * w' ≤ (1 - ε) * w' := by gcongr
          _ ≤ (1 + ε) * β := d1.trans e2
          _ ≤ (1 + δ) * β := by gcongr
      have h3 : (1 - δ) * w' ≤ (1 + δ) * w := b1.trans a2
      have h4 : (1 - δ) * w ≤ (1 + δ) * w' := a1.trans b2
      have hδ' : 0 ≤ 1 - δ := by linarith
      have hδ'' : 0 ≤ 1 + δ := by linarith
      constructor
      · calc (1 - δ) ^ 2 * β = (1 - δ) * ((1 - δ) * β) := by ring
          _ ≤ (1 - δ) * ((1 + δ) * w') := by gcongr
          _ = (1 + δ) * ((1 - δ) * w') := by ring
          _ ≤ (1 + δ) * ((1 + δ) * w) := by gcongr
          _ = _ := by ring
      · calc (1 - δ) ^ 2 * w = (1 - δ) * ((1 - δ) * w) := by ring
          _ ≤ (1 - δ) * ((1 + δ) * w') := by gcongr
          _ = (1 + δ) * ((1 - δ) * w') := by ring
          _ ≤ (1 + δ) * ((1 + δ) * β) := by gcongr
          _ = _ := by ring
    exact Set.Subset.antisymm
      (subset_of_supportFun_le hB (isCompact_unitBall μ) (unitBall_nonempty μ)
        (convex_unitBall μ) fun u hu => le_of_near fun r hr => (key u hu r hr).1)
      (subset_of_supportFun_le (isCompact_unitBall μ) hB hne hconv
        fun u hu => le_of_near fun r hr => (key u hu r hr).2)

/-- **Realizable limit shapes.** A nonempty compact convex set in the plane is a limit shape of
first-passage percolation with independent and identically distributed edge times if and only if
there is an integer `j ≥ 3` such that at every level `r ≥ 1` some polygon in the finite list
`polygons j r` agrees with the set up to the factors `1 ± 2⁻ʳ` in the support values of all
nonzero integer directions with entries at most `r`. -/
theorem isLimitShape_iff {B : Set Plane} (hne : B.Nonempty) (hB : IsCompact B)
    (hconv : Convex ℝ B) : IsLimitShape B ↔
      ∃ j : ℕ, 3 ≤ j ∧ ∀ r : ℕ, 1 ≤ r → ∃ P ∈ polygons j r, ∀ u : ℤ × ℤ, u ≠ 0 →
        |u.1| ≤ r → |u.2| ≤ r →
          (1 - (1 / 2) ^ r) * supportFun B (toPlane u) ≤ supportFun (polygon P) (toPlane u) ∧
          supportFun (polygon P) (toPlane u) ≤ (1 + (1 / 2) ^ r) * supportFun B (toPlane u) :=
  isLimitShape_iff_family.trans
    (exists_congr fun _ => and_congr_right fun hj => class_iff hj hne hB hconv)

/-- A set outside one class fails some finite test of the class. -/
theorem exists_failed_test {j : ℕ} (hj : 3 ≤ j) {B : Set Plane} (hne : B.Nonempty)
    (hB : IsCompact B) (hconv : Convex ℝ B)
    (h : ¬∃ ν ∈ Family j, ∃ μ : PlaneNorm, IsTimeConstant ν μ ∧ B = unitBall μ) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ P ∈ polygons j r, ∃ u : ℤ × ℤ, u ≠ 0 ∧ |u.1| ≤ r ∧ |u.2| ≤ r ∧
      ¬((1 - (1 / 2) ^ r) * supportFun B (toPlane u) ≤ supportFun (polygon P) (toPlane u) ∧
        supportFun (polygon P) (toPlane u) ≤ (1 + (1 / 2) ^ r) * supportFun B (toPlane u)) := by
  rw [class_iff hj hne hB hconv, PassesTests] at h
  push Not at h
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, fun P hP => ?_⟩
  obtain ⟨u, h1, h2, h3, h4⟩ := h P hP
  exact ⟨u, h1, h2, h3, fun h5 => absurd h5.2 (not_le.2 (h4 h5.1))⟩

end LimitShapes
