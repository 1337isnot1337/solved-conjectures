import Conjectures.GeodesicIntersectionEntropy.Model
import Conjectures.GeodesicIntersectionEntropy.Area

/-!
# Exponential growth of orbits and of closed geodesics

Disjoint balls about the points of an orbit give the bound `O(e ^ R)` for the orbit. Conjugating
each element so that it moves some point of a fixed compact set by little more than its length
gives the bound `O(e ^ B)` for the classes of length at most `B`.
-/

open MeasureTheory Set
open scoped MatrixGroups Pointwise UpperHalfPlane ENNReal

namespace GeodesicIntersectionEntropy

variable {Γ : Subgroup SL(2, ℝ)}

theorem dist_smul_smul (g : Γ) (z w : ℍ) : dist (g • z) (g • w) = dist z w :=
  dist_smul (g : SL(2, ℝ)) z w

theorem finite_near (hΓ : IsSurfaceGroup Γ) (p : ℍ) (R : ℝ) :
    {g : Γ | dist p (g • p) ≤ R}.Finite := by
  have := hΓ.discrete
  refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ)
    (isCompact_singleton (x := p)) (isCompact_closedBall p R)).subset ?_
  intro g hg
  have h : g • p ∈ Metric.closedBall p R := by rw [Metric.mem_closedBall, dist_comm]; exact hg
  have h2 : (((g • ·) '' {p}) ∩ Metric.closedBall p R).Nonempty := ⟨g • p, ⟨p, rfl, rfl⟩, h⟩
  exact h2

/-- The orbit of `p` is uniformly separated. -/
theorem exists_separation (hΓ : IsSurfaceGroup Γ) (p : ℍ) :
    ∃ δ > 0, ∀ g : Γ, g ≠ 1 → 2 * δ ≤ dist p (g • p) := by
  have hf := (finite_near hΓ p 1).subset
    (inter_subset_left : {g : Γ | dist p (g • p) ≤ 1} ∩ {g | g ≠ 1} ⊆ _)
  rcases ({g : Γ | dist p (g • p) ≤ 1} ∩ {g | g ≠ 1}).eq_empty_or_nonempty with h | h
  · refine ⟨1 / 2, by norm_num, fun g hg => ?_⟩
    by_contra hlt
    have : g ∈ {g : Γ | dist p (g • p) ≤ 1} ∩ {g | g ≠ 1} :=
      ⟨by simp only [mem_ofPred_eq]; linarith, hg⟩
    simp [h] at this
  · obtain ⟨g₀, hg₀, hmin⟩ := exists_min_image _ (fun g : Γ => dist p (g • p)) hf h
    have hpos : 0 < dist p (g₀ • p) := dist_pos.2 fun e => hg₀.2 (hΓ.free g₀ p e.symm)
    refine ⟨dist p (g₀ • p) / 2, by positivity, fun g hg => ?_⟩
    by_cases h1 : dist p (g • p) ≤ 1
    · linarith [hmin g ⟨h1, hg⟩]
    · have := hg₀.1
      simp only [mem_ofPred_eq] at this
      linarith

/-- At most `C e ^ R` elements move `p` by at most `R`. -/
theorem orbit_count (hΓ : IsSurfaceGroup Γ) (p : ℍ) :
    ∃ C > 0, ∀ R : ℝ, ({g : Γ | dist p (g • p) ≤ R}.ncard : ℝ) ≤ C * Real.exp R := by
  obtain ⟨δ, hδ, hsep⟩ := exists_separation hΓ p
  set v := volume (Metric.ball p δ)
  have hv0 : 0 < v := volume_ball_pos p hδ
  have hvt : v ≠ ∞ := ((volume_ball_le p δ).trans_lt ENNReal.ofReal_lt_top).ne
  have hvr : 0 < v.toReal := ENNReal.toReal_pos hv0.ne' hvt
  refine ⟨8 * Real.exp δ / v.toReal, by positivity, fun R => ?_⟩
  set S := (finite_near hΓ p R).toFinset
  have hcard : {g : Γ | dist p (g • p) ≤ R}.ncard = S.card := ncard_eq_toFinset_card _ _
  have hdis : (S : Set Γ).PairwiseDisjoint fun g => Metric.ball (g • p) δ := by
    intro g _ h _ hne
    refine Metric.ball_disjoint_ball ?_
    have := hsep (g⁻¹ * h) (by rwa [Ne, inv_mul_eq_one])
    rw [← dist_smul_smul g, smul_smul, mul_inv_cancel_left] at this
    linarith
  have hball : ∀ g : Γ, volume (Metric.ball (g • p) δ) = v := by
    intro g
    have := volume_smul (g : SL(2, ℝ)) (Metric.ball p δ)
    rwa [Metric.smul_ball] at this
  have hsub : (⋃ g ∈ S, Metric.ball (g • p) δ) ⊆ Metric.ball p (R + δ) := by
    refine iUnion₂_subset fun g hg => Metric.ball_subset_ball' ?_
    have : dist p (g • p) ≤ R := by simpa [S] using hg
    rw [dist_comm]; linarith
  have h1 : (S.card : ℝ≥0∞) * v ≤ ENNReal.ofReal (8 * Real.exp (R + δ)) := by
    refine le_trans (le_of_eq ?_) ((measure_mono hsub).trans (volume_ball_le p _))
    rw [measure_biUnion_finset hdis fun _ _ => Metric.isOpen_ball.measurableSet]
    simp [hball]
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
    Real.exp_add] at h2
  rw [hcard, div_mul_eq_mul_div, le_div_iff₀ hvr]
  linarith

/-- Every closed geodesic passes through a fixed compact part of the surface. -/
def MeetsCompactPart (Γ : Subgroup SL(2, ℝ)) : Prop :=
  ∃ C : Set ℍ, IsCompact C ∧ ∀ g : Γ, IsHyp g → ∀ ε > 0, ∃ z ∈ C, ∃ h : Γ,
    dist z ((h * g * h⁻¹) • z) ≤ trLength g + ε

theorem IsClosedSurface.meetsCompactPart (h : IsClosedSurface Γ) : MeetsCompactPart Γ := by
  obtain ⟨C, hC, hcov⟩ := h
  refine ⟨C, hC, fun g _ ε hε => ?_⟩
  obtain ⟨w, hw⟩ := exists_lt_of_ciInf_lt (show trLength g < trLength g + ε by linarith)
  obtain ⟨k, hk⟩ := hcov w
  exact ⟨k • w, hk, k, (dist_conj (g : SL(2, ℝ)) k w).trans_le hw.le⟩

/-- The set of classes of hyperbolic elements of length at most `B`. -/
def shortClasses (Γ : Subgroup SL(2, ℝ)) (B : ℝ) : Set (ConjClasses Γ) :=
  {c | ∃ g : Γ, IsHyp g ∧ ConjClasses.mk g = c ∧ trLength g ≤ B}

/-- There are `O(e ^ B)` closed geodesics of length at most `B`. -/
theorem short_classes_bound (hΓ : IsSurfaceGroup Γ) (hC : MeetsCompactPart Γ) :
    ∃ C > 0, ∀ B : ℝ, (shortClasses Γ B).Finite ∧ ((shortClasses Γ B).ncard : ℝ) ≤
      C * Real.exp B := by
  obtain ⟨K, hK, hmeet⟩ := hC
  let p : ℍ := UpperHalfPlane.I
  obtain ⟨D, hD⟩ := hK.isBounded.subset_closedBall p
  obtain ⟨C, hCpos, hcount⟩ := orbit_count hΓ p
  refine ⟨C * Real.exp (2 * D + 1), by positivity, fun B => ?_⟩
  have hsub : shortClasses Γ B ⊆
      ConjClasses.mk '' {g : Γ | dist p (g • p) ≤ B + (2 * D + 1)} := by
    rintro _ ⟨g, hg, rfl, hB⟩
    obtain ⟨z, hz, h, hd⟩ := hmeet g hg 1 one_pos
    refine ⟨h * g * h⁻¹, ?_, ConjClasses.mk_eq_mk_iff_isConj.2
      (isConj_iff.2 ⟨h, rfl⟩).symm⟩
    have h1 : dist z p ≤ D := hD hz
    have h2 := dist_triangle4 p z ((h * g * h⁻¹) • z) ((h * g * h⁻¹) • p)
    rw [dist_smul_smul, dist_comm p z] at h2
    simp only [mem_ofPred_eq]
    linarith
  have hf := finite_near hΓ p (B + (2 * D + 1))
  refine ⟨(hf.image _).subset hsub, ?_⟩
  have h1 := (ncard_le_ncard hsub (hf.image _)).trans (ncard_image_le hf)
  have h2 := hcount (B + (2 * D + 1))
  rw [Real.exp_add] at h2
  have h3 : ((shortClasses Γ B).ncard : ℝ) ≤
    ({g : Γ | dist p (g • p) ≤ B + (2 * D + 1)}.ncard : ℝ) := by exact_mod_cast h1
  linarith

end GeodesicIntersectionEntropy
