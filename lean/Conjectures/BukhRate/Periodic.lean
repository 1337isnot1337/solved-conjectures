import Conjectures.BukhRate.Converse
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Periodic avoiding sets

A compact avoiding set in a cube, repeated with a slightly larger period, avoids the distances with
some room to spare and has the expected density.
-/

noncomputable section

open Filter Topology MeasureTheory
open scoped ENNReal

namespace BukhRate

variable {d : ℕ}

/-- The points of the lattice `T ℤᵈ`. -/
def lat (T : ℝ) (z : Fin d → ℤ) : Eu d := WithLp.toLp 2 fun i => T * z i

@[simp] theorem lat_apply (T : ℝ) (z : Fin d → ℤ) (i : Fin d) : lat T z i = T * z i := rfl

theorem lat_add (T : ℝ) (z w : Fin d → ℤ) : lat T (z + w) = lat T z + lat T w := by
  ext i
  simp [mul_add]

theorem lat_neg (T : ℝ) (z : Fin d → ℤ) : lat T (-z) = -lat T z := by
  ext i
  simp

/-- The periodic extension of a set. -/
def per (T : ℝ) (C : Set (Eu d)) : Set (Eu d) := {x | ∃ z : Fin d → ℤ, x - lat T z ∈ C}

theorem per_add {T : ℝ} {C : Set (Eu d)} {x : Eu d} (hx : x ∈ per T C) (z : Fin d → ℤ) :
    x + lat T z ∈ per T C := by
  obtain ⟨w, hw⟩ := hx
  refine ⟨w + z, ?_⟩
  rwa [lat_add, add_sub_add_right_eq_sub]

theorem measurableSet_per {T : ℝ} {C : Set (Eu d)} (hC : MeasurableSet C) :
    MeasurableSet (per T C) := by
  have h : per T C = ⋃ z : Fin d → ℤ, (fun x => x - lat T z) ⁻¹' C := by
    ext x
    simp [per]
  rw [h]
  exact .iUnion fun z => (measurable_sub_const _) hC

/-- Different copies of a set in a cube are separated. -/
theorem lt_dist_of_ne {R T : ℝ} {C : Set (Eu d)} (hC : C ⊆ cube d R) {x y : Eu d}
    {z w : Fin d → ℤ} (hT : 0 < T) (hx : x - lat T z ∈ C) (hy : y - lat T w ∈ C) (h : z ≠ w) :
    T - 2 * R ≤ dist x y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have h1 : |x i - T * z i| ≤ R := hC hx i
  have h2 : |y i - T * w i| ≤ R := hC hy i
  have h3 : T ≤ |T * z i - T * w i| := by
    rw [← mul_sub, abs_mul, abs_of_pos hT]
    refine le_mul_of_one_le_right hT.le ?_
    have h4 : 1 ≤ |z i - w i| := Int.one_le_abs (sub_ne_zero.mpr hi)
    exact_mod_cast h4
  have h5 : |x i - y i| ≤ dist x y := by
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (x - y) i
  have h6 : |T * z i - T * w i| ≤ |x i - y i| + |x i - T * z i| + |y i - T * w i| := by
    have h7 : T * z i - T * w i = (x i - y i) - (x i - T * z i) + (y i - T * w i) := by ring
    rw [h7]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
  linarith

/-- The density of a periodic set. -/
theorem le_upperDensity_per {R T : ℝ} {C : Set (Eu d)} (hC : C ⊆ cube d R) (hCm : MeasurableSet C)
    (hR : 0 ≤ R) (hT : 2 * R < T) : volume.real C / T ^ d ≤ upperDensity (per T C) := by
  classical
  have hT0 : 0 < T := by linarith
  refine le_upperDensity fun c hc => ?_
  have htend : Tendsto (fun N : ℕ => (N : ℝ) * T + T / 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hT0)
  refine htend.frequently (Eventually.frequently (.of_forall fun N => hc.le.trans ?_))
  let Z : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N
  let E : (Fin d → ℤ) → Set (Eu d) := fun z => (fun x => x + lat T (-z)) ⁻¹' C
  have hEm (z : Fin d → ℤ) : MeasurableSet (E z) := (measurable_add_const _) hCm
  have hEv (z : Fin d → ℤ) : volume.real (E z) = volume.real C := by
    rw [measureReal_def, measure_preimage_add_right, measureReal_def]
  have hCfin : volume C ≠ ∞ := ne_top_of_le_ne_top (volume_cube_ne_top R) (measure_mono hC)
  have hmem (z : Fin d → ℤ) (x : Eu d) (hx : x ∈ E z) : x - lat T z ∈ C := by
    have h1 : x + lat T (-z) ∈ C := hx
    rwa [lat_neg, ← sub_eq_add_neg] at h1
  have hdis : Set.PairwiseDisjoint (Z : Set (Fin d → ℤ)) E := by
    intro z _ w _ hzw
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have h1 := lt_dist_of_ne hC hT0 (hmem z x hx) (hmem w x hy) hzw
    rw [dist_self] at h1
    linarith
  have hsub : (⋃ z ∈ Z, E z) ⊆ per T C ∩ cube d (N * T + T / 2) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨z, hz, hx⟩ := hx
    refine ⟨⟨z, hmem z x hx⟩, fun i => ?_⟩
    have h1 : |x i - T * z i| ≤ R := hC (hmem z x hx) i
    have h2 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz i)
    have h3 : |(z i : ℝ)| ≤ N := by
      rw [abs_le]
      exact ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
    have h4 : |T * z i| ≤ N * T := by
      rw [abs_mul, abs_of_pos hT0, mul_comm]
      gcongr
    calc |x i| = |(x i - T * z i) + T * z i| := by congr 1; ring
      _ ≤ R + N * T := (abs_add_le _ _).trans (add_le_add h1 h4)
      _ ≤ N * T + T / 2 := by linarith
  have hcard : (Z.card : ℝ) = (2 * N + 1) ^ d := by
    have h1 : Z.card = (2 * N + 1) ^ d := by
      rw [Fintype.card_piFinset_const, Int.card_Icc]
      congr 1
      omega
    rw [h1]
    push_cast
    ring
  have hvol : (Z.card : ℝ) * volume.real C ≤ volume.real (per T C ∩ cube d (N * T + T / 2)) := by
    have h1 : volume.real (⋃ z ∈ Z, E z) = Z.card * volume.real C := by
      rw [measureReal_biUnion_finset hdis (fun z _ => hEm z) (fun z _ => by
        rw [measure_preimage_add_right]; exact hCfin)]
      simp only [hEv, Finset.sum_const, nsmul_eq_mul]
    rw [← h1]
    exact measureReal_mono hsub
      (ne_top_of_le_ne_top (volume_cube_ne_top _) (measure_mono Set.inter_subset_right))
  have hpos : (0 : ℝ) < N * T + T / 2 := by positivity
  rw [dens, volume_real_cube hpos.le, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) hvol
  rw [hcard, show 2 * ((N : ℝ) * T + T / 2) = (2 * N + 1) * T by ring, mul_pow]
  field_simp

/-- A periodic avoiding set avoids the distances with room to spare. -/
theorem exists_room {R T b : ℝ} {C : Set (Eu d)} (hC : C ⊆ cube d R) (hCc : IsCompact C)
    {B : Set ℝ} (hB : IsClosed B) (hBb : ∀ r ∈ B, r ≤ b) (hCB : Avoids B C) (hT0 : 0 < T)
    (hT : 2 * R + b < T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y a a' : Eu d, a ∈ per T C → a' ∈ per T C → dist x a ≤ δ →
      dist y a' ≤ δ → dist x y ∉ B := by
  let E : Set ℝ := (fun p : Eu d × Eu d => dist p.1 p.2) '' (C ×ˢ C)
  have hE : IsCompact E := (hCc.prod hCc).image continuous_dist
  have hdis : Disjoint E B := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨p, hp, rfl⟩ hB
    exact hCB _ hp.1 _ hp.2 hB
  obtain ⟨η, hη, hsep⟩ := Metric.exists_pos_forall_lt_edist hE hB hdis
  let δ : ℝ := min ((η : ℝ) / 2) ((T - 2 * R - b) / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by linarith)
  have h1 : δ ≤ (η : ℝ) / 2 := min_le_left _ _
  have h2 : δ ≤ (T - 2 * R - b) / 4 := min_le_right _ _
  refine ⟨δ, hδ, ?_⟩
  rintro x y a a' ⟨z, hz⟩ ⟨w, hw⟩ hx hy hxy
  have h3 : |dist a a' - dist x y| ≤ 2 * δ := by
    have h4 := dist_dist_dist_le a a' x y
    rw [Real.dist_eq, dist_comm a x, dist_comm a' y] at h4
    linarith
  by_cases h : z = w
  · subst h
    have h4 : dist a a' ∈ E := ⟨(a - lat T z, a' - lat T z), ⟨hz, hw⟩, by simp⟩
    have h5 := hsep _ h4 _ hxy
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg η.coe_nonneg,
      Real.dist_eq] at h5
    linarith
  · have h4 := lt_dist_of_ne hC hT0 hz hw h
    have h5 := hBb _ hxy
    linarith [(abs_le.mp h3).2]

/-- **Periodic approximation.** Below the avoiding density there is a measurable periodic set of
larger upper density which avoids the distances with room to spare. -/
theorem exists_periodic {B : Set ℝ} (hB : IsCompact B) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < avoidDensity d B) :
    ∃ (T : ℝ) (A : Set (Eu d)) (δ : ℝ), 0 < T ∧ MeasurableSet A ∧ p < upperDensity A ∧
      (∀ x ∈ A, ∀ z, x + lat T z ∈ A) ∧ 0 < δ ∧
        ∀ x y a a' : Eu d, a ∈ A → a' ∈ A → dist x a ≤ δ → dist y a' ≤ δ → dist x y ∉ B := by
  obtain ⟨S, hSm, hS, hpS⟩ := exists_lt_upperDensity hp
  obtain ⟨p', hp1, hp2⟩ := exists_between hpS
  obtain ⟨b, hb⟩ := hB.bddAbove
  let β : ℝ := max b 0 + 1
  have hβ : 0 < β := by positivity
  have hlim : Tendsto (fun R : ℝ => p * ((2 * R + β) / (2 * R)) ^ d) atTop (𝓝 p) := by
    have h1 : Tendsto (fun R : ℝ => 1 + β / 2 * R⁻¹) atTop (𝓝 (1 + β / 2 * 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul (β / 2))
    have h2 := (h1.pow d).const_mul p
    rw [mul_zero, add_zero, one_pow, mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    congr 2
    field_simp
  obtain ⟨R, hR1, hR2, hR⟩ := ((frequently_lt_dens hp2).and_eventually
    ((hlim.eventually_lt_const hp1).and (eventually_gt_atTop 0))).exists
  have hQ : (0 : ℝ) < (2 * R) ^ d := by positivity
  have hvol : p * (2 * R + β) ^ d < volume.real (S ∩ cube d R) := by
    rw [dens, volume_real_cube hR.le, lt_div_iff₀ hQ] at hR1
    refine lt_trans ?_ hR1
    rw [div_pow, mul_div_assoc', div_lt_iff₀ hQ] at hR2
    exact hR2
  have hfin : volume (S ∩ cube d R) ≠ ∞ :=
    ne_top_of_le_ne_top (volume_cube_ne_top R) (measure_mono Set.inter_subset_right)
  have h3 : ENNReal.ofReal (p * (2 * R + β) ^ d) < volume (S ∩ cube d R) := by
    rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin]
    exact hvol
  obtain ⟨C, hCS, hCc, hCv⟩ := (hSm.inter (measurableSet_cube R)).exists_lt_isCompact h3
  have hCR : C ⊆ cube d R := hCS.trans Set.inter_subset_right
  have hT0 : (0 : ℝ) < 2 * R + β := by positivity
  have hbβ : 2 * R + b < 2 * R + β := by linarith [le_max_left b 0]
  obtain ⟨δ, hδ, hroom⟩ := exists_room hCR hCc hB.isClosed (fun r hr => hb hr)
    (fun x hx y hy => hS x (hCS hx).1 y (hCS hy).1) hT0 hbβ
  refine ⟨2 * R + β, per (2 * R + β) C, δ, hT0, measurableSet_per hCc.measurableSet, ?_,
    fun x hx z => per_add hx z, hδ, hroom⟩
  refine lt_of_lt_of_le ?_ (le_upperDensity_per hCR hCc.measurableSet hR.le (by linarith))
  rw [lt_div_iff₀ (by positivity)]
  have h4 : volume C ≠ ∞ := hCc.measure_lt_top.ne
  exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) h4).mp hCv

/-- The avoiding density of a compact set of positive distances is positive. -/
theorem avoidDensity_pos {B : Set ℝ} (hB : IsCompact B) (hB0 : ∀ r ∈ B, 0 < r) :
    0 < avoidDensity d B := by
  obtain ⟨b, hb⟩ := hB.bddAbove
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ r ∈ B, c ≤ r := by
    rcases B.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨r, hr, hmin⟩ := hB.exists_isLeast hne
      exact ⟨r, hB0 r hr, fun s hs => hmin hs⟩
  let β : ℝ := max b 0 + 1
  have hβ : 0 < β := by positivity
  let ρ : ℝ := c / 4
  have hρ : 0 < ρ := by positivity
  let C : Set (Eu d) := Metric.closedBall 0 ρ
  have hCR : C ⊆ cube d ρ := fun x hx i => (PiLp.norm_apply_le x i).trans (by simpa [C] using hx)
  have hCB : Avoids B C := by
    intro x hx y hy hxy
    have h1 := hc _ hxy
    have h2 : dist x y ≤ ρ + ρ := (dist_triangle_right x y 0).trans (add_le_add hx hy)
    have h3 : ρ + ρ < c := by simp only [ρ]; linarith
    linarith
  have hT0 : (0 : ℝ) < 2 * ρ + β := by positivity
  have hbβ : 2 * ρ + b < 2 * ρ + β := by linarith [le_max_left b 0]
  obtain ⟨δ, hδ, hroom⟩ := exists_room hCR (isCompact_closedBall _ _) hB.isClosed
    (fun r hr => hb hr) hCB hT0 hbβ
  have hCm : MeasurableSet C := Metric.isClosed_closedBall.measurableSet
  have h1 : Avoids B (per (2 * ρ + β) C) := fun x hx y hy =>
    hroom x y x y hx hy (by simpa using hδ.le) (by simpa using hδ.le)
  refine lt_of_lt_of_le ?_ (le_avoidDensity (measurableSet_per hCm) h1)
  refine lt_of_lt_of_le ?_ (le_upperDensity_per hCR hCm hρ.le (by linarith))
  refine div_pos ?_ (by positivity)
  exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ hρ).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne

end BukhRate
