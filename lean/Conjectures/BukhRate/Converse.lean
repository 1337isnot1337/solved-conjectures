import Conjectures.BukhRate.Density

/-!
# The density identity

The supremum of the upper densities of measurable avoiding sets equals the infimum of the finite
density bounds.
-/

noncomputable section

open Filter Topology MeasureTheory

namespace BukhRate

variable {d : ℕ}

theorem Bound.nonneg {D : Set ℝ} {c : ℝ} (h : Bound d D c) : 0 ≤ c := by
  obtain ⟨n, q, hn, hq⟩ := h
  have h1 := hq ∅ (fun x hx => hx.elim)
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Set.mem_empty_iff_false, Set.ofPred_false, Set.ncard_empty, Nat.cast_zero] at h1
  by_contra hc
  nlinarith [not_le.mp hc]

/-- The trivial bound. -/
theorem bound_one (D : Set ℝ) : Bound d D 1 := by
  refine ⟨1, fun _ => 0, one_pos, fun S _ => ?_⟩
  have h1 : {i : Fin 1 | (0 : Eu d) ∈ S}.ncard ≤ 1 := by
    refine (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Nat.cast_one, mul_one]
  exact_mod_cast h1

theorem Bound.mono {D D' : Set ℝ} (hD : D ⊆ D') {c c' : ℝ} (hc : c ≤ c') (h : Bound d D c) :
    Bound d D' c' := by
  obtain ⟨n, q, hn, hq⟩ := h
  refine ⟨n, q, hn, fun S hS => (hq S fun x hx y hy hxy => hS x hx y hy (hD hxy)).trans ?_⟩
  gcongr

/-- If every translate of a finite family meets `S` in at most a proportion `c`, then this
bounds the volume of `S` in a cube. -/
theorem volume_le_of_count {n : ℕ} {q : Fin n → Eu d} (hn : 0 < n) {c ρ : ℝ}
    (hρ : ∀ i j, |q i j| ≤ ρ) {S : Set (Eu d)} (hSm : MeasurableSet S)
    (hS : ∀ x, ({i | x + q i ∈ S}.ncard : ℝ) ≤ c * n) (R : ℝ) :
    volume.real (S ∩ cube d R) ≤ c * volume.real (cube d (R + ρ)) := by
  classical
  let E : Fin n → Set (Eu d) := fun i => (fun x => x + q i) ⁻¹' (S ∩ cube d R)
  have hE (i : Fin n) : MeasurableSet (E i) :=
    (measurable_add_const (q i)) (hSm.inter (measurableSet_cube R))
  have hEQ (i : Fin n) : E i ⊆ cube d (R + ρ) := by
    intro x hx j
    have h1 : |x j + q i j| ≤ R := hx.2 j
    have h2 := hρ i j
    calc |x j| = |(x j + q i j) - q i j| := by congr 1; ring
      _ ≤ R + ρ := (abs_sub _ _).trans (add_le_add h1 h2)
  have hvol (i : Fin n) : volume.real (E i) = volume.real (S ∩ cube d R) := by
    rw [measureReal_def, measure_preimage_add_right, measureReal_def]
  have hQ := volume_cube_ne_top (d := d) (R + ρ)
  have hint (i : Fin n) : IntegrableOn ((E i).indicator fun _ => (1 : ℝ)) (cube d (R + ρ)) :=
    (integrableOn_const hQ).indicator (hE i)
  have h1 : ∑ i, volume.real (E i) = ∫ x in cube d (R + ρ), ∑ i, (E i).indicator (fun _ => (1 : ℝ)) x := by
    rw [integral_finsetSum _ fun i _ => hint i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_indicator (hE i), setIntegral_const, smul_eq_mul, mul_one,
      Set.inter_eq_self_of_subset_right (hEQ i)]
  have h2 : ∫ x in cube d (R + ρ), ∑ i, (E i).indicator (fun _ => (1 : ℝ)) x ≤
      ∫ _ in cube d (R + ρ), c * n := by
    refine integral_mono (integrable_finsetSum _ fun i _ => hint i) (integrableOn_const hQ)
      fun x => ?_
    refine le_trans ?_ (hS x)
    have h3 : ∑ i, (E i).indicator (fun _ => (1 : ℝ)) x =
        ((Finset.univ.filter fun i => x ∈ E i).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      exact Finset.sum_congr rfl fun i _ => by simp [Set.indicator_apply]
    rw [h3]
    have h4 : ((Finset.univ.filter fun i => x ∈ E i : Finset (Fin n)) : Set (Fin n)) ⊆
        {i | x + q i ∈ S} := fun i hi => (by simpa using hi : x ∈ E i).1
    have h5 := Set.ncard_le_ncard h4 (Set.toFinite _)
    rw [Set.ncard_coe_finset] at h5
    exact Nat.cast_le.mpr h5
  rw [← h1] at h2
  simp only [hvol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    setIntegral_const, smul_eq_mul] at h2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h6 : (n : ℝ) * volume.real (S ∩ cube d R) ≤ n * (c * volume.real (cube d (R + ρ))) := by
    linarith
  exact le_of_mul_le_mul_left h6 hn'

/-- If every translate of a finite family meets `S` in at most a proportion `c`, then the upper
density of `S` is at most `c`. -/
theorem upperDensity_le_of_count {n : ℕ} {q : Fin n → Eu d} (hn : 0 < n) {c : ℝ}
    {S : Set (Eu d)} (hSm : MeasurableSet S) (hS : ∀ x, ({i | x + q i ∈ S}.ncard : ℝ) ≤ c * n) :
    upperDensity S ≤ c := by
  let ρ : ℝ := ∑ i, ‖q i‖
  have hρ (i : Fin n) (j : Fin d) : |q i j| ≤ ρ := by
    have h1 : ‖q i j‖ ≤ ‖q i‖ := PiLp.norm_apply_le (q i) j
    exact h1.trans (Finset.single_le_sum (f := fun i => ‖q i‖) (fun i _ => norm_nonneg _)
      (Finset.mem_univ i))
  have hρ0 : 0 ≤ ρ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hlim : Tendsto (fun R : ℝ => c * ((R + ρ) / R) ^ d) atTop (𝓝 c) := by
    have h1 : Tendsto (fun R : ℝ => 1 + ρ * R⁻¹) atTop (𝓝 (1 + ρ * 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul ρ)
    have h2 := (h1.pow d).const_mul c
    rw [mul_zero, add_zero, one_pow, mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    congr 2
    field_simp
  refine le_of_forall_gt_imp_ge_of_dense fun c' hc' => BukhRate.upperDensity_le ?_
  filter_upwards [hlim.eventually_le_const hc', eventually_gt_atTop 0] with R h1 hR
  refine le_trans ?_ h1
  have h2 := volume_le_of_count hn hρ hSm hS R
  rw [volume_real_cube (by linarith)] at h2
  rw [dens, volume_real_cube hR.le, div_le_iff₀ (by positivity)]
  refine h2.trans_eq ?_
  rw [mul_assoc, ← mul_pow]
  congr 2
  field_simp

/-- **The easy inequality.** A finite bound applies to the upper density of every measurable
avoiding set. -/
theorem Bound.upperDensity_le {D : Set ℝ} {c : ℝ} (h : Bound d D c) {S : Set (Eu d)}
    (hSm : MeasurableSet S) (hS : Avoids D S) : upperDensity S ≤ c := by
  obtain ⟨n, q, hn, hq⟩ := h
  exact upperDensity_le_of_count hn hSm fun x => hq {y | x + y ∈ S} fun y hy z hz hyz =>
    hS _ hy _ hz (by rwa [dist_add_left])

/-- The supremum of the upper densities of measurable sets avoiding the distances `D`. -/
def avoidDensity (d : ℕ) (D : Set ℝ) : ℝ :=
  sSup {a | ∃ S : Set (Eu d), MeasurableSet S ∧ Avoids D S ∧ upperDensity S = a}

theorem bddAbove_avoid (D : Set ℝ) :
    BddAbove {a | ∃ S : Set (Eu d), MeasurableSet S ∧ Avoids D S ∧ upperDensity S = a} :=
  ⟨1, by rintro _ ⟨S, _, _, rfl⟩; exact upperDensity_le_one S⟩

theorem le_avoidDensity {D : Set ℝ} {S : Set (Eu d)} (hSm : MeasurableSet S) (hS : Avoids D S) :
    upperDensity S ≤ avoidDensity d D := le_csSup (bddAbove_avoid D) ⟨S, hSm, hS, rfl⟩

theorem nonempty_avoid (D : Set ℝ) :
    {a | ∃ S : Set (Eu d), MeasurableSet S ∧ Avoids D S ∧ upperDensity S = a}.Nonempty :=
  ⟨_, ∅, .empty, fun _ hx => hx.elim, rfl⟩

theorem Bound.avoidDensity_le {D : Set ℝ} {c : ℝ} (h : Bound d D c) : avoidDensity d D ≤ c :=
  csSup_le (nonempty_avoid D) (by rintro _ ⟨S, hSm, hS, rfl⟩; exact h.upperDensity_le hSm hS)

theorem exists_lt_upperDensity {D : Set ℝ} {c : ℝ} (h : c < avoidDensity d D) :
    ∃ S : Set (Eu d), MeasurableSet S ∧ Avoids D S ∧ c < upperDensity S := by
  obtain ⟨_, ⟨S, hSm, hS, rfl⟩, hc⟩ := exists_lt_of_lt_csSup (nonempty_avoid D) h
  exact ⟨S, hSm, hS, hc⟩

/-- Every number above the avoiding density is a finite bound. -/
theorem bound_of_lt (hd : 2 ≤ d) {D : Set ℝ} (hD : ∀ r ∈ D, 0 < r) {c : ℝ}
    (h : avoidDensity d D < c) : Bound d D c := by
  rcases bound_or_exists hd D hD c with h1 | ⟨S, hSm, hS, hc⟩
  · exact h1
  · exact absurd (hc.trans (le_avoidDensity hSm hS)) (not_le.mpr h)

/-- **The density identity.** For every set of positive distances the supremum of the upper
densities of measurable avoiding sets is the infimum of the finite bounds. -/
theorem avoidDensity_eq_sInf (hd : 2 ≤ d) {D : Set ℝ} (hD : ∀ r ∈ D, 0 < r) :
    avoidDensity d D = sInf {c | Bound d D c} := by
  have hbdd : BddBelow {c | Bound d D c} := ⟨0, fun c hc => Bound.nonneg hc⟩
  refine le_antisymm (le_csInf ⟨avoidDensity d D + 1, bound_of_lt hd hD (by linarith)⟩
    fun c hc => hc.avoidDensity_le) ?_
  exact le_of_forall_gt_imp_ge_of_dense fun c hc => csInf_le hbdd (bound_of_lt hd hD hc)

/-- The avoiding density is at most one half as soon as one positive distance is forbidden. -/
theorem avoidDensity_le_half (hd : 2 ≤ d) {D : Set ℝ} {r : ℝ} (hr : r ∈ D) (hr0 : 0 < r) :
    avoidDensity d D ≤ 1 / 2 := by
  let v : Eu d := EuclideanSpace.single ⟨0, by omega⟩ r
  refine Bound.avoidDensity_le ⟨2, ![0, v], by norm_num, fun S hS => ?_⟩
  have h1 : ¬ ((0 : Eu d) ∈ S ∧ v ∈ S) := fun h => hS _ h.1 _ h.2 (by
    rw [dist_zero_left, PiLp.norm_single, Real.norm_of_nonneg hr0.le]
    exact hr)
  have h0 : ∀ i j : Fin 2, (![0, v] : Fin 2 → Eu d) i ∈ S → (![0, v] : Fin 2 → Eu d) j ∈ S →
      i = j :=
    Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun _ _ => rfl, fun h h' => absurd ⟨h, h'⟩ h1⟩,
      Fin.forall_fin_two.mpr ⟨fun h h' => absurd ⟨h', h⟩ h1, fun _ _ => rfl⟩⟩
  have h2 : {i | (![0, v] : Fin 2 → Eu d) i ∈ S}.ncard ≤ 1 :=
    (Set.ncard_le_one (Set.toFinite _)).mpr fun i hi j hj => h0 i j hi hj
  have h3 : ({i | (![0, v] : Fin 2 → Eu d) i ∈ S}.ncard : ℝ) ≤ 1 := by exact_mod_cast h2
  rw [show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num]
  exact h3

end BukhRate
