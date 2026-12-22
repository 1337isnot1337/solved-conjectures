import Conjectures.BukhRate.Decay

/-!
# Decoupling of two sets of distances at different scales

Finite density bounds `a` for the distances `D` and `b` for the distances `B` give the bound
`a b + ε` for `D ∪ t B` when `t` is large. This is the analogue of Bukh's density theorem for the
finite bounds.
-/

noncomputable section

open Filter Topology MeasureTheory

namespace BukhRate

variable {d : ℕ}

theorem integral_threshold {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    ∫ s, (Set.Iio y).indicator (fun _ => (1 : ℝ)) s ∂arc = y := by
  rw [integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one, arc,
    measureReal_restrict_apply measurableSet_Iio]
  have : Set.Iio y ∩ Set.Ioo 0 1 = Set.Ioo 0 y := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
    constructor
    · exact fun h => ⟨h.2.1, h.1⟩
    · exact fun h => ⟨h.2, h.1, h.2.trans_le h1⟩
  rw [this, Real.volume_real_Ioo_of_le h0, sub_zero]

/-- A bound for sets without bad pairs extends to weights, up to the bad pairs. -/
theorem sum_le_of_avoid {n : ℕ} (J : Finset (Fin n × Fin n)) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ S : Finset (Fin n), (∀ x ∈ J, ¬ (x.1 ∈ S ∧ x.2 ∈ S)) → (S.card : ℝ) ≤ c)
    (y : Fin n → ℝ) (h0 : ∀ j, 0 ≤ y j) (h1 : ∀ j, y j ≤ 1) :
    ∑ j, y j ≤ c + n * ∑ x ∈ J, min (y x.1) (y x.2) := by
  classical
  have hint (z : ℝ) : Integrable (fun s => (Set.Iio z).indicator (fun _ => (1 : ℝ)) s) arc :=
    (integrable_const _).indicator measurableSet_Iio
  have hpt (s : ℝ) : ∑ j, (Set.Iio (y j)).indicator (fun _ => (1 : ℝ)) s ≤
      c + n * ∑ x ∈ J, (Set.Iio (min (y x.1) (y x.2))).indicator (fun _ => (1 : ℝ)) s := by
    have h2 : ∑ j, (Set.Iio (y j)).indicator (fun _ => (1 : ℝ)) s =
        ((Finset.univ.filter fun j => s < y j).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Set.indicator_apply]
    have hnn (x : Fin n × Fin n) :
        0 ≤ (Set.Iio (min (y x.1) (y x.2))).indicator (fun _ => (1 : ℝ)) s :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    rw [h2]
    by_cases hS : ∀ x ∈ J, ¬ (x.1 ∈ Finset.univ.filter (fun j => s < y j) ∧
        x.2 ∈ Finset.univ.filter fun j => s < y j)
    · refine (h _ hS).trans (le_add_of_nonneg_right ?_)
      exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun x _ => hnn x)
    · push Not at hS
      obtain ⟨x, hx, h3, h4⟩ := hS
      have h5 : (1 : ℝ) ≤ ∑ x ∈ J, (Set.Iio (min (y x.1) (y x.2))).indicator (fun _ => (1 : ℝ)) s := by
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun x _ => hnn x) hx)
        rw [Set.indicator_of_mem]
        exact lt_min (Finset.mem_filter.mp h3).2 (Finset.mem_filter.mp h4).2
      have h6 : ((Finset.univ.filter fun j => s < y j).card : ℝ) ≤ n := by
        have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) fun j => s < y j
        rw [Finset.card_univ, Fintype.card_fin] at this
        exact_mod_cast this
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h7 := integral_mono (μ := arc) (integrable_finsetSum _ fun j _ => hint (y j))
    ((integrable_const c).add ((integrable_finsetSum J fun x _ => hint _).const_mul (n : ℝ))) hpt
  have h8 : ∫ s, ∑ j, (Set.Iio (y j)).indicator (fun _ => (1 : ℝ)) s ∂arc = ∑ j, y j := by
    rw [integral_finsetSum _ fun j _ => hint _]
    exact Finset.sum_congr rfl fun j _ => integral_threshold (h0 j) (h1 j)
  have h9 : ∫ s, (c + n * ∑ x ∈ J, (Set.Iio (min (y x.1) (y x.2))).indicator (fun _ => (1 : ℝ)) s) ∂arc
      = c + n * ∑ x ∈ J, min (y x.1) (y x.2) := by
    rw [integral_add (integrable_const c)
      ((integrable_finsetSum J fun x _ => hint _).const_mul (n : ℝ)), integral_const_mul,
      integral_finsetSum _ fun x _ => hint _]
    congr 1
    · simp
    · congr 1
      exact Finset.sum_congr rfl fun x _ =>
        integral_threshold (le_min (h0 _) (h0 _)) ((min_le_left _ _).trans (h1 _))
  rw [← h8, ← h9]
  exact h7

/-- Weights on a finite family without two positive weights at a forbidden distance. -/
theorem sum_le_of_bound {m : ℕ} {q : Fin m → Eu d} {D : Set ℝ} {c : ℝ}
    (hq : ∀ S : Set (Eu d), Avoids D S → ({i | q i ∈ S}.ncard : ℝ) ≤ c) (x : Fin m → ℝ)
    (h1 : ∀ i, x i ≤ 1)
    (hx : ∀ i i', dist (q i) (q i') ∈ D → x i * x i' = 0) : ∑ i, x i ≤ c := by
  classical
  have hav : Avoids D (q '' {i | 0 < x i}) := by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨i', hi', rfl⟩ hD
    exact (mul_pos hi hi').ne' (hx i i' hD)
  refine le_trans ?_ (hq _ hav)
  have h2 : ∑ i, x i ≤ ∑ i, if 0 < x i then (1 : ℝ) else 0 := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · exact h1 i
    · exact not_lt.mp h
  refine h2.trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h3 : ((Finset.univ.filter fun i => 0 < x i : Finset (Fin m)) : Set (Fin m)) ⊆
      {i | q i ∈ q '' {i | 0 < x i}} := fun i hi => ⟨i, by simpa using hi, rfl⟩
  have h4 := Set.ncard_le_ncard h3 (Set.toFinite _)
  rw [Set.ncard_coe_finset] at h4
  exact_mod_cast h4

/-- The law of a random isometry applied to a nonzero vector. -/
theorem exists_spherical (d : ℕ) : ∃ (G : Type) (_ : MeasurableSpace G) (γ : Measure G)
    (A : G → Eu d ≃ₗᵢ[ℝ] Eu d), IsProbabilityMeasure γ ∧ (∀ x, Measurable fun g => A g x) ∧
      ∀ z : Eu d, z ≠ 0 → IsSpherical (γ.map fun g => A g z) ‖z‖ := by
  obtain ⟨G, _, γ, A, hγ, hA, hR⟩ := exists_random_isometry d
  refine ⟨G, inferInstance, γ, A, hγ, hA, fun z hz => ⟨⟨?_⟩, fun R => ⟨R.continuous.measurable, ?_⟩,
    norm_pos_iff.mpr hz, ?_⟩⟩
  · rw [Measure.map_apply (hA z) .univ, Set.preimage_univ, measure_univ]
  · obtain ⟨g, hg, hgA⟩ := hR R
    rw [Measure.map_map R.continuous.measurable (hA z)]
    have h : (R : Eu d → Eu d) ∘ (fun g => A g z) = (fun g => A g z) ∘ g :=
      funext fun x => (hgA x z).symm
    rw [h, ← Measure.map_map (hA z) hg.measurable, hg.map_eq]
  · rw [ae_map_iff (hA z).aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)]
    exact .of_forall fun g => (A g).norm_map z

theorem min_le_add_div {x y κ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hκ : 0 < κ) :
    min x y ≤ κ + x * y / κ := by
  have h1 : 0 ≤ x * y / κ := by positivity
  rcases le_total (min x y) κ with h | h
  · linarith
  · have hx' : κ ≤ x := h.trans (min_le_left _ _)
    have h2 : y ≤ x * y / κ := by
      rw [le_div_iff₀ hκ]
      nlinarith
    linarith [min_le_right x y]

/-- The density bound is positive for a set of positive distances. -/
theorem Bound.pos {D : Set ℝ} (hD : ∀ r ∈ D, 0 < r) {c : ℝ} (h : Bound d D c) : 0 < c := by
  obtain ⟨n, q, hn, hq⟩ := h
  have h1 := hq {q ⟨0, hn⟩} (by
    rintro x rfl y rfl hxy
    rw [dist_self] at hxy
    exact (hD 0 hxy).ne rfl)
  have h2 : (1 : ℝ) ≤ ({i | q i ∈ ({q ⟨0, hn⟩} : Set (Eu d))}.ncard : ℝ) := by
    have h4 : ({i | q i ∈ ({q ⟨0, hn⟩} : Set (Eu d))}).Nonempty := ⟨⟨0, hn⟩, rfl⟩
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr h4
  have h3 : (0 : ℝ) < n := by exact_mod_cast hn
  by_contra hc
  nlinarith [not_lt.mp hc]

/-- The analytic core of decoupling: one placement of the two families bounds the mean. -/
theorem mean_le_of_placement {D B : Set ℝ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {q : Fin m → Eu d} {p : Fin n → Eu d} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hq : ∀ S : Set (Eu d), Avoids D S → ({i | q i ∈ S}.ncard : ℝ) ≤ a * m)
    (hp : ∀ S : Set (Eu d), Avoids B S → ({i | p i ∈ S}.ncard : ℝ) ≤ b * n)
    (J : Finset (Fin n × Fin n)) (hJ : ∀ x, x ∈ J ↔ dist (p x.1) (p x.2) ∈ B)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {X : Eu d → Ω → ℝ} {φ : Eu d → ℝ} {s : ℝ}
    (hX : IsField ν X φ s) (hφ : ∀ z : Eu d, ‖z‖ ∈ D → φ z = 0) (R : Eu d ≃ₗᵢ[ℝ] Eu d) (t : ℝ)
    (κ : ℝ) (hκ : 0 < κ) :
    s ≤ a * b + a * J.card * κ + (∑ x ∈ J, ∑ i : Fin m × Fin m,
      φ (t • R (p x.2 - p x.1) + (q i.2 - q i.1))) / (κ * a * m ^ 2) := by
  classical
  have := hX.prob
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let pt : Fin n → Fin m → Eu d := fun j i => t • R (p j) + q i
  let Y : Fin n → Ω → ℝ := fun j ω => (a * m)⁻¹ * ∑ i, X (pt j i) ω
  have hint1 (x : Eu d) : Integrable (fun ω => X x ω) ν :=
    integrable_of_abs_le ν (hX.measurable_at x) 1 (hX.abs_field_le x)
  have hYint (j : Fin n) : Integrable (Y j) ν :=
    (integrable_finsetSum _ fun i _ => hint1 _).const_mul _
  have hYY (j j' : Fin n) : (fun ω => Y j ω * Y j' ω) = fun ω => ((a * m)⁻¹ * (a * m)⁻¹) *
      ∑ i : Fin m × Fin m, X (pt j i.1) ω * X (pt j' i.2) ω := by
    funext ω
    simp only [Y]
    rw [mul_mul_mul_comm, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  have hYYint (j j' : Fin n) : Integrable (fun ω => Y j ω * Y j' ω) ν := by
    rw [hYY]
    exact (integrable_finsetSum _ fun i _ => hX.integrable_mul _ _).const_mul _
  have hgood : ∀ᵐ ω ∂ν, ∀ (j : Fin n) (i i' : Fin m), dist (q i) (q i') ∈ D →
      X (pt j i) ω * X (pt j i') ω = 0 := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => ae_all_iff.mpr fun i' => ?_
    by_cases h : dist (q i) (q i') ∈ D
    · have h1 := hX.cov (pt j i) (pt j i')
      rw [add_sub_add_left_eq_sub, hφ _ (by rwa [← dist_eq_norm, dist_comm]),
        integral_eq_zero_iff_of_nonneg (fun ω => mul_nonneg (hX.nonneg _ _) (hX.nonneg _ _))
          (hX.integrable_mul _ _)] at h1
      filter_upwards [h1] with ω hω _ using hω
    · exact .of_forall fun ω h1 => absurd h1 h
  have hpt : ∀ᵐ ω ∂ν, ∑ j, Y j ω ≤ b * n + n * ∑ x ∈ J, (κ + Y x.1 ω * Y x.2 ω / κ) := by
    filter_upwards [hgood] with ω hω
    have h0 (j : Fin n) : 0 ≤ Y j ω :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hX.nonneg _ _)
    have h1 (j : Fin n) : Y j ω ≤ 1 := by
      have h2 := sum_le_of_bound hq (fun i => X (pt j i) ω)
        (fun i => hX.le_one _ _) (hω j)
      change (a * m)⁻¹ * _ ≤ 1
      rw [inv_mul_le_iff₀ (by positivity), mul_one]
      exact h2
    refine (sum_le_of_avoid J (b * n) (by positivity) (fun S hS => ?_) (fun j => Y j ω) h0 h1).trans ?_
    · have hav : Avoids B (p '' S) := by
        rintro _ ⟨j, hj, rfl⟩ _ ⟨j', hj', rfl⟩ hB
        exact hS (j, j') ((hJ _).mpr hB) ⟨hj, hj'⟩
      refine le_trans ?_ (hp _ hav)
      have h3 : (S : Set (Fin n)) ⊆ {i | p i ∈ p '' S} := fun i hi => ⟨i, hi, rfl⟩
      have h4 := Set.ncard_le_ncard h3 (Set.toFinite _)
      rw [Set.ncard_coe_finset] at h4
      exact_mod_cast h4
    · gcongr with x _
      exact min_le_add_div (h0 _) (h0 _) hκ
  have hterm (x : Fin n × Fin n) : Integrable (fun ω => κ + Y x.1 ω * Y x.2 ω / κ) ν :=
    (integrable_const κ).add ((hYYint _ _).div_const κ)
  have h5 := integral_mono_ae (integrable_finsetSum _ fun j _ => hYint j)
    ((integrable_const (b * n)).add
      ((integrable_finsetSum J fun x _ => hterm x).const_mul (n : ℝ))) hpt
  have h6 : ∫ ω, ∑ j, Y j ω ∂ν = n * (s / a) := by
    rw [integral_finsetSum _ fun j _ => hYint j]
    have h7 (j : Fin n) : ∫ ω, Y j ω ∂ν = s / a := by
      simp only [Y]
      rw [integral_const_mul, integral_finsetSum _ fun i _ => hint1 _]
      simp only [hX.mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    simp only [h7, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcross (x : Fin n × Fin n) : ∫ ω, Y x.1 ω * Y x.2 ω ∂ν = ((a * m)⁻¹ * (a * m)⁻¹) *
      ∑ i : Fin m × Fin m, φ (t • R (p x.2 - p x.1) + (q i.2 - q i.1)) := by
    rw [hYY, integral_const_mul, integral_finsetSum _ fun i _ => hX.integrable_mul _ _]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hX.cov]
    congr 1
    simp only [pt, map_sub, smul_sub]
    abel
  have h8 : ∫ ω, (b * n + n * ∑ x ∈ J, (κ + Y x.1 ω * Y x.2 ω / κ)) ∂ν =
      b * n + n * (J.card * κ + ((a * m)⁻¹ * (a * m)⁻¹) * (∑ x ∈ J, ∑ i : Fin m × Fin m,
        φ (t • R (p x.2 - p x.1) + (q i.2 - q i.1))) / κ) := by
    rw [integral_add (integrable_const _)
      ((integrable_finsetSum J fun x _ => hterm x).const_mul (n : ℝ)), integral_const_mul (n : ℝ),
      integral_finsetSum _ fun x _ => hterm x]
    have h9 (x : Fin n × Fin n) : ∫ ω, (κ + Y x.1 ω * Y x.2 ω / κ) ∂ν = κ +
        ((a * m)⁻¹ * (a * m)⁻¹) * (∑ i : Fin m × Fin m,
          φ (t • R (p x.2 - p x.1) + (q i.2 - q i.1))) / κ := by
      rw [integral_add (integrable_const κ) ((hYYint _ _).div_const κ), integral_div, hcross]
      simp
    simp only [h9]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
    simp
  rw [h6] at h5
  have h10 := h5.trans_eq h8
  set W := ∑ x ∈ J, ∑ i : Fin m × Fin m, φ (t • R (p x.2 - p x.1) + (q i.2 - q i.1))
  have h11 : s / a ≤ b + (J.card * κ + ((a * m)⁻¹ * (a * m)⁻¹) * W / κ) := by
    have h12 : n * (s / a) ≤ n * (b + (J.card * κ + ((a * m)⁻¹ * (a * m)⁻¹) * W / κ)) := by
      linarith
    exact le_of_mul_le_mul_left h12 hn'
  rw [div_le_iff₀ ha] at h11
  refine h11.trans_eq ?_
  field_simp
  ring

/-- **Decoupling.** Finite bounds `a` for `D` and `b` for `B` give the bound `a b + ε` for
`D ∪ t B`, for all large `t`. -/
theorem decouple (hd : 2 ≤ d) {D B : Set ℝ} (hD : ∀ r ∈ D, 0 < r) (hB : ∀ r ∈ B, 0 < r) {a b : ℝ}
    (ha : Bound d D a) (hb : Bound d B b) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ≥ T, Bound d (D ∪ (fun r => t * r) '' B) (a * b + ε) := by
  classical
  have ha0 := ha.pos hD
  have hb0 := hb.pos hB
  obtain ⟨m, q, hm, hq⟩ := ha
  obtain ⟨n, p, hn, hp⟩ := hb
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨G, _, γ, A, hγ, hA, hS⟩ := exists_spherical d
  let J : Finset (Fin n × Fin n) := Finset.univ.filter fun x => dist (p x.1) (p x.2) ∈ B
  have hJ (x : Fin n × Fin n) : x ∈ J ↔ dist (p x.1) (p x.2) ∈ B := by simp [J]
  let I := J ×ˢ (Finset.univ : Finset (Fin m × Fin m))
  let κ : ℝ := ε / (4 * a * (J.card + 1))
  have hκ : 0 < κ := by positivity
  let η : ℝ := κ * a * m ^ 2 * ε / (4 * (I.card + 1))
  have hη : 0 < η := by positivity
  have hdist (x : Fin n × Fin n) : dist (p x.1) (p x.2) = ‖p x.2 - p x.1‖ := by
    rw [dist_comm, dist_eq_norm]
  have hT : ∀ x : (Fin n × Fin n) × (Fin m × Fin m), ∃ T : ℝ, 0 < T ∧ (x ∈ I → ∀ t ≥ T,
      ∀ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (X : Eu d → Ω → ℝ) (φ : Eu d → ℝ) (s : ℝ),
        IsField ν X φ s → (∀ z : Eu d, ‖z‖ = t * ‖p x.1.2 - p x.1.1‖ → φ z = 0) →
          ∫ g, φ (t • A g (p x.1.2 - p x.1.1) + (q x.2.2 - q x.2.1)) ∂γ ≤ η) := by
    intro x
    by_cases hx : x ∈ I
    · have hxB := (hJ x.1).mp (Finset.mem_product.mp hx).1
      have hz : p x.1.2 - p x.1.1 ≠ 0 := by
        intro h
        rw [hdist, h, norm_zero] at hxB
        exact (hB 0 hxB).ne rfl
      obtain ⟨T, hT, h⟩ := (hS _ hz).decay hd (q x.2.2 - q x.2.1) η hη
      refine ⟨T, hT, fun _ t ht Ω _ ν X φ s hX h0 => ?_⟩
      have h1 := h t ht Ω _ ν X φ s hX h0
      have h2 : Continuous fun y : Eu d => φ (t • y + (q x.2.2 - q x.2.1)) :=
        hX.cont.comp (by fun_prop)
      rwa [integral_map (hA _).aemeasurable h2.aestronglyMeasurable] at h1
    · exact ⟨1, one_pos, fun h => absurd h hx⟩
  choose T hT0 hT using hT
  refine ⟨1 + ∑ x, T x, add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun x _ => (hT0 x).le),
    fun t ht => ?_⟩
  have htT (x) : T x ≤ t := by
    have h1 := Finset.single_le_sum (fun x _ => (hT0 x).le) (Finset.mem_univ x)
    linarith
  have ht0 : 0 < t := by
    have h1 := Finset.sum_nonneg fun (x : (Fin n × Fin n) × (Fin m × Fin m)) (_ : x ∈ Finset.univ) =>
      (hT0 x).le
    linarith
  by_contra hcon
  have hpos : ∀ r ∈ D ∪ (fun r => t * r) '' B, 0 < r := by
    rintro r (hr | ⟨r, hr, rfl⟩)
    · exact hD r hr
    · exact mul_pos ht0 (hB r hr)
  obtain ⟨Ω, _, ν, X, φ, s, hX, hs, hφ⟩ := exists_field_of_not_bound hd _ hpos _ hcon
  let F : (Fin n × Fin n) × (Fin m × Fin m) → G → ℝ := fun x g =>
    φ (t • A g (p x.1.2 - p x.1.1) + (q x.2.2 - q x.2.1))
  have hFint (x) : Integrable (F x) γ := by
    have h1 : Continuous fun y : Eu d => φ (t • y + (q x.2.2 - q x.2.1)) := hX.cont.comp (by fun_prop)
    exact integrable_of_abs_le γ (h1.measurable.comp (hA _)) 1 fun g => hX.abs_le_one _
  have hF (x) (hx : x ∈ I) : ∫ g, F x g ∂γ ≤ η := by
    refine hT x hx t (htT x) Ω _ ν X φ s hX fun z hz => hφ z (Or.inr ⟨_, ?_, hz.symm⟩)
    rw [← hdist]
    exact (hJ x.1).mp (Finset.mem_product.mp hx).1
  obtain ⟨g, hg⟩ := exists_le_integral (integrable_finsetSum I fun x _ => hFint x)
  rw [integral_finsetSum _ fun x _ => hFint x] at hg
  have hsum : ∑ x ∈ I, F x g ≤ I.card * η := by
    refine hg.trans ((Finset.sum_le_sum hF).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have hmain := mean_le_of_placement hm hn ha0 hb0.le hq hp J hJ hX
    (fun z hz => hφ z (Or.inl hz)) (A g) t κ hκ
  have h1 : ∑ x ∈ J, ∑ i : Fin m × Fin m, φ (t • A g (p x.2 - p x.1) + (q i.2 - q i.1)) =
      ∑ x ∈ I, F x g := by
    rw [Finset.sum_product]
  rw [h1] at hmain
  have h2 : a * J.card * κ ≤ ε / 4 := by
    have h3 : a * J.card * κ = ε / 4 * (J.card / (J.card + 1)) := by
      simp only [κ]
      field_simp
    rw [h3]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]
    linarith
  have h4 : (∑ x ∈ I, F x g) / (κ * a * m ^ 2) ≤ ε / 4 := by
    rw [div_le_iff₀ (by positivity)]
    refine hsum.trans ?_
    have h5 : I.card * η = ε / 4 * (κ * a * m ^ 2) * (I.card / (I.card + 1)) := by
      simp only [η]
      field_simp
    rw [h5]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]
    linarith
  linarith

end BukhRate
