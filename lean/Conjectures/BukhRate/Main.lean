import Conjectures.BukhRate.Cover
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The exact exponential rate for forbidden distances
-/

noncomputable section

open Filter Topology MeasureTheory BukhIndependentDistances

namespace BukhRate

variable {d : ℕ}

/-- The greatest chromatic number obtained by forbidding a union of `k` positive dilates of `B`. -/
def maxChromatic (d : ℕ) (B : Set ℝ) (k : ℕ) : ℕ∞ :=
  ⨆ (t : Fin k → ℝ) (_ : ∀ i, 0 < t i), (distGraph d (dilates B t)).chromaticNumber

/-- The same maximum over dilation factors which are algebraically independent over `ℚ`. -/
def maxChromaticIndep (d : ℕ) (B : Set ℝ) (k : ℕ) : ℕ∞ :=
  ⨆ (t : Fin k → ℝ) (_ : (∀ i, 0 < t i) ∧ AlgebraicIndependent ℚ t),
    (distGraph d (dilates B t)).chromaticNumber

theorem maxChromaticIndep_le (B : Set ℝ) (k : ℕ) :
    maxChromaticIndep d B k ≤ maxChromatic d B k :=
  iSup_le fun t => iSup_le fun ht => le_iSup₂_of_le t ht.1 le_rfl

theorem maxChromatic_le {B : Set ℝ} {k N : ℕ}
    (h : ∀ t : Fin k → ℝ, (∀ i, 0 < t i) → (distGraph d (dilates B t)).Colorable N) :
    maxChromatic d B k ≤ N :=
  iSup_le fun t => iSup_le fun ht => (h t ht).chromaticNumber_le

/-- An explicit number of translates suffices. -/
theorem cover_count {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {s : ℕ} (hs : 0 < s) (k : ℕ) :
    (1 - p ^ k) ^ ⌈(p ^ k)⁻¹ * (1 + k * Real.log s)⌉₊ * (s : ℝ) ^ k < 1 := by
  set P := p ^ k with hP
  have hP0 : 0 < P := pow_pos hp0 k
  have hP1 : P ≤ 1 := pow_le_one₀ hp0.le hp1
  set N := ⌈P⁻¹ * (1 + k * Real.log s)⌉₊
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have h1 : 1 + k * Real.log s ≤ N * P := by
    have h2 := Nat.le_ceil (P⁻¹ * (1 + k * Real.log s))
    rwa [inv_mul_le_iff₀ hP0, mul_comm P] at h2
  have h3 : (1 - P) ^ N ≤ Real.exp (-(N * P)) := by
    have h4 : 1 - P ≤ Real.exp (-P) := by linarith [Real.add_one_le_exp (-P)]
    calc (1 - P) ^ N ≤ Real.exp (-P) ^ N := pow_le_pow_left₀ (by linarith) h4 N
      _ = Real.exp (-(N * P)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h5 : (s : ℝ) ^ k = Real.exp (k * Real.log s) := by
    rw [Real.exp_nat_mul, Real.exp_log hs']
  calc (1 - P) ^ N * (s : ℝ) ^ k ≤ Real.exp (-(N * P)) * Real.exp (k * Real.log s) := by
        rw [h5]
        gcongr
    _ = Real.exp (-(N * P) + k * Real.log s) := (Real.exp_add _ _).symm
    _ < 1 := by
        rw [Real.exp_lt_one_iff]
        linarith

/-- Below the avoiding density the maximum has the explicit upper bound of the covering argument. -/
theorem exists_maxChromatic_le {B : Set ℝ} (hB : IsCompact B) {p : ℝ} (hp0 : 0 < p)
    (hp : p < avoidDensity d B) : ∃ s : ℕ, 0 < s ∧ ∀ k : ℕ,
      maxChromatic d B k ≤ (⌈(p ^ k)⁻¹ * (1 + k * Real.log s)⌉₊ : ℕ) := by
  obtain ⟨s, hs, h⟩ := exists_colorable hB hp0.le hp
  have hp1 : p ≤ 1 := by
    obtain ⟨S, _, _, h1⟩ := exists_lt_upperDensity hp
    exact h1.le.trans (upperDensity_le_one S)
  exact ⟨s, hs, fun k => maxChromatic_le fun t ht => h k t ht _ (cover_count hp0 hp1 hs k)⟩

theorem maxChromatic_lt_top {B : Set ℝ} (hB : IsCompact B) (hB0 : ∀ r ∈ B, 0 < r) (k : ℕ) :
    maxChromatic d B k < ⊤ := by
  have hm := avoidDensity_pos (d := d) hB hB0
  obtain ⟨s, _, h⟩ := exists_maxChromatic_le hB (half_pos hm) (half_lt_self hm)
  exact (h k).trans_lt (ENat.natCast_lt_top _)

/-- The greatest chromatic number is attained. -/
theorem exists_eq_maxChromatic {B : Set ℝ} (hB : IsCompact B) (hB0 : ∀ r ∈ B, 0 < r) (k : ℕ) :
    ∃ t : Fin k → ℝ, (∀ i, 0 < t i) ∧
      (distGraph d (dilates B t)).chromaticNumber = maxChromatic d B k := by
  have h := maxChromatic_lt_top (d := d) hB hB0 k
  rw [maxChromatic, iSup_subtype'] at h ⊢
  have : Nonempty {t : Fin k → ℝ // ∀ i, 0 < t i} := ⟨⟨fun _ => 1, fun _ => one_pos⟩⟩
  obtain ⟨t, ht⟩ := ENat.exists_eq_iSup_of_lt_top h
  exact ⟨t, t.2, ht⟩

theorem exists_eq_maxChromaticIndep {B : Set ℝ} (hB : IsCompact B) (hB0 : ∀ r ∈ B, 0 < r) (k : ℕ) :
    ∃ t : Fin k → ℝ, (∀ i, 0 < t i) ∧ AlgebraicIndependent ℚ t ∧
      (distGraph d (dilates B t)).chromaticNumber = maxChromaticIndep d B k := by
  have h := (maxChromaticIndep_le (d := d) B k).trans_lt (maxChromatic_lt_top hB hB0 k)
  rw [maxChromaticIndep, iSup_subtype'] at h ⊢
  have : Nonempty {t : Fin k → ℝ // (∀ i, 0 < t i) ∧ AlgebraicIndependent ℚ t} := by
    obtain ⟨x, hx, hxI⟩ := exists_algIndep (ι := Fin k) (fun _ => 0) (fun _ => 1) fun _ => one_pos
    exact ⟨⟨x, fun i => (hxI i).1, hx⟩⟩
  obtain ⟨t, ht⟩ := ENat.exists_eq_iSup_of_lt_top h
  exact ⟨t, t.2.1, t.2.2, ht⟩

theorem lower_bound (hd : 2 ≤ d) {B : Set ℝ} (hB : IsCompact B) (hB0 : ∀ r ∈ B, 0 < r) (k : ℕ) :
    (avoidDensity d B)⁻¹ ^ k ≤ ((maxChromaticIndep d B k).toNat : ℝ) := by
  have hfin := (maxChromaticIndep_le (d := d) B k).trans_lt (maxChromatic_lt_top hB hB0 k)
  obtain ⟨t, ht0, hti, P, hP⟩ := exists_dilates_lower hd hB0 (avoidDensity_pos hB hB0) k
  have h1 : (distGraph d (dilates B t)).chromaticNumber ≤ maxChromaticIndep d B k :=
    le_iSup₂_of_le t ⟨ht0, hti⟩ le_rfl
  rw [inv_pow]
  refine hP _ (SimpleGraph.Colorable.of_hom
    (SimpleGraph.Embedding.induce (G := distGraph d (dilates B t)) (P : Set (Eu d))).toHom ?_)
  rw [← SimpleGraph.chromaticNumber_le_iff_colorable, ENat.natCast_toNat hfin.ne]
  exact h1

theorem tendsto_count_root {p : ℝ} (hp : 0 < p) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun k : ℕ => ((p ^ k)⁻¹ * (2 + k * c)) ^ ((k : ℝ)⁻¹)) atTop (𝓝 p⁻¹) := by
  have h1 : Tendsto (fun x : ℝ => (2 + x * c) ^ (x⁻¹)) atTop (𝓝 1) := by
    have hu : Tendsto (fun x : ℝ => ((2 + c) * x) ^ (x⁻¹)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun x : ℝ => (2 + c) ^ (x⁻¹) * x ^ (1 / x)) atTop (𝓝 (1 * 1)) := by
        refine Tendsto.mul ?_ tendsto_rpow_div
        have h3 := (Real.continuous_const_rpow (by positivity : (2 + c) ≠ 0)).tendsto 0
        rw [Real.rpow_zero] at h3
        exact h3.comp tendsto_inv_atTop_zero
      rw [one_mul] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [Real.mul_rpow (by positivity) hx.le, one_div]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact Real.one_le_rpow (by nlinarith) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with x hx
      refine Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
  have h4 := (h1.comp tendsto_natCast_atTop_atTop).const_mul p⁻¹
  rw [mul_one] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [Function.comp_apply, Real.mul_rpow (by positivity) (by positivity), ← inv_pow,
    ← Real.rpow_natCast p⁻¹ k, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hk', Real.rpow_one]

theorem tendsto_root (hd : 2 ≤ d) {B : Set ℝ} (hB : IsCompact B) (hB0 : ∀ r ∈ B, 0 < r) (f : ℕ → ℕ∞)
    (h1 : ∀ k, maxChromaticIndep d B k ≤ f k) (h2 : ∀ k, f k ≤ maxChromatic d B k) :
    Tendsto (fun k : ℕ => ((f k).toNat : ℝ) ^ ((k : ℝ)⁻¹)) atTop (𝓝 (avoidDensity d B)⁻¹) := by
  set m := avoidDensity d B
  have hm : 0 < m := avoidDensity_pos hB hB0
  have hfin (k : ℕ) : f k ≠ ⊤ := ((h2 k).trans_lt (maxChromatic_lt_top hB hB0 k)).ne
  have hlow (k : ℕ) (hk : 0 < k) : m⁻¹ ≤ ((f k).toNat : ℝ) ^ ((k : ℝ)⁻¹) := by
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have h3 : m⁻¹ ^ k ≤ ((f k).toNat : ℝ) := (lower_bound hd hB hB0 k).trans (by
      exact_mod_cast ENat.toNat_le_toNat (h1 k) (hfin k))
    calc m⁻¹ = (m⁻¹ ^ k) ^ ((k : ℝ)⁻¹) := by
          rw [← Real.rpow_natCast m⁻¹ k, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hk',
            Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h3 (by positivity)
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with k hk
    exact ha.trans_le (hlow k hk)
  · have ha0 : 0 < a := (inv_pos.mpr hm).trans ha
    obtain ⟨p, hp1, hp2⟩ := exists_between (inv_lt_of_inv_lt₀ hm ha)
    have hp0 : 0 < p := (inv_pos.mpr ha0).trans hp1
    obtain ⟨s, hs, hcov⟩ := exists_maxChromatic_le hB hp0 hp2
    have hc : 0 ≤ Real.log s := Real.log_natCast_nonneg s
    have hp1' : p ≤ 1 := by
      obtain ⟨S, _, _, h1⟩ := exists_lt_upperDensity hp2
      exact h1.le.trans (upperDensity_le_one S)
    filter_upwards [(tendsto_count_root hp0 hc).eventually_lt_const (inv_lt_of_inv_lt₀ ha0 hp1)]
      with k hk
    refine lt_of_le_of_lt (Real.rpow_le_rpow (by positivity) ?_ (by positivity)) hk
    have h3 : (f k).toNat ≤ ⌈(p ^ k)⁻¹ * (1 + k * Real.log s)⌉₊ := by
      have h4 := ENat.toNat_le_toNat ((h2 k).trans (hcov k)) (ENat.natCast_ne_top _)
      rwa [ENat.toNat_natCast] at h4
    have h5 : (1 : ℝ) ≤ (p ^ k)⁻¹ := (one_le_inv₀ (pow_pos hp0 k)).mpr (pow_le_one₀ hp0.le hp1')
    have h6 := Nat.ceil_lt_add_one (a := (p ^ k)⁻¹ * (1 + k * Real.log s)) (by positivity)
    have h7 : ((f k).toNat : ℝ) ≤ ⌈(p ^ k)⁻¹ * (1 + k * Real.log s)⌉₊ := by exact_mod_cast h3
    nlinarith

/-- **The exact exponential rate.** Let `B` be a nonempty compact set of positive distances, for
example a finite one, in dimension `d ≥ 2`, and let `m` be the supremum of the upper densities of measurable sets avoiding
`B`. Then `0 < m ≤ 1/2`, the greatest chromatic numbers over `k` positive dilates of `B` are finite
and at least `m⁻ᵏ`, even for algebraically independent dilation factors, and both sequences have
exponential rate exactly `1/m`. -/
theorem exact_rate (hd : 2 ≤ d) {B : Set ℝ} (hB : IsCompact B) (hne : B.Nonempty)
    (hB0 : ∀ r ∈ B, 0 < r) :
    0 < avoidDensity d B ∧ avoidDensity d B ≤ 1 / 2 ∧
      (∀ k, (avoidDensity d B)⁻¹ ^ k ≤ ((maxChromaticIndep d B k).toNat : ℝ) ∧
        maxChromaticIndep d B k ≤ maxChromatic d B k ∧ maxChromatic d B k < ⊤) ∧
      Tendsto (fun k : ℕ => ((maxChromaticIndep d B k).toNat : ℝ) ^ ((k : ℝ)⁻¹)) atTop
        (𝓝 (avoidDensity d B)⁻¹) ∧
      Tendsto (fun k : ℕ => ((maxChromatic d B k).toNat : ℝ) ^ ((k : ℝ)⁻¹)) atTop
        (𝓝 (avoidDensity d B)⁻¹) := by
  obtain ⟨r, hr⟩ := hne
  exact ⟨avoidDensity_pos hB hB0, avoidDensity_le_half hd hr (hB0 r hr),
    fun k => ⟨lower_bound hd hB hB0 k, maxChromaticIndep_le B k, maxChromatic_lt_top hB hB0 k⟩,
    tendsto_root hd hB hB0 _ (fun _ => le_rfl) (maxChromaticIndep_le B),
    tendsto_root hd hB hB0 _ (maxChromaticIndep_le B) fun _ => le_rfl⟩

theorem dilates_one {k : ℕ} (t : Fin k → ℝ) : dilates {1} t = Set.range t := by
  ext x
  simp [mem_dilates]

/-- **Bukh's conjecture fails in every dimension at least two.** Some `k` positive distances,
algebraically independent over `ℚ`, and a finite point set need at least `m⁻ᵏ ≥ 2ᵏ` colours, where
`m` is the supremal upper density of a measurable set avoiding distance one. -/
theorem exists_independent_distances (hd : 2 ≤ d) (k : ℕ) :
    ∃ D : Fin k → ℝ, (∀ i, 0 < D i) ∧ AlgebraicIndependent ℚ D ∧ ∃ P : Finset (Eu d), ∀ q : ℕ,
      ((distGraph d (Set.range D)).induce (P : Set (Eu d))).Colorable q →
        (avoidDensity d {1})⁻¹ ^ k ≤ q ∧ 2 ^ k ≤ q := by
  have hB0 : ∀ r ∈ ({1} : Set ℝ), 0 < r := by simp
  have hm : 0 < avoidDensity d {1} := avoidDensity_pos isCompact_singleton hB0
  have hm2 : avoidDensity d {1} ≤ 1 / 2 := avoidDensity_le_half hd rfl one_pos
  obtain ⟨t, ht0, hti, P, hP⟩ := exists_dilates_lower hd hB0 hm k
  rw [dilates_one] at hP
  refine ⟨t, ht0, hti, P, fun q hq => ?_⟩
  have h1 := hP q hq
  rw [← inv_pow] at h1
  refine ⟨h1, ?_⟩
  have h2 : (2 : ℝ) ≤ (avoidDensity d {1})⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hm]
    linarith
  exact_mod_cast (pow_le_pow_left₀ (by norm_num) h2 k).trans h1

end BukhRate
