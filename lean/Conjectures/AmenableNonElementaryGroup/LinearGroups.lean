import Conjectures.AmenableNonElementaryGroup.Groups
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-!
# Locally compact groups with a faithful finite-dimensional representation

Let `A` be a finite-dimensional normed algebra over `ℝ` and let `φ : B → A` be a continuous homomorphism of a
locally compact group to the multiplicative monoid of `A`.

* `eq_one_of_pow`, `exists_nhds_no_subgroup`: a neighbourhood of 1 in `B` contains no subgroup on which
  `φ` is nontrivial.
* `discrete_of_linear`: if `φ` is injective, then every totally disconnected quotient of `B` is discrete.
  This is the part of Cartan's theorem on closed subgroups of Lie groups that the proof of Proposition 2 uses.
-/

namespace AmenableNonElementaryGroup

open Topology Filter

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {B : Type*} [Group B] [TopologicalSpace B]

theorem eq_one_of_pow {x : A} (h : ∀ m : ℕ, ‖x ^ m - 1‖ ≤ 1 / 2) : x = 1 := by
  have h1 : ∀ k : ℕ, (3 / 2 : ℝ) ^ k * ‖x - 1‖ ≤ ‖x ^ (2 ^ k) - 1‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      set y := x ^ (2 ^ k) with hy
      have h2 : x ^ (2 ^ (k + 1)) - 1 = (2 : ℝ) • (y - 1) + (y - 1) * (y - 1) := by
        rw [pow_succ, pow_mul, ← hy, two_smul]; noncomm_ring
      have h3 : ‖(2 : ℝ) • (y - 1)‖ = 2 * ‖y - 1‖ := by rw [norm_smul]; norm_num
      have h4 := norm_mul_le (y - 1) (y - 1)
      have h5 : ‖y - 1‖ ≤ 1 / 2 := h _
      have h6 := norm_sub_le_norm_add ((2 : ℝ) • (y - 1)) ((y - 1) * (y - 1))
      rw [h2, pow_succ]
      nlinarith [norm_nonneg (y - 1)]
  by_contra hne
  have h2 : 0 < ‖x - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ‖x - 1‖) (by norm_num : (1 : ℝ) < 3 / 2)
  rw [div_lt_iff₀ h2] at hk
  linarith [h1 k, h (2 ^ k)]

/-- The group of units of `A` has no small subgroups. -/
theorem exists_nhds_no_subgroup (φ : B →* A) (hφ : Continuous φ) :
    ∃ W ∈ 𝓝 (1 : B), ∀ V : Subgroup B, (V : Set B) ⊆ W → ∀ v ∈ V, φ v = 1 := by
  refine ⟨{b | ‖φ b - 1‖ ≤ 1 / 2}, ?_, fun V hV v hv => eq_one_of_pow fun m => ?_⟩
  · have h : Continuous fun b => ‖φ b - 1‖ := by fun_prop
    have h0 : ‖φ 1 - 1‖ < (1 / 2 : ℝ) := by rw [map_one, sub_self, norm_zero]; norm_num
    filter_upwards [(h.tendsto 1).eventually (gt_mem_nhds h0)] with b hb
    exact hb.le
  · rw [← map_pow]
    exact hV (V.pow_mem hv m)

omit [NormedAlgebra ℝ A] in
theorem norm_one_add_pow_sub_one_le (z : A) (m : ℕ) :
    ‖(1 + z) ^ m - 1‖ ≤ Real.exp (m * ‖z‖) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (1 + z) ^ (m + 1) - 1 = ((1 + z) ^ m - 1) + ((1 + z) ^ m - 1) * z + z := by
      rw [pow_succ]; noncomm_ring
    have h2 := norm_mul_le ((1 + z) ^ m - 1) z
    have h3 : ‖(1 + z) ^ (m + 1) - 1‖ ≤ ‖(1 + z) ^ m - 1‖ + ‖(1 + z) ^ m - 1‖ * ‖z‖ + ‖z‖ := by
      rw [h1]; exact (norm_add₃_le).trans (by gcongr)
    have h4 : Real.exp ((m + 1 : ℕ) * ‖z‖) = Real.exp (m * ‖z‖) * Real.exp ‖z‖ := by
      rw [← Real.exp_add]; push_cast; ring_nf
    have h5 := Real.add_one_le_exp ‖z‖
    have h6 := Real.exp_pos (m * ‖z‖)
    rw [h4]
    nlinarith [norm_nonneg z]

omit [NormedAlgebra ℝ A] in
theorem norm_pow_sub_pow_le' [NormOneClass A] {a b : A} {M : ℝ} (hM : 1 ≤ M) (ha : ‖a‖ ≤ M)
    (hb : ‖b‖ ≤ M) (m : ℕ) : ‖a ^ m - b ^ m‖ ≤ m * M ^ m * ‖a - b‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : a ^ (m + 1) - b ^ (m + 1) = (a ^ m - b ^ m) * a + b ^ m * (a - b) := by
      rw [pow_succ, pow_succ]; noncomm_ring
    have h2 : ‖b ^ m‖ ≤ M ^ (m + 1) :=
      (norm_pow_le b m).trans ((pow_le_pow_left₀ (norm_nonneg _) hb m).trans
        (pow_le_pow_right₀ hM (Nat.le_succ m)))
    calc ‖a ^ (m + 1) - b ^ (m + 1)‖
        ≤ ‖a ^ m - b ^ m‖ * ‖a‖ + ‖b ^ m‖ * ‖a - b‖ := by
          rw [h1]
          exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ (m * M ^ m * ‖a - b‖) * M + M ^ (m + 1) * ‖a - b‖ := by gcongr
      _ = _ := by push_cast; ring

/-- If `z k → 0` and the directions of `z k` converge to `Z`, then suitable powers of `1 + z k` converge to
`exp (t Z)`. -/
theorem tendsto_pow_exp [NormOneClass A] [CompleteSpace A] {z : ℕ → A} {Z : A}
    (h0 : ∀ k, z k ≠ 0) (hz : Tendsto z atTop (𝓝 0))
    (hZ : Tendsto (fun k => ‖z k‖⁻¹ • z k) atTop (𝓝 Z)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k => (1 + z k) ^ ⌊t / ‖z k‖⌋₊) atTop (𝓝 (NormedSpace.exp (t • Z))) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have hp : ∀ k, 0 < ‖z k‖ := fun k => norm_pos_iff.2 (h0 k)
  have hn : Tendsto (fun k => ‖z k‖) atTop (𝓝 0) := by simpa using hz.norm
  set m : ℕ → ℕ := fun k => ⌊t / ‖z k‖⌋₊ with hm
  have hm1 : ∀ k, m k * ‖z k‖ ≤ t := fun k =>
    (le_div_iff₀ (hp k)).1 (Nat.floor_le (div_nonneg ht (hp k).le))
  have hm2 : Tendsto (fun k => m k * ‖z k‖) atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun k => t - ‖z k‖) (h := fun _ => t)
      (by simpa using tendsto_const_nhds.sub hn) tendsto_const_nhds (fun k => ?_) hm1
    have := Nat.lt_floor_add_one (t / ‖z k‖)
    rw [div_lt_iff₀ (hp k)] at this
    change t - ‖z k‖ ≤ m k * ‖z k‖
    linarith
  have h1 : Tendsto (fun k => NormedSpace.exp (z k) ^ m k) atTop
      (𝓝 (NormedSpace.exp (t • Z))) := by
    have h2 : (fun k => NormedSpace.exp (z k) ^ m k) =
        fun k => NormedSpace.exp ((m k * ‖z k‖) • (‖z k‖⁻¹ • z k)) := by
      funext k
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hp k).ne', mul_one, Nat.cast_smul_eq_nsmul ℝ]
      exact (NormedSpace.exp_nsmul _ _).symm
    rw [h2]
    exact (NormedSpace.exp_continuous.tendsto _).comp (hm2.smul hZ)
  have h3 : Tendsto (fun k => (1 + z k) ^ m k - NormedSpace.exp (z k) ^ m k) atTop (𝓝 0) := by
    have h4 : Tendsto (fun k => ‖z k‖⁻¹ * ‖NormedSpace.exp (z k) - 1 - z k‖) atTop (𝓝 0) := by
      have h5 := (hasFDerivAt_iff_tendsto.1 (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A))).comp hz
      simpa [Function.comp_def] using h5
    refine squeeze_zero_norm' (a := fun k => t * Real.exp (2 * t) *
      (‖z k‖⁻¹ * ‖NormedSpace.exp (z k) - 1 - z k‖)) ?_ (by simpa using h4.const_mul _)
    filter_upwards [h4.eventually (gt_mem_nhds one_pos)] with k hk
    rw [inv_mul_lt_iff₀ (hp k), mul_one] at hk
    have h5 := Real.add_one_le_exp (2 * ‖z k‖)
    have h6 : ‖1 + z k‖ ≤ Real.exp (2 * ‖z k‖) := by
      have := norm_add_le 1 (z k)
      rw [norm_one] at this
      linarith [hp k]
    have h6' : ‖NormedSpace.exp (z k)‖ ≤ Real.exp (2 * ‖z k‖) := by
      have := norm_add_le (1 + z k) (NormedSpace.exp (z k) - 1 - z k)
      rw [show 1 + z k + (NormedSpace.exp (z k) - 1 - z k) = NormedSpace.exp (z k) by abel] at this
      have h7 := norm_add_le 1 (z k)
      rw [norm_one] at h7
      linarith
    have h7 := norm_pow_sub_pow_le' (Real.one_le_exp (by positivity)) h6 h6' (m k)
    rw [← Real.exp_nat_mul] at h7
    have h8 : ‖1 + z k - NormedSpace.exp (z k)‖ = ‖NormedSpace.exp (z k) - 1 - z k‖ := by
      rw [← norm_neg]; congr 1; abel
    rw [h8] at h7
    rw [show (m k : ℝ) * (2 * ‖z k‖) = 2 * (m k * ‖z k‖) by ring] at h7
    refine h7.trans ?_
    have h9 : (m k : ℝ) ≤ t * ‖z k‖⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (hp k)]; exact hm1 k
    calc (m k : ℝ) * Real.exp (2 * (m k * ‖z k‖)) * ‖NormedSpace.exp (z k) - 1 - z k‖
        ≤ (t * ‖z k‖⁻¹) * Real.exp (2 * t) * ‖NormedSpace.exp (z k) - 1 - z k‖ := by
          gcongr
          exact hm1 k
      _ = _ := by ring
  simpa using h3.add h1

variable [IsTopologicalGroup B] [LocallyCompactSpace B]

/-- A totally disconnected quotient of a locally compact group with an injective continuous
finite-dimensional representation is discrete. -/
theorem discrete_of_linear [NormOneClass A] [FiniteDimensional ℝ A] (φ : B →* A)
    (hφ : Continuous φ) (hinj : Function.Injective φ) {J : Type*} [Group J] [TopologicalSpace J]
    [T2Space J] [IsTopologicalGroup J] [TotallyDisconnectedSpace J] (q : B →* J)
    (hq : IsOpenQuotientMap q) : DiscreteTopology J := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have : ProperSpace A := FiniteDimensional.proper ℝ A
  by_contra hJ
  have hne : ∀ T ∈ 𝓝 (1 : B), ∃ b ∈ T, q b ≠ 1 := by
    by_contra! h
    obtain ⟨T, hT, hT1⟩ := h
    refine hJ (discreteTopology_of_isOpen_singleton_one ?_)
    refine isOpen_singleton_iff_nhds_eq_pure _ |>.2 (le_antisymm ?_ (pure_le_nhds _))
    have h1 : q '' T ∈ 𝓝 (1 : J) := by simpa using hq.isOpenMap.image_mem_nhds hT
    refine le_pure_iff.2 (mem_of_superset h1 ?_)
    rintro _ ⟨b, hb, rfl⟩
    exact hT1 b hb
  obtain ⟨D, hD, hD1⟩ := exists_compact_mem_nhds (1 : B)
  -- a symmetric neighbourhood `U` with `U U ⊆ D`
  obtain ⟨U, hU, hU1, hUi, hUD⟩ : ∃ U : Set B, IsOpen U ∧ (1 : B) ∈ U ∧ (∀ x ∈ U, x⁻¹ ∈ U) ∧
      ∀ x ∈ U, ∀ y ∈ U, x * y ∈ D := by
    obtain ⟨U, hU, h1, h2⟩ := exists_open_nhds_one_mul_subset hD1
    exact ⟨U ∩ U⁻¹, hU.inter hU.inv, ⟨h1, by simpa using h1⟩,
      fun x hx => ⟨hx.2, by simpa using hx.1⟩, fun x hx y hy => h2 (Set.mul_mem_mul hx.1 hy.1)⟩
  have hUsub : ∀ x ∈ U, x ∈ D := fun x hx => by simpa using hUD x hx 1 hU1
  have hdc : Continuous fun x => ‖φ x - 1‖ := by fun_prop
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ∀ x ∈ D, ‖φ x - 1‖ < ε → x ∈ U := by
    rcases (D \ U).eq_empty_or_nonempty with he | hn
    · exact ⟨1, one_pos, fun x hx _ => by_contra fun h => (he.subset ⟨hx, h⟩ : x ∈ (∅ : Set B))⟩
    · obtain ⟨x, hx, hmin⟩ := (hD.diff hU).exists_isMinOn hn hdc.continuousOn
      refine ⟨‖φ x - 1‖, norm_pos_iff.2 (sub_ne_zero.2 fun h => hx.2 ?_), fun y hy hlt => ?_⟩
      · rw [hinj (h.trans (map_one φ).symm)]; exact hU1
      · by_contra hyU
        exact absurd (hmin (show y ∈ D \ U from ⟨hy, hyU⟩)) (not_le.2 hlt)
  -- elements of minimal distance to 1 in their cosets
  have hc : ∀ k : ℕ, ∃ c ∈ D, q c ≠ 1 ∧ ‖φ c - 1‖ < 1 / ((k : ℝ) + 1) ∧
      ∀ x ∈ D, q x = q c → ‖φ c - 1‖ ≤ ‖φ x - 1‖ := by
    intro k
    have h1 : ∀ᶠ b in 𝓝 (1 : B), ‖φ b - 1‖ < 1 / ((k : ℝ) + 1) :=
      (hdc.tendsto 1).eventually (gt_mem_nhds (by simp; positivity))
    obtain ⟨b, ⟨hb, hbD⟩, hb1⟩ := hne _ (inter_mem h1 hD1)
    obtain ⟨c, ⟨hcD, hcb⟩, hmin⟩ := (hD.inter_right
      (isClosed_eq hq.continuous (continuous_const (y := q b)))).exists_isMinOn ⟨b, hbD, rfl⟩
        hdc.continuousOn
    have hcb' : q c = q b := hcb
    refine ⟨c, hcD, by rwa [hcb'], (hmin (⟨hbD, rfl⟩ : b ∈ D ∩ {x | q x = q b})).trans_lt hb,
      fun x hx hxc => hmin (⟨hx, hxc.trans hcb'⟩ : x ∈ D ∩ {x | q x = q b})⟩
  choose c' hc'D hc'1 hc'n hc'm using hc
  have hz' : ∀ k, φ (c' k) - 1 ≠ 0 := fun k h => hc'1 k (by
    rw [hinj ((sub_eq_zero.1 h).trans (map_one φ).symm), map_one])
  obtain ⟨Z, -, u, hu, hZ⟩ := (isCompact_sphere (0 : A) 1).tendsto_subseq
    (x := fun k => ‖φ (c' k) - 1‖⁻¹ • (φ (c' k) - 1)) fun k => by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hz' k))]
  set c := fun k => c' (u k) with hcdef
  set z := fun k => φ (c k) - 1 with hzdef
  have hz0 : ∀ k, z k ≠ 0 := fun k => hz' _
  have hφc : ∀ k, φ (c k) = 1 + z k := fun k => by simp [hzdef]
  have hn : Tendsto (fun k => ‖z k‖) atTop (𝓝 0) :=
    (squeeze_zero (fun _ => norm_nonneg _) (fun k => (hc'n k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat).comp hu.tendsto_atTop
  have hz : Tendsto z atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 hn
  have hZ' : Tendsto (fun k => ‖z k‖⁻¹ • z k) atTop (𝓝 Z) := hZ
  obtain ⟨t₀, ht₀, ht₀ε⟩ : ∃ t₀ > 0, Real.exp t₀ - 1 < ε := by
    refine ⟨Real.log (1 + ε / 2), Real.log_pos (by linarith), ?_⟩
    rw [Real.exp_log (by linarith)]; linarith
  -- the one-parameter subgroup with direction `Z` lies in the image of `B`
  have hγ : ∀ t ∈ Set.Icc 0 t₀, ∃ x ∈ D, φ x = NormedSpace.exp (t • Z) := by
    intro t ht
    have h1 := tendsto_pow_exp hz0 hz hZ' ht.1
    refine (hD.image hφ).isClosed.mem_of_tendsto h1 ?_
    filter_upwards [hn.eventually (gt_mem_nhds hε)] with k hk
    have hcU : c k ∈ U := hεU _ (hc'D _) hk
    have h2 : ∀ m : ℕ, m * ‖z k‖ ≤ t₀ → c k ^ m ∈ U := by
      intro m
      induction m with
      | zero => intro _; simpa using hU1
      | succ m ih =>
        intro hm
        have h3 : (m : ℝ) * ‖z k‖ ≤ t₀ := by
          refine le_trans ?_ hm
          push_cast
          nlinarith [norm_nonneg (z k)]
        rw [pow_succ]
        refine hεU _ (hUD _ (ih h3) _ hcU) ?_
        rw [← pow_succ, map_pow, hφc]
        refine (norm_one_add_pow_sub_one_le _ _).trans_lt (lt_of_le_of_lt ?_ ht₀ε)
        gcongr
    refine ⟨c k ^ ⌊t / ‖z k‖⌋₊, hUsub _ (h2 _ ?_), by rw [map_pow, hφc]⟩
    exact ((le_div_iff₀ (norm_pos_iff.2 (hz0 k))).1
      (Nat.floor_le (div_nonneg ht.1 (norm_nonneg _)))).trans ht.2
  choose! γ hγD hγφ using hγ
  have hγq : ∀ t ∈ Set.Icc 0 t₀, q (γ t) = 1 := by
    have : CompactSpace D := isCompact_iff_compactSpace.1 hD
    have hemb : IsClosedEmbedding fun x : D => φ x :=
      (hφ.comp continuous_subtype_val).isClosedEmbedding (hinj.comp Subtype.val_injective)
    let γ' : Set.Icc 0 t₀ → D := fun t => ⟨γ t, hγD t t.2⟩
    have hγ' : Continuous γ' := by
      refine hemb.isInducing.continuous_iff.2 ?_
      have h1 : (fun x : D => φ x) ∘ γ' = fun t : Set.Icc 0 t₀ => NormedSpace.exp ((t : ℝ) • Z) :=
        funext fun t => hγφ t t.2
      rw [h1]
      exact NormedSpace.exp_continuous.comp (by fun_prop)
    have := Subtype.preconnectedSpace (isPreconnected_Icc (a := (0 : ℝ)) (b := t₀))
    have h2 : IsPreconnected (Set.range fun t => q (γ' t)) := isPreconnected_range
      (hq.continuous.comp (continuous_subtype_val.comp hγ'))
    have h0 : γ 0 = 1 := hinj (by
      rw [hγφ 0 ⟨le_rfl, ht₀.le⟩, zero_smul, NormedSpace.exp_zero, map_one])
    intro t ht
    have h3 := h2.subsingleton ⟨⟨t, ht⟩, rfl⟩ ⟨⟨0, le_rfl, ht₀.le⟩, rfl⟩
    have h4 : q (γ t) = q (γ 0) := h3
    rw [h4, h0, map_one]
  -- multiplication by an element of this subgroup decreases the distance to 1
  have hlim : Tendsto (fun k => ‖z k‖⁻¹ • (NormedSpace.exp (-(‖z k‖ • Z)) * (1 + z k) - 1)) atTop
      (𝓝 0) := by
    have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • (-Z))) (-Z) 0 := by
      simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) (-Z) (0 : ℝ)
    have h2 := h1.tendsto_slope_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨hn, Eventually.of_forall fun k => norm_ne_zero_iff.2 (hz0 k)⟩)
    have h3 := (h2.mul ((tendsto_const_nhds (x := (1 : A))).add hz)).add hZ'
    simp only [add_zero, mul_one, neg_add_cancel] at h3
    refine h3.congr fun k => ?_
    simp only [Function.comp_apply, zero_add, zero_smul, smul_neg, neg_zero]
    rw [NormedSpace.exp_zero, smul_mul_assoc, ← smul_add]
    congr 1
    noncomm_ring
  have h1 : ∀ᶠ k in atTop, ‖‖z k‖⁻¹ • (NormedSpace.exp (-(‖z k‖ • Z)) * (1 + z k) - 1)‖ < 1 := by
    have := hlim.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds one_pos)
  have h2 : ∀ᶠ k in atTop, ‖NormedSpace.exp (‖z k‖ • Z) - 1‖ < ε := by
    have h3 : Continuous fun s : ℝ => ‖NormedSpace.exp (s • Z) - 1‖ :=
      ((NormedSpace.exp_continuous.comp (by fun_prop)).sub continuous_const).norm
    exact ((h3.tendsto 0).comp hn).eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := (h1.and (h2.and ((hn.eventually (gt_mem_nhds hε)).and
    (hn.eventually (gt_mem_nhds ht₀))))).exists
  have ht : ‖z k‖ ∈ Set.Icc 0 t₀ := ⟨norm_nonneg _, hk4.le⟩
  have hcU : c k ∈ U := hεU _ (hc'D _) hk3
  have hγU : γ ‖z k‖ ∈ U := hεU _ (hγD _ ht) (by rwa [hγφ _ ht])
  have hinv : φ (γ ‖z k‖)⁻¹ = NormedSpace.exp (-(‖z k‖ • Z)) := by
    have h3 : NormedSpace.exp (‖z k‖ • Z) * NormedSpace.exp (-(‖z k‖ • Z)) = 1 := by
      rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)), add_neg_cancel,
        NormedSpace.exp_zero]
    have h4 : φ (γ ‖z k‖)⁻¹ * φ (γ ‖z k‖) = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [hγφ _ ht] at h4
    exact left_inv_eq_right_inv h4 h3
  have h3 : ‖z k‖ ≤ ‖φ ((γ ‖z k‖)⁻¹ * c k) - 1‖ :=
    hc'm (u k) _ (hUD _ (hUi _ hγU) _ hcU) (by rw [map_mul, map_inv, hγq _ ht]; simp [hcdef])
  rw [map_mul, hinv, hφc] at h3
  rw [norm_smul, norm_inv, norm_norm, inv_mul_lt_iff₀ (norm_pos_iff.2 (hz0 k)), mul_one] at hk1
  exact absurd h3 (not_le.2 hk1)

end AmenableNonElementaryGroup
