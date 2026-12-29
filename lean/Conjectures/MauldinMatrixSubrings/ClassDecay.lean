import Conjectures.MauldinMatrixSubrings.ContentDim
import Conjectures.MauldinMatrixSubrings.FourierInput
import Mathlib.MeasureTheory.Function.Floor

/-!
# Decay for a measure with a good range of scales

Let `κ` be a probability measure on the line and `μ ≤ κ` a measure carried by points at which the
`κ`-mass of dyadic intervals drops at a definite rate below each of the levels `ℓ₁, …, ℓ_k`. We
condition each factor on its level `ℓ_j` interval, take differences, rescale, and apply the decay
theorem.
-/

namespace MauldinMatrixSubrings

open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

/-- The half-open dyadic interval of length `2^(-ℓ)` with index `j`. -/
def cellk (ℓ : ℕ) (j : ℤ) : Set ℝ := {y | ⌊y * 2 ^ ℓ⌋ = j}

/-- The half-open dyadic interval of length `2^(-ℓ)` containing `x`. -/
def cell (ℓ : ℕ) (x : ℝ) : Set ℝ := cellk ℓ ⌊x * 2 ^ ℓ⌋

theorem measurable_floor_mul (ℓ : ℕ) : Measurable fun y : ℝ => ⌊y * 2 ^ ℓ⌋ :=
  Int.measurable_floor.comp (by fun_prop)

theorem measurableSet_cellk (ℓ : ℕ) (j : ℤ) : MeasurableSet (cellk ℓ j) := by
  exact (measurable_floor_mul ℓ) (measurableSet_singleton j)

theorem cell_eq {ℓ : ℕ} {j : ℤ} {x : ℝ} (h : x ∈ cellk ℓ j) : cell ℓ x = cellk ℓ j := by
  rw [cell, show ⌊x * 2 ^ ℓ⌋ = j from h]

theorem measurable_cell (κ : Measure ℝ) (ℓ : ℕ) : Measurable fun x => κ (cell ℓ x) :=
  (measurable_from_top (f := fun j : ℤ => κ (cellk ℓ j))).comp
    (measurable_floor_mul ℓ)

theorem pairwise_disjoint_cellk (ℓ : ℕ) : Pairwise (Function.onFun Disjoint (cellk ℓ)) := by
  intro i j hij
  refine Set.disjoint_left.2 fun x hx hx' => hij ?_
  exact (show ⌊x * 2 ^ ℓ⌋ = i from hx).symm.trans hx'

theorem iUnion_cellk (ℓ : ℕ) : ⋃ j, cellk ℓ j = univ :=
  eq_univ_of_forall fun _ => mem_iUnion.2 ⟨_, rfl⟩

theorem tsum_cellk (κ : Measure ℝ) (ℓ : ℕ) : ∑' j, κ (cellk ℓ j) = κ univ := by
  rw [← iUnion_cellk ℓ, measure_iUnion (pairwise_disjoint_cellk ℓ) (measurableSet_cellk ℓ)]

/-- The union of the intervals of level `ℓ` in which `μ` has at least the proportion `β` of the
mass of `κ`. -/
def heavy (κ μ : Measure ℝ) (β : ℝ) (ℓ : ℕ) : Set ℝ :=
  {x | ENNReal.ofReal β * κ (cell ℓ x) ≤ μ (cell ℓ x)}

theorem measurableSet_heavy (κ μ : Measure ℝ) (β : ℝ) (ℓ : ℕ) : MeasurableSet (heavy κ μ β ℓ) :=
  measurableSet_le ((measurable_cell κ ℓ).const_mul _) (measurable_cell μ ℓ)

theorem measure_heavy_compl_le (κ μ : Measure ℝ) [IsProbabilityMeasure κ] (β : ℝ) (ℓ : ℕ) :
    μ (heavy κ μ β ℓ)ᶜ ≤ ENNReal.ofReal β := by
  calc μ (heavy κ μ β ℓ)ᶜ ≤ ∑' j, μ ((heavy κ μ β ℓ)ᶜ ∩ cellk ℓ j) := by
        rw [← measure_iUnion (fun i j hij => ((pairwise_disjoint_cellk ℓ) hij).mono
          inter_subset_right inter_subset_right) fun j =>
          (measurableSet_heavy κ μ β ℓ).compl.inter (measurableSet_cellk ℓ j), ← inter_iUnion,
          iUnion_cellk, inter_univ]
    _ ≤ ∑' j, ENNReal.ofReal β * κ (cellk ℓ j) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        rcases ((heavy κ μ β ℓ)ᶜ ∩ cellk ℓ j).eq_empty_or_nonempty with h | ⟨x, hx, hxj⟩
        · rw [h]; simp
        · refine (measure_mono inter_subset_right).trans ?_
          have : ¬ENNReal.ofReal β * κ (cell ℓ x) ≤ μ (cell ℓ x) := hx
          rw [cell_eq hxj] at this
          exact (not_le.1 this).le
    _ = ENNReal.ofReal β := by rw [ENNReal.tsum_mul_left, tsum_cellk, measure_univ, mul_one]

theorem scaleM_scaleM (a b : ℝ) (ν : FiniteMeasure ℝ) :
    scaleM a (scaleM b ν) = scaleM (a * b) ν := by
  refine Subtype.ext ?_
  change ((ν : Measure ℝ).map fun x => b * x).map (fun x => a * x) = (ν : Measure ℝ).map _
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext x; simp [mul_assoc]

theorem scaleM_one (ν : FiniteMeasure ℝ) : scaleM 1 ν = ν := by
  refine Subtype.ext ?_
  change (ν : Measure ℝ).map (fun x => 1 * x) = ν
  simp

theorem mass_mono {μ ν : FiniteMeasure ℝ} (h : (μ : Measure ℝ) ≤ ν) : μ.mass ≤ ν.mass := by
  rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass]
  exact h univ

theorem mass_eq_one_of_univ {ν : FiniteMeasure ℝ} (h : (ν : Measure ℝ) univ = 1) : ν.mass = 1 := by
  rw [← ENNReal.coe_inj, FiniteMeasure.ennreal_mass, h]; rfl

/-- Balls of radius `r 2^(-ℓ)` for a probability measure whose dyadic intervals of level `ℓ + p` have
mass at most `B 2^(-t p)`. -/
theorem ball_of_cells {P : Measure ℝ} [IsProbabilityMeasure P] {B t : ℝ} (hB : 1 ≤ B) (ht0 : 0 < t)
    (ht1 : t < 1) {ℓ W : ℕ}
    (h : ∀ p ≤ W, ∀ j, P (cellk (ℓ + p) j) ≤ ENNReal.ofReal (B * 2 ^ (-(t * p)))) (u : ℝ) {r : ℝ}
    (hr : ((2 : ℝ) ^ W)⁻¹ ≤ r) : P (closedBall u (r / 2 ^ ℓ)) ≤ ENNReal.ofReal (6 * B * r ^ t) := by
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  rcases le_or_gt 1 r with h1 | h1
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    have : 1 ≤ r ^ t := Real.one_le_rpow h1 ht0.le
    nlinarith
  obtain ⟨p, hp1, hp2⟩ := exists_nat_pow_near_of_lt_one hr0 h1.le (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have hpW : p ≤ W := by
    by_contra hcon
    push Not at hcon
    have : ((1 : ℝ) / 2) ^ p < (1 / 2) ^ W := pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hcon
    rw [one_div, inv_pow, inv_pow] at this
    rw [one_div, inv_pow] at hp2
    linarith
  set a := (u - r / 2 ^ ℓ) * 2 ^ (ℓ + p) with ha
  have hcov : closedBall u (r / 2 ^ ℓ) ⊆ cellk (ℓ + p) ⌊a⌋ ∪ (cellk (ℓ + p) (⌊a⌋ + 1) ∪
      cellk (ℓ + p) (⌊a⌋ + 2)) := by
    intro y hy
    rw [mem_closedBall, Real.dist_eq, abs_le] at hy
    have h2 : (0 : ℝ) < 2 ^ (ℓ + p) := by positivity
    have h3 : a ≤ y * 2 ^ (ℓ + p) := by rw [ha]; gcongr; linarith
    have h4 : y * 2 ^ (ℓ + p) ≤ a + 2 := by
      have h5 : r * 2 ^ p ≤ 1 := by
        calc r * 2 ^ p ≤ (1 / 2) ^ p * 2 ^ p := by gcongr
          _ = 1 := by rw [← mul_pow]; norm_num
      have h6 : (y - (u - r / 2 ^ ℓ)) * 2 ^ (ℓ + p) ≤ (2 * (r / 2 ^ ℓ)) * 2 ^ (ℓ + p) := by
        gcongr; linarith
      have h7 : (2 * (r / 2 ^ ℓ)) * 2 ^ (ℓ + p) = 2 * (r * 2 ^ p) := by rw [pow_add]; field_simp
      rw [ha]; linarith
    have h8 : ⌊a⌋ ≤ ⌊y * 2 ^ (ℓ + p)⌋ := Int.floor_le_floor h3
    have h9 : ⌊y * 2 ^ (ℓ + p)⌋ ≤ ⌊a⌋ + 2 := by
      have := Int.floor_le_floor h4
      rwa [show a + 2 = a + ((2 : ℤ) : ℝ) by norm_num, Int.floor_add_intCast] at this
    have h10 : ⌊y * 2 ^ (ℓ + p)⌋ = ⌊a⌋ ∨ ⌊y * 2 ^ (ℓ + p)⌋ = ⌊a⌋ + 1 ∨
        ⌊y * 2 ^ (ℓ + p)⌋ = ⌊a⌋ + 2 := by omega
    exact h10
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans ((add_le_add_right
    (measure_union_le _ _) _).trans ?_))
  refine (add_le_add (h p hpW _) (add_le_add (h p hpW _) (h p hpW _))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (2 : ℝ) ^ (-(t * p)) ≤ 2 * r ^ t := by
    have e : (2 : ℝ) ^ (-(t * p)) = ((1 / 2) ^ p) ^ t := by
      rw [two_rpow_neg_mul, one_div, inv_pow]
    have h2 : ((1 : ℝ) / 2) ^ p ≤ 2 * r := by rw [pow_succ] at hp1; linarith
    calc _ = ((1 / 2 : ℝ) ^ p) ^ t := e
      _ ≤ (2 * r) ^ t := by gcongr
      _ = 2 ^ t * r ^ t := Real.mul_rpow two_pos.le hr0.le
      _ ≤ _ := by
          gcongr
          calc (2 : ℝ) ^ t ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two ht1.le
            _ = 2 := Real.rpow_one 2
  nlinarith [Real.rpow_nonneg hr0.le t]

/-- The rescaled difference of two independent copies satisfies the hypotheses of the decay theorem. -/
theorem diff_properties {P : FiniteMeasure ℝ} (hP : P.mass = 1) {B t : ℝ} (hB : 1 ≤ B) (ht0 : 0 < t)
    (ht1 : t < 1) {ℓ W : ℕ} {j : ℤ} (hj : (P : Measure ℝ) (cellk ℓ j)ᶜ = 0)
    (h : ∀ p ≤ W, ∀ j, (P : Measure ℝ) (cellk (ℓ + p) j) ≤ ENNReal.ofReal (B * 2 ^ (-(t * p)))) :
    (scaleM (2 ^ ℓ) (diffM P)).mass = 1 ∧
      (scaleM (2 ^ ℓ) (diffM P) : Measure ℝ) (Icc (-1) 1)ᶜ = 0 ∧
      ∀ x r, ((2 : ℝ) ^ W)⁻¹ ≤ r → (scaleM (2 ^ ℓ) (diffM P) : Measure ℝ) (closedBall x r) ≤
        ENNReal.ofReal (6 * B * r ^ t) := by
  have hprob := isProbabilityMeasure_of_mass hP
  have hval : ∀ S, MeasurableSet S → (scaleM (2 ^ ℓ) (diffM P) : Measure ℝ) S =
      ((P : Measure ℝ).prod P) {p | 2 ^ ℓ * (p.1 - p.2) ∈ S} := by
    intro S hS
    change (((P : Measure ℝ).prod P).map (fun p => p.1 - p.2)).map (fun x => 2 ^ ℓ * x) S = _
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_apply (by fun_prop) hS]
    rfl
  have hl : (0 : ℝ) < 2 ^ ℓ := by positivity
  refine ⟨mass_eq_one_of_univ ?_, ?_, fun x r hr => ?_⟩
  · rw [hval _ MeasurableSet.univ]
    simp
  · rw [hval _ measurableSet_Icc.compl]
    refine measure_mono_null (t := (cellk ℓ j)ᶜ ×ˢ univ ∪ univ ×ˢ (cellk ℓ j)ᶜ) ?_ ?_
    · rintro ⟨x, y⟩ hxy
      by_contra hcon
      simp only [mem_union, mem_prod, mem_compl_iff, mem_univ, and_true, true_and, not_or,
        not_not] at hcon
      have h1 := Int.floor_eq_iff.1 (show ⌊x * 2 ^ ℓ⌋ = j from hcon.1)
      have h2 := Int.floor_eq_iff.1 (show ⌊y * 2 ^ ℓ⌋ = j from hcon.2)
      refine hxy ⟨?_, ?_⟩ <;> simp only <;> nlinarith
    · refine measure_union_null ?_ ?_ <;> rw [Measure.prod_prod, hj] <;> simp
  · have hS : MeasurableSet {p : ℝ × ℝ | 2 ^ ℓ * (p.1 - p.2) ∈ closedBall x r} :=
      (by fun_prop : Measurable fun p : ℝ × ℝ => 2 ^ ℓ * (p.1 - p.2)) measurableSet_closedBall
    rw [hval _ measurableSet_closedBall, Measure.prod_apply_symm hS]
    calc _ ≤ ∫⁻ _y, ENNReal.ofReal (6 * B * r ^ t) ∂(P : Measure ℝ) := by
          refine lintegral_mono fun y => ?_
          refine le_trans (measure_mono ?_) (ball_of_cells hB ht0 ht1 h (y + x / 2 ^ ℓ) hr)
          intro z hz
          have hz' : |2 ^ ℓ * (z - y) - x| ≤ r := hz
          rw [mem_closedBall, Real.dist_eq, le_div_iff₀ hl, ← abs_of_pos hl, ← abs_mul]
          refine le_trans (le_of_eq ?_) hz'
          rw [abs_of_pos hl]; congr 1; field_simp; ring
      _ = _ := by simp

/-- The normalisation of a finite measure. -/
def normM (ν : FiniteMeasure ℝ) : FiniteMeasure ℝ := ν.mass⁻¹ • ν

theorem normM_apply {ν : FiniteMeasure ℝ} (h : ν.mass ≠ 0) (S : Set ℝ) :
    (normM ν : Measure ℝ) S = (ν.mass : ℝ≥0∞)⁻¹ * (ν : Measure ℝ) S := by
  rw [normM, FiniteMeasure.toMeasure_smul, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
    ENNReal.coe_inv h]

theorem mass_normM {ν : FiniteMeasure ℝ} (h : ν.mass ≠ 0) : (normM ν).mass = 1 := by
  refine mass_eq_one_of_univ ?_
  rw [normM_apply h, ← FiniteMeasure.ennreal_mass,
    ENNReal.inv_mul_cancel (by exact_mod_cast h) ENNReal.coe_ne_top]

/-- In a heavy interval the normalised measure inherits the decay of the masses of `κ`. -/
theorem piece_cells {t : ℝ} {κ μ : FiniteMeasure ℝ} (hle : (μ : Measure ℝ) ≤ κ) {E : Set ℝ}
    (hE : (μ : Measure ℝ) Eᶜ = 0) {W : ℕ} {H β : ℝ} (hH : 1 ≤ H) (hβ0 : 0 < β) {ℓ : ℕ}
    (hgood : ∀ x ∈ E, ∀ p ≤ W, (κ : Measure ℝ) (cell (ℓ + p) x) ≤
      ENNReal.ofReal (H * 2 ^ (-(t * p))) * (κ : Measure ℝ) (cell ℓ x)) {i : ℤ}
    (hm0 : (μ.restrict (heavy κ μ β ℓ ∩ cellk ℓ i)).mass ≠ 0) :
    ∀ q ≤ W, ∀ j, (normM (μ.restrict (heavy κ μ β ℓ ∩ cellk ℓ i)) : Measure ℝ) (cellk (ℓ + q) j) ≤
      ENNReal.ofReal (H / β * 2 ^ (-(t * q))) := by
  intro q hq j
  rw [normM_apply hm0]
  set m := (μ.restrict (heavy κ μ β ℓ ∩ cellk ℓ i)).mass with hm
  rw [FiniteMeasure.restrict_measure_eq, Measure.restrict_apply (measurableSet_cellk _ _)]
  by_cases h0 : (μ : Measure ℝ) (cellk (ℓ + q) j ∩ (heavy κ μ β ℓ ∩ cellk ℓ i)) = 0
  · rw [h0, mul_zero]; exact zero_le
  obtain ⟨x, hxE, hxj, hxH, hxi⟩ : ∃ x ∈ E, x ∈ cellk (ℓ + q) j ∧ x ∈ heavy κ μ β ℓ ∧
      x ∈ cellk ℓ i := by
    by_contra hcon
    push Not at hcon
    exact h0 (measure_mono_null (fun x hx hxE => hcon x hxE hx.1 hx.2.1 hx.2.2) hE)
  have g1 := hgood x hxE q hq
  rw [cell_eq hxj, cell_eq hxi] at g1
  have g2 : ENNReal.ofReal β * (κ : Measure ℝ) (cell ℓ x) ≤ (μ : Measure ℝ) (cell ℓ x) := hxH
  rw [cell_eq hxi] at g2
  have g3 : (m : ℝ≥0∞) = (μ : Measure ℝ) (cellk ℓ i) := by
    rw [hm, FiniteMeasure.ennreal_mass, FiniteMeasure.restrict_measure_eq,
      Measure.restrict_apply_univ]
    congr 1
    refine inter_eq_right.2 fun y hy => ?_
    change ENNReal.ofReal β * (κ : Measure ℝ) (cell ℓ y) ≤ (μ : Measure ℝ) (cell ℓ y)
    rw [cell_eq hy]; exact g2
  rw [← g3] at g2
  have hβ' : ENNReal.ofReal β ≠ 0 := by simpa using hβ0
  have g4 : (κ : Measure ℝ) (cellk ℓ i) ≤ (ENNReal.ofReal β)⁻¹ * m := by
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hβ')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact g2
  calc _ ≤ (m : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (H * 2 ^ (-(t * q))) * ((ENNReal.ofReal β)⁻¹ * m)) := by
        gcongr
        exact ((measure_mono inter_subset_left).trans (hle _)).trans (g1.trans (by gcongr))
    _ = ENNReal.ofReal (H * 2 ^ (-(t * q))) * (ENNReal.ofReal β)⁻¹ * ((m : ℝ≥0∞)⁻¹ * m) := by ring
    _ = _ := by
        rw [ENNReal.inv_mul_cancel (by exact_mod_cast hm0) ENNReal.coe_ne_top, mul_one,
          ← ENNReal.ofReal_inv_of_pos hβ0, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

theorem prod_inv_two_pow {α : Type*} (f : α → ℕ) (l : List α) :
    (l.map fun p => ((2 : ℝ) ^ f p)⁻¹).prod = (2 ^ (l.map f).sum)⁻¹ := by
  induction l with
  | nil => simp
  | cons p l ih => simp [ih, pow_add, mul_comm]

/-- Decay for a product of probability measures on dyadic intervals. -/
theorem decay_of_pieces {t η τ δ₀ : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {α : Type*} (l : List α)
    (hl : l ≠ []) (hD : DecayAt t l.length η τ δ₀) (P : α → FiniteMeasure ℝ) (f : α → ℕ) (i : α → ℤ)
    (hP : ∀ p ∈ l, (P p).mass = 1) (hsupp : ∀ p ∈ l, (P p : Measure ℝ) (cellk (f p) (i p))ᶜ = 0)
    {W : ℕ} {B δ : ℝ} (hB : 1 ≤ B)
    (hcell : ∀ p ∈ l, ∀ q ≤ W, ∀ j, (P p : Measure ℝ) (cellk (f p + q) j) ≤
      ENNReal.ofReal (B * 2 ^ (-(t * q))))
    (hδ : ((2 : ℝ) ^ W)⁻¹ ≤ δ) (hδ₀ : δ ≤ δ₀) (hbig : 6 * B ≤ δ ^ (-η)) {c : ℝ}
    (hc : |c| = 2 * Real.pi / δ * 2 ^ (l.map f).sum) :
    ‖charP (l.map P) c‖ ≤ δ ^ (τ / 2 ^ l.length) := by
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hprop := fun p hp => diff_properties (hP p hp) hB ht0 ht1 (hsupp p hp) (hcell p hp)
  set Y : α → FiniteMeasure ℝ := fun p => scaleM (2 ^ f p) (diffM (P p)) with hY
  have hdiff : (l.map P).map diffM = l.map fun p => scaleM ((2 ^ f p)⁻¹) (Y p) := by
    rw [List.map_map]
    refine List.map_congr_left fun p _ => ?_
    rw [hY, Function.comp, scaleM_scaleM, inv_mul_cancel₀ (by positivity), scaleM_one]
  have hdec : ‖charP (l.map P) c‖ ^ 2 ^ l.length ≤ δ ^ τ := by
    have g1 := (pow_charP_le (l.map P) (fun ν hν => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hν; exact hP p hp) c).resolve_right (by simpa using hl)
    rw [List.length_map, hdiff, charP_scale, prod_inv_two_pow] at g1
    refine (g1.trans (Complex.re_le_norm _)).trans ?_
    have g2 := hD δ hδ0 hδ₀ (fun i => Y (l.get i)) (fun i => (hprop _ (List.get_mem _ _)).1)
      (fun i => (hprop _ (List.get_mem _ _)).2.1) (fun i x r hr =>
        ((hprop _ (List.get_mem _ _)).2.2 x r (hδ.trans hr)).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg (hδ0.le.trans hr) _))))
      (c * (2 ^ (l.map f).sum)⁻¹) (by
        rw [abs_mul, hc, abs_of_pos (by positivity : (0 : ℝ) < (2 ^ (l.map f).sum)⁻¹)]; field_simp)
    have e : List.ofFn (fun i => Y (l.get i)) = l.map Y := by
      rw [show (fun i => Y (l.get i)) = Y ∘ l.get from rfl, ← List.map_ofFn, List.ofFn_get]
    rwa [e] at g2
  have e : (δ ^ (τ / 2 ^ l.length)) ^ 2 ^ l.length = δ ^ τ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]; push_cast
    rw [div_mul_cancel₀ _ (by positivity)]
  rw [← e] at hdec
  exact le_of_pow_le_pow_left₀ (by positivity) (Real.rpow_nonneg hδ0.le _) hdec

/-- Decay for one class of samples. -/
theorem class_decay {t η τ δ₀ : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (l : List ℕ) (hl : l ≠ [])
    (hD : DecayAt t l.length η τ δ₀) {κ μ : FiniteMeasure ℝ} (hκ : κ.mass = 1)
    (hle : (μ : Measure ℝ) ≤ κ) {E : Set ℝ} (hE : (μ : Measure ℝ) Eᶜ = 0) {W : ℕ} {H β δ : ℝ}
    (hH : 1 ≤ H) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hgood : ∀ x ∈ E, ∀ ℓ ∈ l, ∀ p ≤ W, (κ : Measure ℝ) (cell (ℓ + p) x) ≤
      ENNReal.ofReal (H * 2 ^ (-(t * p))) * (κ : Measure ℝ) (cell ℓ x))
    (hδ : ((2 : ℝ) ^ W)⁻¹ ≤ δ) (hδ₀ : δ ≤ δ₀) (hbig : 6 * (H / β) ≤ δ ^ (-η)) {c : ℝ}
    (hc : |c| = 2 * Real.pi / δ * 2 ^ l.sum) :
    ‖charP (l.map fun _ => μ) c‖ ≤ l.length * β + δ ^ (τ / 2 ^ l.length) := by
  have hκp := isProbabilityMeasure_of_mass hκ
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hHm : ∀ ℓ, MeasurableSet (heavy κ μ β ℓ) := measurableSet_heavy κ μ β
  have hμ1 : μ.mass ≤ 1 := by rw [← hκ]; exact mass_mono hle
  let M : ℕ → FiniteMeasure ℝ := fun ℓ => μ.restrict (heavy κ μ β ℓ)
  let N : ℕ → ℤ → FiniteMeasure ℝ := fun ℓ j => μ.restrict (heavy κ μ β ℓ ∩ cellk ℓ j)
  -- discard the light intervals
  have h1 := norm_charP_sub_le (fun _ : ℕ => μ) M (fun ℓ => μ.restrict (heavy κ μ β ℓ)ᶜ) (fun ℓ => by
    refine Subtype.ext ?_
    exact (Measure.restrict_add_restrict_compl (hHm ℓ)).symm) (fun _ => hμ1) (β := β) (fun ℓ => by
      have h3 : ((μ.restrict (heavy κ μ β ℓ)ᶜ).mass : ℝ≥0∞) ≤ ENNReal.ofReal β := by
        rw [FiniteMeasure.ennreal_mass, FiniteMeasure.restrict_measure_eq,
          Measure.restrict_apply_univ]
        exact measure_heavy_compl_le (κ : Measure ℝ) μ β ℓ
      have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
      rwa [ENNReal.toReal_ofReal hβ0.le] at h4) l c
  -- the heavy part
  have h2 : ‖charP (l.map M) c‖ ≤ δ ^ (τ / 2 ^ l.length) * massP (l.map M) := by
    have hsum : ∀ ℓ, (M ℓ : Measure ℝ) = Measure.sum fun j => (N ℓ j : Measure ℝ) := by
      intro ℓ
      change (μ : Measure ℝ).restrict (heavy κ μ β ℓ) =
        Measure.sum fun j => (μ : Measure ℝ).restrict _
      rw [← Measure.restrict_iUnion (fun i j hij => ((pairwise_disjoint_cellk ℓ) hij).mono
        inter_subset_right inter_subset_right) fun j => (hHm ℓ).inter (measurableSet_cellk ℓ j),
        ← inter_iUnion, iUnion_cellk, inter_univ]
    refine norm_charP_of_pieces M N hsum (c := c) l [] fun l' hl' => ?_
    rw [List.nil_append]
    by_cases hz : ∃ p ∈ l', (N p.1 p.2).mass = 0
    · obtain ⟨p, hp, hp0⟩ := hz
      have h0 : massP (l'.map fun p => N p.1 p.2) = 0 := by
        rw [massP, List.prod_eq_zero_iff, List.map_map]
        exact List.mem_map.2 ⟨p, hp, by simp [hp0]⟩
      refine (norm_charP_le _ _).trans (le_of_eq ?_)
      rw [h0, mul_zero]
    push Not at hz
    have hlen : l'.length = l.length := by rw [← hl', List.length_map]
    have hNP : l'.map (fun p => N p.1 p.2) =
        l'.map fun p => (N p.1 p.2).mass • normM (N p.1 p.2) := by
      refine List.map_congr_left fun p hp => ?_
      rw [normM, smul_smul, mul_inv_cancel₀ (hz p hp), one_smul]
    have hroot := decay_of_pieces ht0 ht1 l' (by
        intro h0; rw [h0] at hlen; exact hl (List.length_eq_zero_iff.1 hlen.symm)) (hlen ▸ hD)
      (fun p => normM (N p.1 p.2)) Prod.fst Prod.snd (fun p hp => mass_normM (hz p hp))
      (fun p hp => by
        rw [normM_apply (hz p hp), FiniteMeasure.restrict_measure_eq,
          Measure.restrict_apply (measurableSet_cellk _ _).compl]
        rw [show (cellk p.1 p.2)ᶜ ∩ (heavy κ μ β p.1 ∩ cellk p.1 p.2) = ∅ by
          ext; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false]; tauto]
        simp) (by rw [le_div_iff₀ hβ0]; linarith)
      (fun p hp => piece_cells hle hE hH hβ0 (fun x hx => hgood x hx p.1 (by
        rw [← hl']; exact List.mem_map.2 ⟨p, hp, rfl⟩)) (hz p hp)) hδ hδ₀ hbig (c := c)
      (by rw [hl']; exact hc)
    rw [hlen] at hroot
    rw [hNP, charP_smul, norm_mul, ← hNP, mul_comm]
    have e : ‖(((l'.map fun p => ((N p.1 p.2).mass : ℝ)).prod : ℝ) : ℂ)‖ =
        massP (l'.map fun p => N p.1 p.2) := by
      have : massP (l'.map fun p => N p.1 p.2) = (l'.map fun p => ((N p.1 p.2).mass : ℝ)).prod := by
        rw [massP, List.map_map]; rfl
      rw [← this, Complex.norm_real, Real.norm_of_nonneg (massP_nonneg _)]
    rw [e]
    exact mul_le_mul_of_nonneg_right hroot (massP_nonneg _)
  have h3 : massP (l.map M) ≤ 1 := massP_le_one fun ν hν => by
    obtain ⟨ℓ, -, rfl⟩ := List.mem_map.1 hν
    exact (mass_mono Measure.restrict_le_self).trans hμ1
  have h4 : δ ^ (τ / 2 ^ l.length) * massP (l.map M) ≤ δ ^ (τ / 2 ^ l.length) :=
    mul_le_of_le_one_right (Real.rpow_nonneg hδ0.le _) h3
  calc _ = ‖(charP (l.map fun _ => μ) c - charP (l.map M) c) + charP (l.map M) c‖ := by
        rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 (h2.trans h4))

end

end MauldinMatrixSubrings
