import Conjectures.MauldinMatrixSubrings.ClassUniform
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Almost every sample has a good pair of scales

Let `μ` be a probability measure in `ℝ^m` with mass `O(2^(-dℓ))` on dyadic cubes of level `ℓ`. At
resolution `n`, outside a set of mass `O(2^(-n))`, some coordinate of the sample has two suitable
levels below which the marginal masses decay at a definite rate.
-/

namespace MauldinMatrixSubrings

open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

/-! ### The combinatorial statement for one sample -/

theorem exists_pair_real {m S h G n : ℕ} (hm : 0 < m) (hS : 0 < S) (hh : 0 < h) (hn : 0 < n)
    (hG : G = 48 * S ^ 2 * h) {d : ℝ} (hd : 4 * m ≤ d * S) {y : Fin m → ℕ → ℝ}
    (hpos : ∀ i g, 0 < y i g) (h0 : ∀ i, ((2 : ℝ) ^ n)⁻¹ ≤ y i 0)
    (hstep : ∀ i, ∀ g < G, ((2 : ℝ) ^ n * 2 ^ n)⁻¹ * y i g ≤ y i (g + 1))
    (hprod : ((2 : ℝ) ^ n)⁻¹ * ∏ i, y i G ≤ 2 ^ n * 2 ^ (-(d * (G * n)))) :
    ∃ i a b, 12 * S * h ≤ a ∧ a + h ≤ b ∧ b ≤ a + 4 * S * h ∧ b + 12 * S * h ≤ G ∧
      ∀ g, g = a ∨ g = b → ∀ u, g + u ≤ G → y i (g + u) ≤ 2 ^ (-(2 / S * (u * n)) : ℝ) * y i g := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  set P : Fin m → ℕ → ℝ := fun i g => -Real.logb 2 (y i g) / n with hP
  have hy : ∀ i g, y i g = 2 ^ (-(P i g * n)) := by
    intro i g
    rw [hP]; simp only
    rw [div_mul_cancel₀ _ hn'.ne', neg_neg, Real.rpow_logb two_pos (by norm_num) (hpos i g)]
  have hpw : (2 : ℝ) ^ n = 2 ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
  have hle : ∀ {u v : ℝ}, (2 : ℝ) ^ u ≤ 2 ^ v → u ≤ v := fun h =>
    (Real.rpow_le_rpow_left_iff one_lt_two).1 h
  have hP0 : ∀ i, P i 0 ≤ 1 := by
    intro i
    have := h0 i
    rw [hy, hpw, ← Real.rpow_neg two_pos.le] at this
    have := hle this
    have h1 : P i 0 * n ≤ 1 * n := by linarith
    exact le_of_mul_le_mul_right h1 hn'
  have hPs : ∀ i, ∀ g < G, P i (g + 1) ≤ P i g + 2 := by
    intro i g hg
    have := hstep i g hg
    rw [hy, hy, hpw, ← Real.rpow_add two_pos, ← Real.rpow_neg two_pos.le,
      ← Real.rpow_add two_pos] at this
    have := hle this
    have h1 : P i (g + 1) * n ≤ (P i g + 2) * n := by linarith
    exact le_of_mul_le_mul_right h1 hn'
  have hPe : ∃ i, 4 / S * G - 2 ≤ P i G := by
    by_contra hcon
    push Not at hcon
    have h1 : ∏ i, y i G = 2 ^ (-((∑ i, P i G) * n)) := by
      simp_rw [hy]
      rw [← Real.rpow_sum_of_pos two_pos, Finset.sum_neg_distrib, Finset.sum_mul]
    rw [h1, hpw, ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos,
      ← Real.rpow_add two_pos] at hprod
    have h2 := hle hprod
    have h3 : (d * G - 2) * n ≤ (∑ i, P i G) * n := by linarith
    have h4 := le_of_mul_le_mul_right h3 hn'
    have h5 : ∑ i, P i G < ∑ _i : Fin m, (4 / S * G - 2 : ℝ) := by
      have : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      exact Finset.sum_lt_sum_of_nonempty this fun i _ => hcon i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
    have h6 : (m : ℝ) * (4 / S * G) ≤ d * G := by
      have : (m : ℝ) * (4 / S) ≤ d := by
        rw [mul_div_assoc', div_le_iff₀ hS']; linarith
      calc _ = (m : ℝ) * (4 / S) * G := by ring
        _ ≤ _ := by gcongr
    have h7 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  obtain ⟨i, hi⟩ := hPe
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6⟩ := exists_pair hS hh hG (hP0 i) (hPs i) hi
  refine ⟨i, a, b, h1, h2, h3, h4, fun g hg u hu => ?_⟩
  have hr : Rising S G (P i) g := by rcases hg with rfl | rfl <;> assumption
  rw [hy, hy, ← Real.rpow_add two_pos]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have := mul_le_mul_of_nonneg_right (hr u hu) hn'.le
  linarith

/-! ### Small exceptional sets on the line -/

theorem cellk_parent {ℓ n : ℕ} {j : ℤ} {y : ℝ} (hy : y ∈ cellk (ℓ + n) j) :
    y ∈ cellk ℓ (j / ((2 ^ n : ℕ) : ℤ)) := by
  have h : ⌊y * 2 ^ (ℓ + n)⌋ = j := hy
  change ⌊y * 2 ^ ℓ⌋ = _
  rw [← h, ← Int.floor_div_natCast]
  congr 1
  push_cast; rw [pow_add]; field_simp

theorem small_children (κ : Measure ℝ) [IsProbabilityMeasure κ] (ℓ n : ℕ) :
    κ {y | κ (cell (ℓ + n) y) < ENNReal.ofReal ((2 : ℝ) ^ n * 2 ^ n)⁻¹ * κ (cell ℓ y)} ≤
      ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ := by
  set N : ℕ := 2 ^ n with hN
  have : NeZero N := ⟨by positivity⟩
  set ε := ENNReal.ofReal ((2 : ℝ) ^ n * 2 ^ n)⁻¹ with hε
  set B := {y | κ (cell (ℓ + n) y) < ε * κ (cell ℓ y)} with hB
  calc κ B ≤ ∑' j, κ (B ∩ cellk (ℓ + n) j) := by
        have h : B ⊆ ⋃ j, B ∩ cellk (ℓ + n) j := fun y hy => mem_iUnion.2 ⟨_, hy, rfl⟩
        exact (measure_mono h).trans (measure_iUnion_le _)
    _ ≤ ∑' j : ℤ, ε * κ (cellk ℓ (j / (N : ℤ))) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        rcases (B ∩ cellk (ℓ + n) j).eq_empty_or_nonempty with h | ⟨y, hy, hyj⟩
        · rw [h]; simp
        · refine (measure_mono inter_subset_right).trans ?_
          have : κ (cell (ℓ + n) y) < ε * κ (cell ℓ y) := hy
          rw [cell_eq hyj, cell_eq (cellk_parent hyj)] at this
          exact this.le
    _ = ε * ∑' p : ℤ × Fin N, κ (cellk ℓ p.1) := by
        rw [ENNReal.tsum_mul_left, ← (Int.divModEquiv N).tsum_eq]
        rfl
    _ = ε * (N * ∑' j, κ (cellk ℓ j)) := by
        rw [ENNReal.tsum_prod (f := fun j (_ : Fin N) => κ (cellk ℓ j))]
        simp [ENNReal.tsum_mul_left, tsum_fintype]
    _ = _ := by
        rw [tsum_cellk, measure_univ, mul_one, hε, hN, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; push_cast; field_simp

theorem small_cells (κ : Measure ℝ) {L : ℕ} (hL : κ (Icc 1 L)ᶜ = 0) (ε : ℝ≥0∞) :
    κ {y | κ (cell 0 y) < ε} ≤ (L + 1) * ε := by
  calc κ {y | κ (cell 0 y) < ε} ≤ κ ((Icc 1 (L : ℝ))ᶜ ∪ ⋃ j ∈ Finset.range (L + 1),
        ({y | κ (cell 0 y) < ε} ∩ cellk 0 (j : ℤ))) := by
        refine measure_mono fun y hy => ?_
        by_cases h : y ∈ Icc 1 (L : ℝ)
        · right
          have h0 : 0 ≤ ⌊y⌋ := Int.floor_nonneg.2 (by linarith [h.1])
          have h1 : ⌊y⌋ ≤ L := by
            have := Int.floor_le_floor h.2
            simpa using this
          refine mem_iUnion₂.2 ⟨⌊y⌋.toNat, Finset.mem_range.2 (by omega), hy, ?_⟩
          change ⌊y * 2 ^ 0⌋ = _
          rw [Int.toNat_of_nonneg h0]; simp
        · exact Or.inl h
    _ ≤ 0 + ∑ _j ∈ Finset.range (L + 1), ε := by
        refine (measure_union_le _ _).trans (add_le_add hL.le ((measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)))
        rcases ({y | κ (cell 0 y) < ε} ∩ cellk 0 (j : ℤ)).eq_empty_or_nonempty with h | ⟨y, hy, hyj⟩
        · rw [h]; simp
        · refine (measure_mono inter_subset_right).trans ?_
          have : κ (cell 0 y) < ε := hy
          rw [cell_eq hyj] at this
          exact this.le
    _ = _ := by simp

/-! ### Samples in `ℝ^m` -/

variable {m : ℕ}

theorem cset_eq_pi (ℓ : ℕ) (k : Fin m → ℤ) : cset (ℓ, k) = univ.pi fun i => cellk ℓ (k i) := by
  ext x
  simp only [cset, idx, cellk, Set.mem_pi, mem_univ, true_implies, funext_iff, Set.mem_ofPred_eq]

theorem measurableSet_cset (ℓ : ℕ) (k : Fin m → ℤ) : MeasurableSet (cset (ℓ, k)) := by
  rw [cset_eq_pi]; exact MeasurableSet.univ_pi fun i => measurableSet_cellk _ _

/-- The coordinate marginals. -/
def marg (μ : FiniteMeasure (Fin m → ℝ)) (i : Fin m) : FiniteMeasure ℝ :=
  ⟨(μ : Measure (Fin m → ℝ)).map fun x => x i, inferInstance⟩

theorem marg_apply (μ : FiniteMeasure (Fin m → ℝ)) (i : Fin m) {S : Set ℝ} (hS : MeasurableSet S) :
    (marg μ i : Measure ℝ) S = (μ : Measure (Fin m → ℝ)) {x | x i ∈ S} :=
  Measure.map_apply (measurable_pi_apply i) hS

theorem mass_marg (μ : FiniteMeasure (Fin m → ℝ)) (i : Fin m) : (marg μ i).mass = μ.mass := by
  rw [← ENNReal.coe_inj, FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass,
    marg_apply μ i MeasurableSet.univ]
  simp

/-- Cubes are compared with the product of the marginals. -/
theorem small_joint (μ : Measure (Fin m → ℝ)) (κ : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (κ i)] (ℓ : ℕ) (ε : ℝ≥0∞) :
    μ {x | μ (cset (ℓ, idx ℓ x)) < ε * ∏ i, κ i (cell ℓ (x i))} ≤ ε := by
  set B := {x | μ (cset (ℓ, idx ℓ x)) < ε * ∏ i, κ i (cell ℓ (x i))} with hB
  have hdisj : Pairwise (Function.onFun Disjoint fun k : Fin m → ℤ => cset (ℓ, k)) := by
    intro k k' hkk
    refine Set.disjoint_left.2 fun x hx hx' => hkk ?_
    exact (show idx ℓ x = k from hx).symm.trans hx'
  have hcov : B ⊆ ⋃ k : Fin m → ℤ, B ∩ cset (ℓ, k) := fun x hx => mem_iUnion.2 ⟨idx ℓ x, hx, rfl⟩
  calc μ B ≤ ∑' k : Fin m → ℤ, μ (B ∩ cset (ℓ, k)) :=
        (measure_mono hcov).trans (measure_iUnion_le _)
    _ ≤ ∑' k : Fin m → ℤ, ε * Measure.pi κ (cset (ℓ, k)) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        rcases (B ∩ cset (ℓ, k)).eq_empty_or_nonempty with h | ⟨x, hx, hxk⟩
        · rw [h]; simp
        · refine (measure_mono inter_subset_right).trans ?_
          have h1 : μ (cset (ℓ, idx ℓ x)) < ε * ∏ i, κ i (cell ℓ (x i)) := hx
          have h2 : idx ℓ x = k := hxk
          rw [h2] at h1
          refine h1.le.trans (le_of_eq ?_)
          rw [cset_eq_pi ℓ k, Measure.pi_pi, ← h2]
          rfl
    _ = ε * Measure.pi κ (⋃ k, cset (ℓ, k)) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion hdisj fun k => measurableSet_cset _ _]
    _ ≤ ε * 1 := by gcongr; exact prob_le_one
    _ = ε := mul_one _

/-- Points of the line below whose level `a n` interval the masses decay at rate `2/S`. -/
def goodSet (κ : Measure ℝ) (S h n a : ℕ) : Set ℝ :=
  {y | ∀ p ≤ 12 * S * h * n, κ (cell (a * n + p) y) ≤
    ENNReal.ofReal (2 ^ n * 2 ^ (-(2 / S * p) : ℝ)) * κ (cell (a * n) y)}

theorem measurableSet_goodSet (κ : Measure ℝ) (S h n a : ℕ) :
    MeasurableSet (goodSet κ S h n a) := by
  have : goodSet κ S h n a = ⋂ p ∈ Iic (12 * S * h * n), {y | κ (cell (a * n + p) y) ≤
      ENNReal.ofReal (2 ^ n * 2 ^ (-(2 / S * p) : ℝ)) * κ (cell (a * n) y)} := by
    ext y; simp [goodSet]
  rw [this]
  exact MeasurableSet.biInter (to_countable _) fun p _ =>
    measurableSet_le (measurable_cell κ _) ((measurable_cell κ _).const_mul _)

/-- The exceptional samples have summable mass. -/
theorem retention {S h G n L : ℕ} (hm : 0 < m) (hS : 2 ≤ S) (hh : 0 < h) (hn : 0 < n)
    (hG : G = 48 * S ^ 2 * h) {d : ℝ} (hd : 4 * m ≤ d * S) {μ : FiniteMeasure (Fin m → ℝ)}
    (hμ : μ.mass = 1) (hsupp : ∀ i, (marg μ i : Measure ℝ) (Icc 1 (L : ℝ))ᶜ = 0)
    (hball : ∀ q : Cube (Fin m), (μ : Measure (Fin m → ℝ)) (cset q) ≤ ENNReal.ofReal (2 ^ n) * wt d q.1) :
    (μ : Measure (Fin m → ℝ)) {x | ¬∃ i a b, 12 * S * h ≤ a ∧ a + h ≤ b ∧ b ≤ a + 4 * S * h ∧
      b + 12 * S * h ≤ G ∧ x i ∈ goodSet (marg μ i) S h n a ∧ x i ∈ goodSet (marg μ i) S h n b} ≤
      (m * (L + 1) + m * G + 1) * ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ := by
  have hμp : IsProbabilityMeasure (μ : Measure (Fin m → ℝ)) :=
    ⟨by rw [← FiniteMeasure.ennreal_mass, hμ]; rfl⟩
  have hκp : ∀ i, IsProbabilityMeasure (marg μ i : Measure ℝ) := fun i =>
    isProbabilityMeasure_of_mass ((mass_marg μ i).trans hμ)
  set κ : Fin m → Measure ℝ := fun i => marg μ i with hκ
  set ε := ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ with hε
  set B₁ : Fin m → Set (Fin m → ℝ) := fun i => {x | x i ∈ {y | κ i (cell 0 y) < ε}} with hB₁
  set B₂ : Fin m → ℕ → Set (Fin m → ℝ) := fun i g => {x | x i ∈ {y | κ i (cell (g * n + n) y) <
    ENNReal.ofReal ((2 : ℝ) ^ n * 2 ^ n)⁻¹ * κ i (cell (g * n) y)}} with hB₂
  set B₃ : Set (Fin m → ℝ) := {x | (μ : Measure (Fin m → ℝ)) (cset (G * n, idx (G * n) x)) <
    ε * ∏ i, κ i (cell (G * n) (x i))} with hB₃
  have m₁ : ∀ i, (μ : Measure (Fin m → ℝ)) (B₁ i) ≤ (L + 1) * ε := fun i => by
    rw [hB₁]; simp only
    rw [← marg_apply μ i (measurableSet_lt (measurable_cell _ _) measurable_const)]
    exact small_cells _ (hsupp i) ε
  have m₂ : ∀ i g, (μ : Measure (Fin m → ℝ)) (B₂ i g) ≤ ε := fun i g => by
    rw [hB₂]; simp only
    rw [← marg_apply μ i (measurableSet_lt (measurable_cell _ _)
      ((measurable_cell _ _).const_mul _))]
    exact small_children _ _ _
  have m₃ : (μ : Measure (Fin m → ℝ)) B₃ ≤ ε := small_joint _ κ _ ε
  refine (measure_mono (t := (⋃ i, B₁ i) ∪ (⋃ i, ⋃ g ∈ Finset.range G, B₂ i g) ∪ B₃) ?_).trans ?_
  · intro x hx
    by_contra hcon
    refine hx ?_
    simp only [mem_union, mem_iUnion, not_or, not_exists, Finset.mem_range] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    replace h1 : ∀ i, ε ≤ κ i (cell 0 (x i)) := fun i => not_lt.1 (h1 i)
    replace h2 : ∀ i, ∀ g < G, ENNReal.ofReal ((2 : ℝ) ^ n * 2 ^ n)⁻¹ * κ i (cell (g * n) (x i)) ≤
      κ i (cell (g * n + n) (x i)) := fun i g hg => not_lt.1 (h2 i g hg)
    replace h3 : ε * ∏ i, κ i (cell (G * n) (x i)) ≤
        (μ : Measure (Fin m → ℝ)) (cset (G * n, idx (G * n) x)) := not_lt.1 h3
    -- real masses; levels beyond `G` are not used
    set y : Fin m → ℕ → ℝ := fun i g => if g ≤ G then (κ i (cell (g * n) (x i))).toReal else 1 with hy
    have hyG : ∀ i g, g ≤ G → y i g = (κ i (cell (g * n) (x i))).toReal := fun i g hg => by
      simp [hy, hg]
    have hfin : ∀ i ℓ, κ i (cell ℓ (x i)) ≠ ∞ := fun i ℓ => measure_ne_top _ _
    have ypos : ∀ i, ∀ g ≤ G, 0 < κ i (cell (g * n) (x i)) := by
      intro i g
      induction g with
      | zero =>
        intro _
        rw [zero_mul]
        exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by positivity)) (h1 i)
      | succ g ih =>
        intro hg
        rw [add_mul, one_mul]
        refine lt_of_lt_of_le ?_ (h2 i g hg)
        exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' (ih (by omega)).ne'
    obtain ⟨i, a, b, k1, k2, k3, k4, k5⟩ := exists_pair_real (y := y) (d := d) hm (by omega) hh hn hG
      hd (fun i g => by
        by_cases hg : g ≤ G
        · rw [hyG i g hg]; exact ENNReal.toReal_pos (ypos i g hg).ne' (hfin _ _)
        · simp [hy, hg]) (fun i => by
        rw [hyG i 0 (Nat.zero_le _), zero_mul, ← ENNReal.ofReal_le_iff_le_toReal (hfin _ _)]
        exact h1 i) (fun i g hg => by
        rw [hyG i g hg.le, hyG i (g + 1) hg, add_mul, one_mul]
        have := ENNReal.toReal_mono (hfin _ _) (h2 i g hg)
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this) (by
        have h4 := ENNReal.toReal_mono (by finiteness [wt_ne_top d (G * n)])
          (h3.trans (hball (G * n, idx (G * n) x)))
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_prod,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), wt,
          ENNReal.toReal_ofReal (by positivity)] at h4
        simp_rw [hyG _ G le_rfl]
        push_cast at h4
        exact h4)
    have key : ∀ g, g = a ∨ g = b → x i ∈ goodSet (κ i) S h n g := by
      intro g hg p hp
      have hgG : g + 12 * S * h ≤ G := by omega
      set u := p / n with hu
      have hu1 : u ≤ 12 * S * h := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hp)
      have hu2 := Nat.div_add_mod p n
      have hu3 := Nat.mod_lt p hn
      rw [← hu] at hu2
      have h5 := k5 g hg u (by omega)
      rw [hyG i _ (by omega), hyG i _ (by omega)] at h5
      have h6 : κ i (cell ((g + u) * n) (x i)) ≤
          ENNReal.ofReal (2 ^ (-(2 / S * (u * n)) : ℝ)) * κ i (cell (g * n) (x i)) := by
        rw [← ENNReal.ofReal_toReal (hfin i ((g + u) * n)), ← ENNReal.ofReal_toReal (hfin i (g * n)),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal h5
      have h7 : cell (g * n + p) (x i) ⊆ cell ((g + u) * n) (x i) := by
        obtain ⟨r, hr⟩ : ∃ r, g * n + p = (g + u) * n + r := ⟨p % n, by
          calc g * n + p = g * n + (n * u + p % n) := by rw [hu2]
            _ = _ := by ring⟩
        rw [hr]
        intro z hz
        have h8 := cellk_parent (y := x i) (ℓ := (g + u) * n) (n := r) rfl
        have h9 := cellk_parent hz
        rw [cell, show ⌊x i * 2 ^ ((g + u) * n)⌋ = _ from h8]
        exact h9
      refine (measure_mono h7).trans (h6.trans ?_)
      gcongr
      rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hSr : (2 : ℝ) ≤ S := by exact_mod_cast hS
      have h2S : (2 : ℝ) / S ≤ 1 := by rw [div_le_one (by linarith)]; exact hSr
      have h2S' : (0 : ℝ) ≤ 2 / S := by positivity
      have hp' : (p : ℝ) ≤ u * n + n := by
        have : p ≤ u * n + n := by rw [← hu2]; nlinarith
        exact_mod_cast this
      have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
      nlinarith [mul_le_mul_of_nonneg_left hp' h2S']
    exact ⟨i, a, b, k1, k2, k3, k4, key a (Or.inl rfl), key b (Or.inr rfl)⟩
  · calc _ ≤ ∑ i : Fin m, (L + 1) * ε + ∑ _i : Fin m, ∑ _g ∈ Finset.range G, ε + ε := by
          refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
            (add_le_add ?_ ?_)) m₃)
          · exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => m₁ i)
          · refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun g _ => m₂ i g)
      _ = _ := by simp; ring

end

end MauldinMatrixSubrings
