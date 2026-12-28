import Conjectures.CompactPerfectSetSquare.SelfConsistent
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The local inequality is impossible

`false_of_local_inequality` is the final part of the written proof (Section 3) together with the
count of bad cells (5), for an arbitrary countable partition into cells. `atom_bound` bounds the
atoms of a self-consistent measure.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace CompactPerfectSetSquare

variable {X Q : Type*} [MeasurableSpace X] [MeasurableSpace Q]

/-- The self-consistency relation (2) with `κ = 1 / 32`. The measure `ν'` lives on `Q`, its image
under `i` is `ν`, and its image under `H` is `(1 - κ) ν ⊗ ν + κ μ ⊗ μ`. -/
def SelfConsistent (i : Q → X) (H : Q → X × X) (μ : Measure X) (ν' : Measure Q) : Prop :=
  ν'.map H = ENNReal.ofReal (1 - 1 / 32) • (ν'.map i).prod (ν'.map i) +
    ENNReal.ofReal (1 / 32) • μ.prod μ

/-- If all atoms of `μ` have mass at most `m`, then the atoms of `ν` have mass at most `a`
for some `a ∈ [0, 1]` with `a ≤ (31 / 32) a² + (1 / 32) m²`. The proof takes for `a` the supremum of
the masses. -/
lemma atom_bound [MeasurableSingletonClass X] {i : Q → X} {H : Q → X × X}
    (hi : Measurable i) (hinj : Function.Injective i) (hH : Measurable H)
    {μ : Measure X} [IsProbabilityMeasure μ] {ν' : Measure Q} [IsProbabilityMeasure ν']
    (hν : SelfConsistent i H μ ν') {m : ℝ} (hm : ∀ x, μ.real {x} ≤ m) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ (∀ x, (ν'.map i).real {x} ≤ a) ∧
      a ≤ 31 / 32 * a ^ 2 + 1 / 32 * m ^ 2 := by
  have : Nonempty X := μ.nonempty_of_neZero
  set ν := ν'.map i
  have hbdd : BddAbove (range fun x ↦ ν.real {x}) := ⟨1, by
    rintro _ ⟨x, rfl⟩; exact measureReal_le_one⟩
  have hle : ∀ x, ν.real {x} ≤ ⨆ x, ν.real {x} := fun x ↦ le_ciSup hbdd x
  have h0 : 0 ≤ ⨆ x, ν.real {x} := Real.iSup_nonneg fun x ↦ measureReal_nonneg
  refine ⟨⨆ x, ν.real {x}, h0, ciSup_le fun x ↦ measureReal_le_one, hle, ciSup_le fun x ↦ ?_⟩
  by_cases hx : ν.real {x} = 0
  · rw [hx]; positivity
  have hne : (i ⁻¹' {x}).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hx (by simp only [ν]; rw [map_measureReal_apply hi (measurableSet_singleton x), h]; simp)
  obtain ⟨q, hq⟩ := hne
  have hsub : i ⁻¹' {x} ⊆ H ⁻¹' ({(H q).1} ×ˢ {(H q).2}) := by
    intro s hs
    have : s = q := hinj (hs.trans hq.symm)
    subst this
    simp
  have h1 : ν.real {x} ≤ (ν'.map H).real ({(H q).1} ×ˢ {(H q).2}) := by
    simp only [ν]
    rw [map_measureReal_apply hi (measurableSet_singleton x),
      map_measureReal_apply hH ((measurableSet_singleton _).prod (measurableSet_singleton _))]
    exact measureReal_mono hsub
  have h2 : (ν'.map H).real ({(H q).1} ×ˢ {(H q).2}) =
      31 / 32 * (ν.real {(H q).1} * ν.real {(H q).2}) +
        1 / 32 * (μ.real {(H q).1} * μ.real {(H q).2}) := by
    have hν2 : ν'.map H = ENNReal.ofReal (1 - 1 / 32) • ν.prod ν +
        ENNReal.ofReal (1 / 32) • μ.prod μ := hν
    have f1 := (ν.prod ν).smul_finite (c := ENNReal.ofReal (1 - 1 / 32)) ENNReal.ofReal_ne_top
    have f2 := (μ.prod μ).smul_finite (c := ENNReal.ofReal (1 / 32)) ENNReal.ofReal_ne_top
    rw [hν2, measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
      measureReal_ennreal_smul_apply,
      measureReal_ennreal_smul_apply, measureReal_prod_prod, measureReal_prod_prod,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [h2] at h1
  have h3 := mul_le_mul (hle (H q).1) (hle (H q).2) measureReal_nonneg h0
  have h4 := mul_le_mul (hm (H q).1) (hm (H q).2) measureReal_nonneg
    (measureReal_nonneg.trans (hm (H q).1))
  nlinarith

/-- **The contradiction** (Section 3 of the written proof). Let `c` be a countable partition of
`X` into cells and let `U x` be the `ν`-mass of the cell of `x`. There is no bound
`U (i q) ≤ b (cells of H q)`, valid for `q` outside a set of mass `1 / 32`, by a function `b` whose
sum over all pairs of cells is at most `R`, if every cell has mass at most `1 / (64 R)`. -/
theorem false_of_local_inequality {G : Type*} [Countable G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {i : Q → X} {H : Q → X × X}
    (hi : Measurable i) (hH : Measurable H)
    {μ : Measure X} [IsProbabilityMeasure μ] {ν' : Measure Q} [IsProbabilityMeasure ν']
    (hν : SelfConsistent i H μ ν') {c : X → G} (hc : Measurable c)
    {b : G × G → ℝ≥0∞} {R : ℝ≥0∞} (hR1 : 1 ≤ R) (hR : R ≠ ∞) (hb : ∑' k, b k ≤ R)
    {E : Set Q} (hE : ν' E ≤ 1 / 32)
    (hloc : ∀ q ∉ E, ν'.map i (c ⁻¹' {c (i q)}) ≤ b (c (H q).1, c (H q).2))
    (hu : ∀ g, 32 * R * ν'.map i (c ⁻¹' {g}) ≤ 1 / 2) : False := by
  set ν := ν'.map i
  let V : G → ℝ≥0∞ := fun g ↦ ν (c ⁻¹' {g})
  let T : ℝ≥0∞ → Set X := fun θ ↦ {x | θ ≤ V (c x)}
  have hT : ∀ θ, MeasurableSet (T θ) := fun θ ↦ hc ((to_countable {g | θ ≤ V g}).measurableSet)
  let Bad : Set (G × G) := {k | 32 * R * (V k.1 * V k.2) < b k}
  let c2 : X × X → G × G := fun z ↦ (c z.1, c z.2)
  have hc2 : Measurable c2 := (hc.comp measurable_fst).prodMk (hc.comp measurable_snd)
  have hR0 : R ≠ 0 := (zero_lt_one.trans_le hR1).ne'
  -- the bad cells (5)
  have hbad : ν.prod ν (c2 ⁻¹' Bad) ≤ 1 / 32 := by
    have e1 : c2 ⁻¹' Bad = ⋃ k ∈ Bad, c2 ⁻¹' {k} := by ext z; simp
    have e2 : ∀ k : G × G, ν.prod ν (c2 ⁻¹' {k}) = V k.1 * V k.2 := by
      intro k
      rw [← Measure.prod_prod]
      congr 1
      ext z
      simp [c2, Prod.ext_iff]
    have e3 : ν.prod ν (c2 ⁻¹' Bad) ≤ ∑' k : Bad, V k.1.1 * V k.1.2 := by
      rw [e1]
      refine (measure_biUnion_le _ (to_countable Bad) _).trans (le_of_eq ?_)
      exact tsum_congr fun k ↦ e2 _
    have e4 : 32 * R * ν.prod ν (c2 ⁻¹' Bad) ≤ R := by
      calc _ ≤ 32 * R * ∑' k : Bad, V k.1.1 * V k.1.2 := by gcongr
        _ = ∑' k : Bad, 32 * R * (V k.1.1 * V k.1.2) := ENNReal.tsum_mul_left.symm
        _ ≤ ∑' k : Bad, b k := ENNReal.tsum_le_tsum fun k ↦ k.2.le
        _ ≤ ∑' k, b k := ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _
        _ ≤ R := hb
    rw [mul_comm (32 : ℝ≥0∞) R, mul_assoc] at e4
    have e5 : 32 * ν.prod ν (c2 ⁻¹' Bad) ≤ 1 :=
      (ENNReal.mul_le_mul_iff_right hR0 hR).1 (by rwa [mul_one])
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
    exact e5
  -- Lemma 2
  have hstep : ∀ θ, ν (T θ) ≤ 3 / 32 + ν (T (2 * θ)) ^ 2 := by
    intro θ
    have hsub : i ⁻¹' T θ ⊆ E ∪ H ⁻¹' (T (2 * θ) ×ˢ T (2 * θ) ∪ c2 ⁻¹' Bad) := by
      intro q hq
      by_cases hqE : q ∈ E
      · exact Or.inl hqE
      by_cases hqB : c2 (H q) ∈ Bad
      · exact Or.inr (Or.inr hqB)
      refine Or.inr (Or.inl ?_)
      have h1 : θ ≤ 32 * R * (V (c (H q).1) * V (c (H q).2)) :=
        (show θ ≤ V (c (i q)) from hq).trans ((hloc q hqE).trans (not_lt.1 hqB))
      have half : ∀ x y : ℝ≥0∞, 32 * R * x ≤ 1 / 2 → θ ≤ 32 * R * x * y → 2 * θ ≤ y := by
        intro x y hx hy
        calc 2 * θ ≤ 2 * (1 / 2 * y) := by gcongr; exact hy.trans (by gcongr)
          _ = y := by
            rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
      refine ⟨half _ _ (hu (c (H q).2)) ?_, half _ _ (hu (c (H q).1)) ?_⟩
      · rw [mul_assoc, mul_comm (ν _)]; exact h1
      · rw [mul_assoc]; exact h1
    have hmeas : MeasurableSet (T (2 * θ) ×ˢ T (2 * θ) ∪ c2 ⁻¹' Bad) :=
      ((hT _).prod (hT _)).union (hc2 (to_countable Bad).measurableSet)
    have hlam : ∀ W, ν'.map H W ≤ ν.prod ν W + 1 / 32 := by
      intro W
      rw [hν, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
      refine add_le_add (mul_le_of_le_one_left zero_le ?_) ?_
      · rw [ENNReal.ofReal_le_one]; norm_num
      · refine (mul_le_of_le_one_right zero_le prob_le_one).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    calc ν (T θ) = ν' (i ⁻¹' T θ) := Measure.map_apply hi (hT θ)
      _ ≤ ν' E + ν' (H ⁻¹' (T (2 * θ) ×ˢ T (2 * θ) ∪ c2 ⁻¹' Bad)) :=
        (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ 1 / 32 + ((ν (T (2 * θ)) * ν (T (2 * θ)) + 1 / 32) + 1 / 32) := by
        rw [← Measure.map_apply hH hmeas]
        refine add_le_add hE ((hlam _).trans ?_)
        gcongr
        refine (measure_union_le _ _).trans ?_
        rw [Measure.prod_prod]
        gcongr
      _ = 3 / 32 + ν (T (2 * θ)) ^ 2 := by
        rw [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, ENNReal.add_div, ENNReal.add_div]
        ring
  have hind : ∀ j : ℕ, ν (T (2⁻¹ ^ j)) ≤ 1 / 8 := by
    intro j
    induction j with
    | zero =>
      have : T (2⁻¹ ^ 0) = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx ↦ ?_
        have h1 : (1 : ℝ≥0∞) ≤ V (c x) := by simpa [T] using hx
        have h2 : (1 : ℝ≥0∞) ≤ 1 / 2 := by
          calc (1 : ℝ≥0∞) = 1 * 1 * 1 := by simp
            _ ≤ 32 * R * V (c x) := by gcongr; norm_num
            _ ≤ 1 / 2 := hu _
        norm_num at h2
      rw [this, measure_empty]
      exact zero_le
    | succ j ih =>
      have e : (2 : ℝ≥0∞) * 2⁻¹ ^ (j + 1) = 2⁻¹ ^ j := by
        rw [pow_succ, mul_comm, mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
      have h := hstep (2⁻¹ ^ (j + 1))
      rw [e] at h
      refine h.trans ((add_le_add_right (pow_le_pow_left' ih 2) _).trans ?_)
      rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
        ENNReal.toReal_add (by finiteness) (by finiteness)]
      simp
      norm_num
  have hzero : ν {x | V (c x) = 0} = 0 := by
    have e1 : {x | V (c x) = 0} = ⋃ g ∈ {g | V g = 0}, c ⁻¹' {g} := by ext x; simp
    rw [e1]
    exact (measure_biUnion_null_iff (to_countable _)).2 fun g hg ↦ hg
  have hcover : (univ : Set X) ⊆ {x | V (c x) = 0} ∪ ⋃ j : ℕ, T (2⁻¹ ^ j) := by
    intro x _
    by_cases hx : V (c x) = 0
    · exact Or.inl hx
    · obtain ⟨j, hj⟩ := ENNReal.exists_inv_two_pow_lt hx
      exact Or.inr (mem_iUnion.2 ⟨j, hj.le⟩)
  have hmono : Monotone fun j : ℕ ↦ T (2⁻¹ ^ j) := by
    intro j k hjk x hx
    exact (pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.2 one_le_two) hjk).trans hx
  have hfin : (1 : ℝ≥0∞) ≤ 1 / 8 := by
    calc (1 : ℝ≥0∞) = ν univ := measure_univ.symm
      _ ≤ ν {x | V (c x) = 0} + ν (⋃ j : ℕ, T (2⁻¹ ^ j)) :=
        (measure_mono hcover).trans (measure_union_le _ _)
      _ ≤ 1 / 8 := by
        rw [hzero, zero_add, hmono.measure_iUnion]
        exact iSup_le hind
  norm_num at hfin

end CompactPerfectSetSquare
