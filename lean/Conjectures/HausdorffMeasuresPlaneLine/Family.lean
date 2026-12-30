import Conjectures.HausdorffMeasuresPlaneLine.Grid
import Conjectures.HausdorffMeasuresPlaneLine.Shift
import Mathlib.Probability.Kernel.Representation
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Families of blocks and one random step

One level of the construction consists of finitely many disjoint blocks of equal area, each in one
dyadic square, together with the rests of the squares. A random step chooses a label, then a row
with probability proportional to the area of the current piece in the labelled square of that row,
and then a piece of the new square with probability proportional to its area.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal unitInterval

namespace HausdorffMeasuresPlaneLine

/-- A finite family of blocks `set p`, `p < K`, of area `π m² / 4`. -/
structure Fam where
  /-- the number of blocks -/
  K : ℕ
  /-- the blocks -/
  set : ℕ → Set ℂ
  /-- the diameter of a disc of the same area -/
  m : ℝ

/-- The conditions on a family in the squares of order `n`. The rest of every square has at least
the area `r` and at least the area of a block. -/
structure Fam.Valid (F : Fam) (n : ℕ) (r : ℝ) : Prop where
  meas : ∀ p < F.K, MeasurableSet (F.set p)
  disj : ∀ p < F.K, ∀ q < F.K, p ≠ q → Disjoint (F.set p) (F.set q)
  sub : ∀ p < F.K, ∃ c ∈ cells n, F.set p ⊆ cell n c
  area : ∀ p < F.K, ar (F.set p) = Real.pi / 4 * F.m ^ 2
  m_pos : 0 < F.m
  rest : ∀ c ∈ cells n, r ≤ ar (cell n c \ ⋃ p ∈ Finset.range F.K, F.set p)
  rest' : ∀ c ∈ cells n, Real.pi / 4 * F.m ^ 2 ≤ ar (cell n c \ ⋃ p ∈ Finset.range F.K, F.set p)

/-- The pieces of the square `c`: the traces of the blocks and, for the index `K`, the rest. -/
def Fam.piece (F : Fam) (n : ℕ) (c : ℕ × ℕ) (p : ℕ) : Set ℂ :=
  cell n c ∩ {x | if p < F.K then x ∈ F.set p else x ∉ ⋃ q ∈ Finset.range F.K, F.set q}

variable {F : Fam} {n : ℕ} {r : ℝ}

theorem Fam.piece_subset (c : ℕ × ℕ) (p : ℕ) : F.piece n c p ⊆ cell n c := inter_subset_left

theorem Fam.piece_of_lt {c : ℕ × ℕ} {p : ℕ} (hp : p < F.K) :
    F.piece n c p = cell n c ∩ F.set p := by simp [piece, hp]

theorem Fam.piece_rest {c : ℕ × ℕ} :
    F.piece n c F.K = cell n c \ ⋃ q ∈ Finset.range F.K, F.set q := by
  ext x; simp [piece]

theorem Fam.piece_finite (c : ℕ × ℕ) (p : ℕ) : volume (F.piece n c p) ≠ ∞ :=
  ne_top_of_le_ne_top (volume_cell_ne_top n c) (measure_mono (Fam.piece_subset c p))

theorem Fam.Valid.measurableSet_piece (hF : F.Valid n r) {c : ℕ × ℕ} {p : ℕ} (hp : p ≤ F.K) :
    MeasurableSet (F.piece n c p) := by
  rcases hp.lt_or_eq with h | rfl
  · rw [piece_of_lt h]; exact (measurableSet_cell n c).inter (hF.meas p h)
  · rw [piece_rest]
    exact (measurableSet_cell n c).diff
      (Finset.measurableSet_biUnion _ fun q hq => hF.meas q (Finset.mem_range.1 hq))

theorem Fam.Valid.sum_piece (hF : F.Valid n r) (c : ℕ × ℕ) {A : Set ℂ} (hA : MeasurableSet A) :
    ∑ p ∈ Finset.range (F.K + 1), ar (A ∩ F.piece n c p) = ar (A ∩ cell n c) := by
  have hdisj : ((Finset.range (F.K + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun p => A ∩ F.piece n c p := by
    have key : ∀ p q, p < q → q < F.K + 1 →
        Disjoint (A ∩ F.piece n c p) (A ∩ F.piece n c q) := by
      intro p q hpq hq
      have hp : p < F.K := by omega
      refine Disjoint.mono inter_subset_right inter_subset_right ?_
      rcases (Nat.lt_succ_iff.1 hq).lt_or_eq with h | rfl
      · rw [piece_of_lt hp, piece_of_lt h]
        exact (hF.disj p hp q h hpq.ne).mono inter_subset_right inter_subset_right
      · rw [piece_of_lt hp, piece_rest]
        refine Set.disjoint_left.2 fun x hx hy => hy.2 ?_
        exact mem_iUnion₂.2 ⟨p, Finset.mem_range.2 hp, hx.2⟩
    intro p hp q hq hpq
    rcases lt_or_gt_of_ne hpq with h | h
    · exact key p q h (Finset.mem_range.1 hq)
    · exact (key q p h (Finset.mem_range.1 hp)).symm
  have hU : A ∩ cell n c = ⋃ p ∈ Finset.range (F.K + 1), A ∩ F.piece n c p := by
    ext x
    simp only [mem_iUnion₂, mem_inter_iff]
    constructor
    · rintro ⟨hxA, hxc⟩
      by_cases h : x ∈ ⋃ q ∈ Finset.range F.K, F.set q
      · obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 h
        have hp' := Finset.mem_range.1 hp
        exact ⟨p, Finset.mem_range.2 (by omega), hxA, by rw [piece_of_lt hp']; exact ⟨hxc, hx⟩⟩
      · exact ⟨F.K, Finset.mem_range.2 (by omega), hxA, by rw [piece_rest]; exact ⟨hxc, h⟩⟩
    · rintro ⟨p, -, h1, h2⟩; exact ⟨h1, piece_subset c p h2⟩
  rw [hU, ar, measureReal_biUnion_finset hdisj
    (fun p hp => hA.inter (hF.measurableSet_piece (Nat.lt_succ_iff.1 (Finset.mem_range.1 hp))))
    fun p _ => ne_top_of_le_ne_top (piece_finite c p) (measure_mono inter_subset_right)]
  rfl

theorem Fam.Valid.sum_piece' (hF : F.Valid n r) (c : ℕ × ℕ) :
    ∑ p ∈ Finset.range (F.K + 1), ar (F.piece n c p) = ar (cell n c) := by
  simpa using hF.sum_piece c MeasurableSet.univ

/-- A piece of positive area is a block or a rest. -/
theorem Fam.Valid.piece_eq (hF : F.Valid n r) {c : ℕ × ℕ} {p : ℕ} (hp : p < F.K)
    (h : 0 < ar (F.piece n c p)) : F.piece n c p = F.set p := by
  rw [piece_of_lt hp] at h ⊢
  obtain ⟨d, -, hd⟩ := hF.sub p hp
  by_cases hcd : c = d
  · subst hcd; exact inter_eq_right.2 hd
  · have : cell n c ∩ F.set p = ∅ :=
      ((cell_disjoint hcd).mono_right hd).inter_eq
    rw [this] at h; simp [ar] at h

/-- Pieces of positive area have at least the area of a block. -/
theorem Fam.Valid.le_area (hF : F.Valid n r) {c : ℕ × ℕ} (hc : c ∈ cells n) {p : ℕ}
    (hp : p ≤ F.K) (h : 0 < ar (F.piece n c p)) :
    Real.pi / 4 * F.m ^ 2 ≤ ar (F.piece n c p) := by
  rcases hp.lt_or_eq with h' | rfl
  · rw [hF.piece_eq h' h, hF.area p h']
  · rw [piece_rest]; exact hF.rest' c hc

/-! ### Children of a square -/

/-- The square in column `k` and row `l` of the square `c`, which is divided into `b × b`
squares. -/
def child (b : ℕ) (c : ℕ × ℕ) (k l : ℕ) : ℕ × ℕ := (b * c.1 + k, b * c.2 + l)

theorem child_mem_cells {d : ℕ} {c : ℕ × ℕ} (hc : c ∈ cells n) {k l : ℕ} (hk : k < 2 ^ d)
    (hl : l < 2 ^ d) : child (2 ^ d) c k l ∈ cells (n + d) := by
  obtain ⟨h1, h2⟩ := mem_cells.1 hc
  rw [mem_cells, pow_add]
  constructor <;> simp only [child] <;> nlinarith

theorem cell_child_subset {d : ℕ} {c : ℕ × ℕ} {k l : ℕ} (hk : k < 2 ^ d) (hl : l < 2 ^ d) :
    cell (n + d) (child (2 ^ d) c k l) ⊆ cell n c := by
  have := cell_subset_cell (n := n) (d := d) (child (2 ^ d) c k l)
  simp only [child, Nat.mul_add_div (Nat.two_pow_pos d), Nat.div_eq_of_lt hk, Nat.div_eq_of_lt hl,
    add_zero] at this
  exact this

/-- Sums over the squares of order `n + d` that vanish outside `c` are sums over its children. -/
theorem sum_children {M : Type*} [AddCommMonoid M] {d : ℕ} {c : ℕ × ℕ} (hc : c ∈ cells n)
    (g : ℕ × ℕ → M) (hg : ∀ c' ∈ cells (n + d), Disjoint (cell (n + d) c') (cell n c) → g c' = 0) :
    ∑ c' ∈ cells (n + d), g c' =
      ∑ k ∈ Finset.range (2 ^ d), ∑ l ∈ Finset.range (2 ^ d), g (child (2 ^ d) c k l) := by
  have hd := Nat.two_pow_pos d
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_of_injOn (fun q => child (2 ^ d) c q.1 q.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨k, l⟩ - ⟨k', l'⟩ - h
    simp only [child, Prod.mk.injEq] at h
    ext <;> omega
  · rintro ⟨k, l⟩ h
    simp only [Finset.coe_product, Finset.coe_range, mem_prod, mem_Iio] at h
    exact child_mem_cells hc h.1 h.2
  · intro c' hc' hn
    refine hg c' hc' ?_
    refine ((cell_disjoint ?_).mono_left (cell_subset_cell c'))
    rintro rfl
    refine hn ⟨(c'.1 % 2 ^ d, c'.2 % 2 ^ d), ?_, ?_⟩
    · simp only [Finset.coe_product, Finset.coe_range, mem_prod, mem_Iio]
      exact ⟨Nat.mod_lt _ hd, Nat.mod_lt _ hd⟩
    · simp only [child, Nat.div_add_mod]

/-! ### Discrete random variables on the unit interval -/

/-- A finite probability distribution is the law of a function on the unit interval that only takes
values of positive weight. -/
theorem exists_discrete {β : Type*} [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (J : Finset β) (q : β → ℝ) (hq : ∀ j ∈ J, 0 ≤ q j) (hs : ∑ j ∈ J, q j = 1) :
    ∃ h : I → β, Measurable h ∧ (∀ u, h u ∈ J ∧ 0 < q (h u)) ∧
      ∀ φ : β → ℝ≥0∞, ∫⁻ u, φ (h u) = ∑ j ∈ J, ENNReal.ofReal (q j) * φ j := by
  classical
  let μ : Measure β := ∑ j ∈ J, ENNReal.ofReal (q j) • Measure.dirac j
  have hμl : ∀ φ : β → ℝ≥0∞, ∫⁻ x, φ x ∂μ = ∑ j ∈ J, ENNReal.ofReal (q j) * φ j := fun φ => by
    simp only [μ, lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have hμ : IsProbabilityMeasure μ := ⟨by
    have := hμl 1
    simp only [Pi.one_apply, mul_one, lintegral_const, one_mul] at this
    rw [this, ← ENNReal.ofReal_sum_of_nonneg hq, hs, ENNReal.ofReal_one]⟩
  have : Nonempty β := nonempty_of_isProbabilityMeasure μ
  obtain ⟨h, hm, hmap⟩ := μ.exists_measurable_map_eq
  have hpos : ∃ j ∈ J, 0 < q j := by
    by_contra hcon
    push Not at hcon
    have := Finset.sum_nonpos hcon
    linarith
  obtain ⟨j₀, hj₀⟩ := hpos
  let good : Set β := {j | j ∈ J ∧ 0 < q j}
  have hae : ∀ᵐ u : I, h u ∈ good := by
    have h1 : ∀ᵐ x ∂μ, x ∈ good := by
      rw [ae_iff, ← lintegral_indicator_one (Set.to_countable _).measurableSet, hμl]
      refine Finset.sum_eq_zero fun j hj => ?_
      by_cases hq0 : 0 < q j
      · rw [indicator_of_notMem, mul_zero]
        exact fun hn => hn ⟨hj, hq0⟩
      · rw [ENNReal.ofReal_of_nonpos (not_lt.1 hq0), zero_mul]
    rw [← hmap] at h1
    exact ae_of_ae_map hm.aemeasurable h1
  refine ⟨fun u => if h u ∈ good then h u else j₀, ?_, fun u => ?_, fun φ => ?_⟩
  · exact Measurable.ite (hm (Set.to_countable _).measurableSet) hm measurable_const
  · by_cases hu : h u ∈ good
    · simp only [ite_eq_left hu]; exact hu
    · simp only [ite_eq_right hu]; exact hj₀
  · rw [← hμl, ← hmap, lintegral_map (measurable_of_countable _) hm]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with u hu
    simp only [ite_eq_left hu]

end HausdorffMeasuresPlaneLine
