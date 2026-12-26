import Definitions.Def_Prove2MeFixedPerimeter
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.IntermediateValue


/-! # McCrea's single-crossover conjecture

The perimeter of a nonempty integer partition is its largest part plus its number of parts minus
one. `FD j k n` counts the partitions of perimeter `n` with exactly `j` distinct part sizes of
multiplicity at least `k`, and `FO j k n` those with exactly `j` distinct part sizes divisible by
`k`. Conjecture 9.2 of McCrea, *Fixed-Perimeter Franklin Statistics and an Eventual Inequality*
(arXiv:2609.12005v2), says that for `k ≥ 3` and `j = ⌊x n⌋` the comparison of the two counts for
large `n` (how large may depend on `k` and `x`) changes exactly once as the density `x` runs from
`1 / 2 ^ (k + 1)` to `1 / (4 k)`.

Main results (see `results/mccrea-single-crossover/PROOF.md`, Sections 1 and 4):

* `McCreaSingleCrossover.mccrea_single_crossover`: the conjecture, for partitions given as
  multisets of positive integers;
* `McCreaSingleCrossover.unique_crossover`: the same statement for multiplicity vectors;
* `McCreaSingleCrossover.exists_rate_FD` and `exists_rate_FO`: for densities in `(0, 1 / (k + 1))`,
  the exponential growth rates of the two counts. Each rate is continuous, increases up to the
  density `1 / 2 ^ (k + 1)` (for `FD`) or `1 / (4 k)` (for `FO`), has the value `log 2` there and
  decreases after it.

A partition with largest part `L` is a vector of multiplicities `p₁, …, p_L`, and its perimeter plus
one is `∑ (pᵢ + 1)`. The weight `r ^ ∑ (pᵢ + 1)` is a product over the part sizes. This gives, for
the block generating function `F` of PROOF.md, Section 2, an upper bound `C (n + 1) r⁻ⁿ⁻¹ F(r) ^ j`
for each count and a lower bound `r² F(r) ^ j` for its generating function in `n`. Comparing three
nearby points `r₂ < r < ρ` shows that the perimeters slightly below `n` carry most of the generating
function at `r`, and for `j ≥ 1` the counts are nondecreasing in `n`. So no local limit theorem is
needed. The rate at density `x` is the minimum over `r` of `-log r + x log F(r)`, which gives its
dependence on `x`.
-/

open Finset Filter Topology
open scoped ENNReal

namespace McCreaSingleCrossover

/-! ## Partitions and the two statistics -/

/-- A nonempty integer partition, given as the multiset of its parts. -/
def IsPartition (s : Multiset ℕ) : Prop := s ≠ 0 ∧ ∀ i ∈ s, 0 < i

/-- The perimeter of a partition: its largest part plus its number of parts minus one. -/
def partitionPerimeter (s : Multiset ℕ) : ℕ := s.sup + Multiset.card s - 1

/-- `FD j k n` is the number of nonempty partitions of perimeter `n` with exactly `j` distinct part
sizes of multiplicity at least `k`. -/
noncomputable def FD (j k n : ℕ) : ℕ :=
  {s : Multiset ℕ | IsPartition s ∧ partitionPerimeter s = n ∧
    (s.toFinset.filter fun i => k ≤ s.count i).card = j}.ncard

/-- `FO j k n` is the number of nonempty partitions of perimeter `n` with exactly `j` distinct
occurring part sizes divisible by `k`. -/
noncomputable def FO (j k n : ℕ) : ℕ :=
  {s : Multiset ℕ | IsPartition s ∧ partitionPerimeter s = n ∧
    (s.toFinset.filter fun i => k ∣ i).card = j}.ncard

/-- `IsPartition` describes the part multisets of Mathlib's partitions of positive integers. -/
theorem isPartition_iff_natPartition (s : Multiset ℕ) :
    IsPartition s ↔ ∃ m, m ≠ 0 ∧ ∃ p : m.Partition, p.parts = s := by
  constructor
  · rintro ⟨h0, hpos⟩
    refine ⟨s.sum, ?_, ⟨s, fun hi => hpos _ hi, rfl⟩, rfl⟩
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h0
    exact ((hpos a ha).trans_le (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) a ha)).ne'
  · rintro ⟨m, hm, p, rfl⟩
    refine ⟨fun h => hm ?_, fun i hi => p.parts_pos hi⟩
    rw [← p.parts_sum, h, Multiset.sum_zero]

namespace IsPartition

variable {s : Multiset ℕ}

lemma bounds (hs : IsPartition s) : ∀ a ∈ s, 0 < a ∧ a ≤ s.sup :=
  fun a ha => ⟨hs.2 a ha, Multiset.le_sup ha⟩

lemma sup_pos (hs : IsPartition s) : 0 < s.sup := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hs.1
  exact (hs.2 a ha).trans_le (Multiset.le_sup ha)

lemma card_pos (hs : IsPartition s) : 0 < Multiset.card s := Multiset.card_pos.2 hs.1

lemma perimeter_add_one (hs : IsPartition s) :
    partitionPerimeter s + 1 = s.sup + Multiset.card s := by
  have := hs.sup_pos
  unfold partitionPerimeter
  omega

end IsPartition

/-- There are finitely many partitions of each perimeter, so `FD` and `FO` are honest counts. -/
theorem finite_perimeter (n : ℕ) :
    {s : Multiset ℕ | IsPartition s ∧ partitionPerimeter s = n}.Finite := by
  refine Set.Finite.subset
    ((Multiset.powerset (n • (Finset.range (n + 1)).val)).toFinset.finite_toSet) ?_
  rintro s ⟨hs, hn⟩
  have h1 := hs.perimeter_add_one
  have h2 := hs.sup_pos
  have h3 := hs.card_pos
  rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset, Multiset.le_iff_count]
  intro a
  by_cases ha : a ∈ s
  · have h4 := (hs.bounds a ha).2
    rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem (Finset.range (n + 1)).nodup
      (by simp; omega)]
    have := Multiset.count_le_card a s
    omega
  · rw [Multiset.count_eq_zero_of_notMem ha]
    exact Nat.zero_le _

/-! ## Multiplicity vectors -/

section Encoding

/-- The partition in which the part `i + 1` occurs `p i` times. -/
def ofMult {L : ℕ} (p : Fin L → ℕ) : Multiset ℕ :=
  ∑ i, Multiset.replicate (p i) (i.val + 1)

/-- The multiplicities of `1, …, L` in a multiset. -/
def toMult (L : ℕ) (s : Multiset ℕ) : Fin L → ℕ := fun i => s.count (i.val + 1)

variable {L : ℕ}

lemma count_ofMult (p : Fin L → ℕ) (i : Fin L) : (ofMult p).count (i.val + 1) = p i := by
  rw [ofMult, Multiset.count_sum', Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    rw [Multiset.count_replicate, if_neg]
    intro h
    exact hb (Fin.ext (by omega))
  · simp

lemma mem_ofMult (p : Fin L → ℕ) (a : ℕ) : a ∈ ofMult p ↔ ∃ i : Fin L, p i ≠ 0 ∧ a = i.val + 1 := by
  simp [ofMult, Multiset.mem_sum, Multiset.mem_replicate]

lemma card_ofMult (p : Fin L → ℕ) : Multiset.card (ofMult p) = ∑ i, p i := by
  simp [ofMult, Multiset.card_sum]

lemma ofMult_bounds (p : Fin L → ℕ) : ∀ a ∈ ofMult p, 0 < a ∧ a ≤ L := by
  intro a ha
  obtain ⟨i, _, rfl⟩ := (mem_ofMult p a).1 ha
  exact ⟨by omega, i.isLt⟩

lemma ofMult_injective : Function.Injective (ofMult : (Fin L → ℕ) → Multiset ℕ) := by
  intro p q h
  funext i
  rw [← count_ofMult p i, ← count_ofMult q i, h]

lemma ofMult_toMult {s : Multiset ℕ} (hs : ∀ a ∈ s, 0 < a ∧ a ≤ L) : ofMult (toMult L s) = s := by
  ext a
  by_cases ha : ∃ i : Fin L, a = i.val + 1
  · obtain ⟨i, rfl⟩ := ha
    rw [count_ofMult, toMult]
  · have h : ∀ t : Multiset ℕ, (∀ a ∈ t, 0 < a ∧ a ≤ L) → a ∉ t := fun t ht h => by
      obtain ⟨h1, h2⟩ := ht a h
      exact ha ⟨⟨a - 1, by omega⟩, by simp; omega⟩
    rw [Multiset.count_eq_zero_of_notMem (h _ (ofMult_bounds _)),
      Multiset.count_eq_zero_of_notMem (h _ hs)]

lemma sum_toMult {s : Multiset ℕ} (hs : ∀ a ∈ s, 0 < a ∧ a ≤ L) :
    ∑ i, toMult L s i = Multiset.card s := by
  rw [← card_ofMult, ofMult_toMult hs]

variable (mark : ℕ → ℕ → Prop) [∀ i m, Decidable (mark i m)]

/-- The part sizes `i` of a partition for which `mark i m` holds, `m` being the multiplicity. -/
def marked (s : Multiset ℕ) : Finset ℕ := s.toFinset.filter fun i => mark i (s.count i)

/-- The number of marked entries of a multiplicity vector. -/
def marks (p : Fin L → ℕ) : ℕ := ∑ i, if mark (i.val + 1) (p i) then 1 else 0

variable {mark}

lemma card_marked_ofMult (h0 : ∀ i, ¬mark i 0) (p : Fin L → ℕ) :
    (marked mark (ofMult p)).card = marks mark p := by
  rw [marks, ← Finset.card_filter]
  symm
  refine Finset.card_bij (fun i _ => i.val + 1) (fun i hi => ?_)
    (fun i _ i' _ h => Fin.ext (by omega)) (fun a ha => ?_)
  · have hi' := (Finset.mem_filter.1 hi).2
    rw [marked, Finset.mem_filter, Multiset.mem_toFinset, count_ofMult, mem_ofMult]
    exact ⟨⟨i, fun h => h0 _ (h ▸ hi'), rfl⟩, hi'⟩
  · rw [marked, Finset.mem_filter, Multiset.mem_toFinset, mem_ofMult] at ha
    obtain ⟨⟨i, _, rfl⟩, hm⟩ := ha
    rw [count_ofMult] at hm
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hm⟩, rfl⟩

lemma marks_toMult (h0 : ∀ i, ¬mark i 0) {s : Multiset ℕ} (hs : ∀ a ∈ s, 0 < a ∧ a ≤ L) :
    marks mark (toMult L s) = (marked mark s).card := by
  rw [← card_marked_ofMult h0, ofMult_toMult hs]

end Encoding

/-! ## Weights of multiplicity vectors -/

section Weights

variable (mark : ℕ → ℕ → Prop) [∀ i m, Decidable (mark i m)]

/-- The partitions of perimeter `n` with `j` marked part sizes. -/
def countSet (j n : ℕ) : Set (Multiset ℕ) :=
  {s | IsPartition s ∧ partitionPerimeter s = n ∧ (marked mark s).card = j}

/-- The number of partitions of perimeter `n` with `j` marked part sizes. -/
noncomputable def cnt (j n : ℕ) : ℕ := (countSet mark j n).ncard

lemma countSet_finite (j n : ℕ) : (countSet mark j n).Finite :=
  (finite_perimeter n).subset fun _ hs => ⟨hs.1, hs.2.1⟩

/-- Total weight `r ^ ∑ (pᵢ + 1)` of the multiplicity vectors of length `L` with `j` marks. -/
noncomputable def V (r : ℝ≥0∞) (L j : ℕ) : ℝ≥0∞ :=
  ∑' p : Fin L → ℕ, if marks mark p = j then r ^ ∑ i, (p i + 1) else 0

/-- Total weight of the unmarked multiplicities of the part size `i`. -/
noncomputable def wt₀ (r : ℝ≥0∞) (i : ℕ) : ℝ≥0∞ := ∑' m, if mark i m then 0 else r ^ (m + 1)

/-- Total weight of the marked multiplicities of the part size `i`. -/
noncomputable def wt₁ (r : ℝ≥0∞) (i : ℕ) : ℝ≥0∞ := ∑' m, if mark i m then r ^ (m + 1) else 0

lemma V_zero_zero (r : ℝ≥0∞) : V mark r 0 0 = 1 := by
  rw [V, tsum_eq_single (fun i => i.elim0) (fun p hp => absurd (Subsingleton.elim _ _) hp)]
  simp [marks]

lemma V_zero_succ (r : ℝ≥0∞) (j : ℕ) : V mark r 0 (j + 1) = 0 := by
  simp [V, marks]

lemma V_succ (r : ℝ≥0∞) (L j : ℕ) :
    V mark r (L + 1) j = ∑' m, ∑' p : Fin L → ℕ,
      if marks mark p + (if mark (L + 1) m then 1 else 0) = j then
        r ^ (m + 1) * r ^ ∑ i, (p i + 1) else 0 := by
  rw [V, ← (Fin.snocEquiv fun _ : Fin (L + 1) => ℕ).tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun m => tsum_congr fun p => ?_
  have h1 : marks mark (Fin.snocEquiv (fun _ : Fin (L + 1) => ℕ) (m, p)) =
      marks mark p + (if mark (L + 1) m then 1 else 0) := by
    simp [marks, Fin.sum_univ_castSucc, Fin.snocEquiv]
  have h2 : ∑ i, (Fin.snocEquiv (fun _ : Fin (L + 1) => ℕ) (m, p) i + 1) =
      (m + 1) + ∑ i, (p i + 1) := by
    simp only [Fin.sum_univ_castSucc, Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc,
      Fin.snoc_last]
    ring
  rw [h1, h2, pow_add]

lemma V_succ_zero (r : ℝ≥0∞) (L : ℕ) :
    V mark r (L + 1) 0 = wt₀ mark r (L + 1) * V mark r L 0 := by
  rw [V_succ, wt₀, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun m => ?_
  by_cases hm : mark (L + 1) m
  · simp [hm]
  · simp only [hm, ite_false, add_zero]
    rw [V, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p => ?_
    split_ifs <;> simp

lemma V_succ_succ (r : ℝ≥0∞) (L j : ℕ) :
    V mark r (L + 1) (j + 1) =
      wt₀ mark r (L + 1) * V mark r L (j + 1) + wt₁ mark r (L + 1) * V mark r L j := by
  rw [V_succ, wt₀, wt₁, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
  refine tsum_congr fun m => ?_
  by_cases hm : mark (L + 1) m
  · simp only [hm, ite_true, zero_mul, zero_add, Nat.add_right_cancel_iff]
    rw [V, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p => ?_
    split_ifs <;> simp
  · simp only [hm, ite_false, add_zero, zero_mul]
    rw [V, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p => ?_
    split_ifs <;> simp

variable {mark}

/-- Every partition of perimeter `n` is a multiplicity vector whose length is its largest part. -/
lemma cnt_mul_le (h0 : ∀ i, ¬mark i 0) (r : ℝ≥0∞) (j n : ℕ) :
    (cnt mark j n : ℝ≥0∞) * r ^ (n + 1) ≤ ∑ L ∈ range (n + 1), V mark r L j := by
  classical
  have hfin := countSet_finite mark j n
  set T := hfin.toFinset with hT
  have hmem : ∀ s ∈ T, IsPartition s ∧ partitionPerimeter s = n ∧ (marked mark s).card = j :=
    fun s hs => hfin.mem_toFinset.1 hs
  have hcard : (cnt mark j n : ℝ≥0∞) * r ^ (n + 1) = ∑ s ∈ T, r ^ (n + 1) := by
    rw [cnt, Set.ncard_eq_toFinset_card _ hfin, Finset.sum_const, nsmul_eq_mul]
  have hmaps : ∀ s ∈ T, s.sup ∈ range (n + 1) := by
    intro s hs
    obtain ⟨h1, h2, _⟩ := hmem s hs
    have h3 := h1.perimeter_add_one
    have h4 := h1.card_pos
    rw [Finset.mem_range]
    omega
  rw [hcard, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun L _ => ?_
  have hinj : Set.InjOn (toMult L) (T.filter fun s => s.sup = L : Finset (Multiset ℕ)) := by
    intro s hs t ht hst
    rw [Finset.mem_coe, Finset.mem_filter] at hs ht
    have hs' := (hmem s hs.1).1.bounds
    have ht' := (hmem t ht.1).1.bounds
    rw [hs.2] at hs'
    rw [ht.2] at ht'
    rw [← ofMult_toMult hs', ← ofMult_toMult ht', hst]
  calc ∑ s ∈ T with s.sup = L, r ^ (n + 1)
      = ∑ s ∈ T with s.sup = L, (fun p : Fin L → ℕ =>
          if marks mark p = j then r ^ ∑ i, (p i + 1) else 0) (toMult L s) := by
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.mem_filter] at hs
        obtain ⟨h1, h2, h3⟩ := hmem s hs.1
        have hb := h1.bounds
        have h4 := h1.perimeter_add_one
        rw [hs.2] at hb h4
        have h5 : marks mark (toMult L s) = j := by rw [marks_toMult h0 hb, h3]
        have h6 : ∑ i, (toMult L s i + 1) = n + 1 := by
          rw [Finset.sum_add_distrib, sum_toMult hb, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
          omega
        simp only [h5, h6, ite_true]
    _ = ∑ p ∈ (T.filter fun s => s.sup = L).image (toMult L),
          if marks mark p = j then r ^ ∑ i, (p i + 1) else 0 :=
        (Finset.sum_image (f := fun p : Fin L → ℕ =>
          if marks mark p = j then r ^ ∑ i, (p i + 1) else 0) hinj).symm
    _ ≤ V mark r L j := ENNReal.sum_le_tsum _

/-- Appending one copy of a new largest part `ℓ h + 1` turns a multiplicity vector of length `ℓ h`
into a partition with the same marks. -/
lemma le_tsum_cnt (h0 : ∀ i, ¬mark i 0) (r : ℝ≥0∞) (j ℓ : ℕ) (hℓ : 0 < ℓ)
    (h1 : ∀ h, ¬mark (ℓ * h + 1) 1) :
    r ^ 2 * ∑' h, V mark r (ℓ * h) j ≤ ∑' n, (cnt mark j n : ℝ≥0∞) * r ^ (n + 1) := by
  classical
  let g : Multiset ℕ → ℝ≥0∞ := fun s =>
    if IsPartition s ∧ (marked mark s).card = j then r ^ (partitionPerimeter s + 1) else 0
  have hle : ∑' s, g s ≤ ∑' n, (cnt mark j n : ℝ≥0∞) * r ^ (n + 1) := by
    rw [← ENNReal.tsum_fiberwise g partitionPerimeter]
    refine ENNReal.tsum_le_tsum fun n => ?_
    have hfin := countSet_finite mark j n
    rw [tsum_subtype (partitionPerimeter ⁻¹' {n}) g, tsum_eq_sum (s := hfin.toFinset)]
    · rw [cnt, Set.ncard_eq_toFinset_card _ hfin, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun s hs => ?_
      obtain ⟨h2, h3, h4⟩ := hfin.mem_toFinset.1 hs
      rw [Set.indicator_of_mem (by simpa using h3)]
      simp [g, h2, h3, h4]
    · intro s hs
      by_cases h2 : partitionPerimeter s = n
      · rw [Set.indicator_of_mem (by simpa using h2)]
        have h3 : ¬(IsPartition s ∧ (marked mark s).card = j) := fun h =>
          hs (hfin.mem_toFinset.2 ⟨h.1, h2, h.2⟩)
        simp [g, h3]
      · exact Set.indicator_of_notMem (by simpa using h2) _
  refine le_trans ?_ hle
  let φ : (Σ h : ℕ, Fin (ℓ * h) → ℕ) → Multiset ℕ := fun x =>
    (ℓ * x.1 + 1) ::ₘ ofMult x.2
  have hsup : ∀ x, (φ x).sup = ℓ * x.1 + 1 := by
    intro x
    refine le_antisymm (Multiset.sup_le.2 fun b hb => ?_)
      (Multiset.le_sup (Multiset.mem_cons_self _ _))
    rcases Multiset.mem_cons.1 hb with h | h
    · exact h.le
    · exact (ofMult_bounds x.2 b h).2.trans (Nat.le_succ _)
  have hφ : Function.Injective φ := by
    rintro ⟨h, p⟩ ⟨h', p'⟩ he
    have h2 : ℓ * h + 1 = ℓ * h' + 1 := by
      rw [← hsup ⟨h, p⟩, ← hsup ⟨h', p'⟩, he]
    have h3 : h = h' := Nat.eq_of_mul_eq_mul_left hℓ (by omega)
    subst h3
    have h4 : ofMult p = ofMult p' := (Multiset.cons_inj_right _).1 he
    rw [ofMult_injective h4]
  have hval : ∀ x, g (φ x) =
      r ^ 2 * if marks mark x.2 = j then r ^ ∑ i, (x.2 i + 1) else 0 := by
    rintro ⟨h, p⟩
    have hp : IsPartition (φ ⟨h, p⟩) := by
      refine ⟨Multiset.cons_ne_zero, fun i hi => ?_⟩
      rcases Multiset.mem_cons.1 hi with h2 | h2
      · omega
      · exact (ofMult_bounds p i h2).1
    have hnot : ℓ * h + 1 ∉ ofMult p := fun h2 => by
      have := (ofMult_bounds p _ h2).2
      omega
    have hper : partitionPerimeter (φ ⟨h, p⟩) + 1 = 2 + ∑ i, (p i + 1) := by
      rw [hp.perimeter_add_one, hsup]
      simp only [φ, Multiset.card_cons, card_ofMult, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    have hm : marked mark (φ ⟨h, p⟩) = marked mark (ofMult p) := by
      ext a
      simp only [marked, φ, Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_cons]
      by_cases ha : a = ℓ * h + 1
      · subst ha
        rw [Multiset.count_cons_self, Multiset.count_eq_zero_of_notMem hnot]
        simp [hnot, h1 h]
      · rw [Multiset.count_cons_of_ne ha]
        simp [ha]
    simp only [g, hp, hm, card_marked_ofMult h0, true_and]
    rw [hper, pow_add]
    split_ifs <;> simp
  calc r ^ 2 * ∑' h, V mark r (ℓ * h) j
      = ∑' x : (Σ h : ℕ, Fin (ℓ * h) → ℕ), g (φ x) := by
        rw [tsum_congr hval, ENNReal.tsum_mul_left, ENNReal.tsum_sigma']
        rfl
    _ ≤ ∑' s, g s := ENNReal.tsum_comp_le_tsum_of_injective hφ g

/-- Adding a copy of the smallest marked part raises the perimeter by one and keeps the marks. -/
lemma cnt_mono (hm : ∀ i m, mark i m → mark i (m + 1)) {j : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    cnt mark j n ≤ cnt mark j (n + 1) := by
  classical
  let e : Multiset ℕ → ℕ := fun s =>
    if h : (marked mark s).Nonempty then (marked mark s).min' h else 0
  have hne : ∀ s ∈ countSet mark j n, (marked mark s).Nonempty := by
    intro s hs
    rw [← Finset.card_pos, hs.2.2]
    exact hj
  have he : ∀ s ∈ countSet mark j n, e s ∈ s ∧ mark (e s) (s.count (e s)) := by
    intro s hs
    have h1 : e s ∈ marked mark s := by
      simp only [e, hne s hs, dite_true]
      exact Finset.min'_mem _ _
    rwa [marked, Finset.mem_filter, Multiset.mem_toFinset] at h1
  have hmark : ∀ s ∈ countSet mark j n, marked mark (e s ::ₘ s) = marked mark s := by
    intro s hs
    obtain ⟨h1, h2⟩ := he s hs
    ext a
    simp only [marked, Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_cons]
    by_cases ha : a = e s
    · rw [ha, Multiset.count_cons_self]
      simp [h1, h2, hm _ _ h2]
    · rw [Multiset.count_cons_of_ne ha]
      simp [ha]
  have hee : ∀ s ∈ countSet mark j n, e (e s ::ₘ s) = e s := by
    intro s hs
    change (if h : (marked mark (e s ::ₘ s)).Nonempty then _ else _) = _
    simp only [hmark s hs]
    rfl
  refine Set.ncard_le_ncard_of_injOn (fun s => e s ::ₘ s) (fun s hs => ?_) (fun s hs t ht hst => ?_)
    (countSet_finite mark j (n + 1))
  · have h1 := (he s hs).1
    have h2 : IsPartition (e s ::ₘ s) := by
      refine ⟨Multiset.cons_ne_zero, fun i hi => ?_⟩
      rcases Multiset.mem_cons.1 hi with h | h
      · exact h ▸ hs.1.2 _ h1
      · exact hs.1.2 _ h
    refine ⟨h2, ?_, by rw [hmark s hs]; exact hs.2.2⟩
    have h3 := h2.perimeter_add_one
    have h4 := hs.1.perimeter_add_one
    rw [Multiset.sup_cons, sup_eq_right.2 (Multiset.le_sup h1), Multiset.card_cons] at h3
    have := hs.2.1
    omega
  · have h1 : e s = e t := by
      rw [← hee s hs, ← hee t ht]
      exact congrArg e hst
    have h2 : e s ::ₘ s = e t ::ₘ t := hst
    rw [h1] at h2
    exact (Multiset.cons_inj_right _).1 h2

/-- Upper bound for the weights, by induction on the length. -/
lemma V_le {r F : ℝ≥0∞} {E : ℕ → ℝ≥0∞} (hE : 1 ≤ E 0)
    (h0 : ∀ L, wt₀ mark r (L + 1) * E L ≤ E (L + 1))
    (h1 : ∀ L, (wt₀ mark r (L + 1) * F + wt₁ mark r (L + 1)) * E L ≤ E (L + 1) * F) (L j : ℕ) :
    V mark r L j ≤ E L * F ^ j := by
  induction L generalizing j with
  | zero =>
    cases j with
    | zero => simpa [V_zero_zero] using hE
    | succ j => simp [V_zero_succ]
  | succ L ih =>
    cases j with
    | zero =>
      rw [V_succ_zero, pow_zero, mul_one]
      refine le_trans ?_ (h0 L)
      gcongr
      simpa using ih 0
    | succ j =>
      rw [V_succ_succ]
      calc wt₀ mark r (L + 1) * V mark r L (j + 1) + wt₁ mark r (L + 1) * V mark r L j
          ≤ wt₀ mark r (L + 1) * (E L * F ^ (j + 1)) + wt₁ mark r (L + 1) * (E L * F ^ j) := by
            gcongr
            · exact ih _
            · exact ih _
        _ = ((wt₀ mark r (L + 1) * F + wt₁ mark r (L + 1)) * E L) * F ^ j := by ring
        _ ≤ (E (L + 1) * F) * F ^ j := mul_le_mul' (h1 L) le_rfl
        _ = E (L + 1) * F ^ (j + 1) := by ring

lemma div_le_of_eq_mul_add {X G Y : ℝ≥0∞} (hG : G < 1) (h : X = G * X + Y) : Y / (1 - G) ≤ X := by
  rcases eq_or_ne X ∞ with hX | hX
  · rw [hX]
    exact le_top
  · refine ENNReal.div_le_of_le_mul ?_
    rw [ENNReal.mul_sub fun _ _ => hX, mul_one, mul_comm X G]
    exact ENNReal.le_sub_of_add_le_left
      (ENNReal.mul_ne_top (hG.trans ENNReal.one_lt_top).ne hX) h.symm.le

/-- Lower bound for the total weight over all lengths `ℓ h`, by induction on the marks. -/
lemma pow_le_tsum_V {r G T : ℝ≥0∞} {ℓ : ℕ} (hG : G < 1)
    (hrec : ∀ h j, V mark r (ℓ * (h + 1)) (j + 1) =
      G * V mark r (ℓ * h) (j + 1) + T * V mark r (ℓ * h) j) (j : ℕ) :
    (T / (1 - G)) ^ j ≤ ∑' h, V mark r (ℓ * h) j := by
  induction j with
  | zero =>
    refine le_trans ?_ (ENNReal.le_tsum 0)
    simp [V_zero_zero]
  | succ j ih =>
    have h1 : ∑' h, V mark r (ℓ * h) (j + 1) =
        G * ∑' h, V mark r (ℓ * h) (j + 1) + T * ∑' h, V mark r (ℓ * h) j := by
      conv_lhs => rw [tsum_eq_zero_add' ENNReal.summable]
      simp only [hrec, mul_zero, V_zero_succ, zero_add]
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    refine le_trans ?_ (div_le_of_eq_mul_add hG h1)
    rw [pow_succ, mul_comm, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_assoc]
    gcongr
    rw [← ENNReal.div_eq_inv_mul]
    exact ih

end Weights

/-! ## The two generating functions -/

/-- `F(r) = r ^ s / ((1 - r) ^ α * (1 - G r))`, the form shared by the two block generating
functions. -/
noncomputable def blockGF (s α : ℕ) (G : ℝ → ℝ) (r : ℝ) : ℝ := r ^ s / ((1 - r) ^ α * (1 - G r))

/-- The positive points at which the block generating function converges. -/
def dom (G : ℝ → ℝ) : Set ℝ := {r | 0 < r ∧ r < 1 ∧ G r < 1}

lemma blockGF_pos {s α : ℕ} {G : ℝ → ℝ} {r : ℝ} (hr : r ∈ dom G) : 0 < blockGF s α G r := by
  have h1 := hr.1
  have h2 : 0 < 1 - r := by linarith [hr.2.1]
  have h3 : 0 < 1 - G r := by linarith [hr.2.2]
  unfold blockGF
  positivity

/-- `S(r) = r + r² + ⋯ + r ^ k`. -/
noncomputable def GD (k : ℕ) (r : ℝ) : ℝ := ∑ i ∈ range k, r ^ (i + 1)

/-- `g(r) = r (r / (1 - r)) ^ (k - 1)`. -/
noncomputable def GO (k : ℕ) (r : ℝ) : ℝ := r * (r / (1 - r)) ^ (k - 1)

/-- A part size is marked when its multiplicity is at least `k`. -/
def markD (k : ℕ) : ℕ → ℕ → Prop := fun _ m => k ≤ m

/-- A part size is marked when it occurs and is divisible by `k`. -/
def markO (k : ℕ) : ℕ → ℕ → Prop := fun i m => k ∣ i ∧ 0 < m

instance (k i m : ℕ) : Decidable (markD k i m) := inferInstanceAs (Decidable (k ≤ m))

instance (k i m : ℕ) : Decidable (markO k i m) := inferInstanceAs (Decidable (k ∣ i ∧ 0 < m))

lemma FD_eq_cnt (j k n : ℕ) : FD j k n = cnt (markD k) j n := rfl

lemma marked_O (k : ℕ) (s : Multiset ℕ) :
    marked (markO k) s = s.toFinset.filter fun i => k ∣ i := by
  refine Finset.filter_congr fun i hi => ?_
  rw [Multiset.mem_toFinset] at hi
  exact ⟨fun h => h.1, fun h => ⟨h, Multiset.count_pos.2 hi⟩⟩

lemma FO_eq_cnt (j k n : ℕ) : FO j k n = cnt (markO k) j n := by
  simp only [cnt, countSet, marked_O, FO]

section Transfer

variable {mark : ℕ → ℕ → Prop} [∀ i m, Decidable (mark i m)]

lemma upper_of_V (h0 : ∀ i, ¬mark i 0) {r F C : ℝ} (hr : 0 < r) (hF : 0 ≤ F) (hC : 0 ≤ C)
    (h : ∀ L j, V mark (.ofReal r) L j ≤ .ofReal C * .ofReal F ^ j) (n j : ℕ) :
    (cnt mark j n : ℝ) * r ^ (n + 1) ≤ C * (n + 1) * F ^ j := by
  have h1 := cnt_mul_le h0 (.ofReal r) j n
  have h2 : ∑ L ∈ range (n + 1), V mark (.ofReal r) L j ≤
      ((n + 1 : ℕ) : ℝ≥0∞) * (.ofReal C * .ofReal F ^ j) := by
    refine (Finset.sum_le_sum fun L _ => h L j).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h3 := h1.trans h2
  rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_pow hF, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hC,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  calc _ ≤ _ := h3
    _ = _ := by push_cast; ring

lemma lower_of_V (h0 : ∀ i, ¬mark i 0) {r F : ℝ} (hr : 0 < r) (hF : 0 ≤ F) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (h1 : ∀ h, ¬mark (ℓ * h + 1) 1)
    (h : ∀ j, ENNReal.ofReal F ^ j ≤ ∑' h, V mark (.ofReal r) (ℓ * h) j) (j : ℕ)
    (hs : Summable fun n => (cnt mark j n : ℝ) * r ^ (n + 1)) :
    r ^ 2 * F ^ j ≤ ∑' n, (cnt mark j n : ℝ) * r ^ (n + 1) := by
  have h2 := le_tsum_cnt h0 (.ofReal r) j ℓ hℓ h1
  have h3 : ∑' n, (cnt mark j n : ℝ≥0∞) * ENNReal.ofReal r ^ (n + 1) =
      .ofReal (∑' n, (cnt mark j n : ℝ) * r ^ (n + 1)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    refine tsum_congr fun n => ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_pow hr.le]
  rw [h3] at h2
  rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun n => by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr.le, ENNReal.ofReal_pow hF]
  refine le_trans ?_ h2
  gcongr
  exact h j

end Transfer

lemma ofReal_geom {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (a : ℕ) :
    ∑' m : ℕ, ENNReal.ofReal r ^ (m + a) = .ofReal (r ^ a / (1 - r)) := by
  simp only [pow_add]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.ofReal_div_of_pos (by linarith),
    ENNReal.ofReal_pow hr.le, ENNReal.ofReal_sub _ hr.le, ENNReal.ofReal_one, mul_comm,
    ENNReal.div_eq_inv_mul, mul_comm]

/-! ### Multiplicity at least `k` -/

section StatD

variable {k : ℕ} {r : ℝ}

lemma wt₀_D (hr : 0 < r) (i : ℕ) : wt₀ (markD k) (.ofReal r) i = .ofReal (GD k r) := by
  rw [wt₀, tsum_eq_sum (s := range k), GD, ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [if_neg (by simpa [markD] using hm), ENNReal.ofReal_pow hr.le]
  · intro m hm
    rw [if_pos (by simpa [markD] using hm)]

lemma wt₁_D (hr : 0 < r) (hr1 : r < 1) (i : ℕ) :
    wt₁ (markD k) (.ofReal r) i = .ofReal (r ^ (k + 1) / (1 - r)) := by
  rw [wt₁, ← ENNReal.summable.sum_add_tsum_nat_add' (k := k), Finset.sum_eq_zero, zero_add,
    ← ofReal_geom hr hr1]
  · refine tsum_congr fun m => ?_
    rw [if_pos (by simp [markD]), add_assoc]
  · intro m hm
    rw [if_neg (by simpa [markD] using hm)]

lemma GD_nonneg (hr : 0 < r) : 0 ≤ GD k r := Finset.sum_nonneg fun i _ => by positivity

lemma blockGF_D_eq : blockGF (k + 1) 1 (GD k) r = (r ^ (k + 1) / (1 - r)) / (1 - GD k r) := by
  rw [blockGF, pow_one, div_div]

lemma upper_D (hk : 1 ≤ k) (h : r ∈ dom (GD k)) (n j : ℕ) :
    (cnt (markD k) j n : ℝ) * r ^ (n + 1) ≤ 1 * (n + 1) * blockGF (k + 1) 1 (GD k) r ^ j := by
  have hF := (blockGF_pos (s := k + 1) (α := 1) h).le
  obtain ⟨hr, hr1, hG⟩ := h
  have hB : 0 ≤ r ^ (k + 1) / (1 - r) := div_nonneg (by positivity) (by linarith)
  refine upper_of_V (fun i => by simp [markD]; omega) hr hF zero_le_one (fun L j => ?_) n j
  refine V_le (E := fun _ => .ofReal 1) (by simp) (fun L => ?_) (fun L => ?_) L j
  · rw [wt₀_D hr, ← ENNReal.ofReal_mul (GD_nonneg hr)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [wt₀_D hr, wt₁_D hr hr1, ← ENNReal.ofReal_mul (GD_nonneg hr),
      ← ENNReal.ofReal_add (mul_nonneg (GD_nonneg hr) hF) hB, ENNReal.ofReal_one, mul_one, one_mul]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [blockGF_D_eq]
    have : 1 - GD k r ≠ 0 := by linarith
    field_simp
    ring

lemma lower_D (hk : 2 ≤ k) (h : r ∈ dom (GD k)) (j : ℕ)
    (hs : Summable fun n => (cnt (markD k) j n : ℝ) * r ^ (n + 1)) :
    r ^ 2 * blockGF (k + 1) 1 (GD k) r ^ j ≤ ∑' n, (cnt (markD k) j n : ℝ) * r ^ (n + 1) := by
  have hF := (blockGF_pos (s := k + 1) (α := 1) h).le
  obtain ⟨hr, hr1, hG⟩ := h
  refine lower_of_V (fun i => by simp [markD]; omega) hr hF one_pos
    (fun h => by simp [markD]; omega) (fun j => ?_) j hs
  have h2 := pow_le_tsum_V (mark := markD k) (r := .ofReal r) (G := .ofReal (GD k r))
    (T := .ofReal (r ^ (k + 1) / (1 - r))) (ℓ := 1) (by simpa using hG)
    (fun h j => by rw [one_mul, one_mul, V_succ_succ, wt₀_D hr, wt₁_D hr hr1]) j
  rwa [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (GD_nonneg hr),
    ← ENNReal.ofReal_div_of_pos (by linarith), ← blockGF_D_eq] at h2

end StatD

/-! ### Divisibility by `k` -/

section StatO

variable {k : ℕ} {r : ℝ}

lemma wt₀_O_dvd {i : ℕ} (hi : k ∣ i) : wt₀ (markO k) (.ofReal r) i = .ofReal r := by
  rw [wt₀, tsum_eq_single 0]
  · simp [markO]
  · intro m hm
    rw [if_pos ⟨hi, Nat.pos_of_ne_zero hm⟩]

lemma wt₁_O_dvd (hr : 0 < r) (hr1 : r < 1) {i : ℕ} (hi : k ∣ i) :
    wt₁ (markO k) (.ofReal r) i = .ofReal (r * (r / (1 - r))) := by
  rw [wt₁, tsum_eq_zero_add' ENNReal.summable, if_neg (by simp [markO]), zero_add]
  have : r * (r / (1 - r)) = r ^ 2 / (1 - r) := by ring
  rw [this, ← ofReal_geom hr hr1]
  exact tsum_congr fun m => if_pos ⟨hi, Nat.succ_pos m⟩

lemma wt₀_O_not (hr : 0 < r) (hr1 : r < 1) {i : ℕ} (hi : ¬k ∣ i) :
    wt₀ (markO k) (.ofReal r) i = .ofReal (r / (1 - r)) := by
  have := ofReal_geom hr hr1 1
  rw [pow_one] at this
  rw [wt₀, ← this]
  exact tsum_congr fun m => if_neg fun h => hi h.1

lemma wt₁_O_not {i : ℕ} (hi : ¬k ∣ i) : wt₁ (markO k) (.ofReal r) i = 0 := by
  rw [wt₁, ENNReal.tsum_eq_zero]
  exact fun m => if_neg fun h => hi h.1

lemma GO_nonneg (hr : r ∈ Set.Ico (0 : ℝ) 1) : 0 ≤ GO k r := by
  have h1 := hr.1
  have h2 : 0 < 1 - r := by linarith [hr.2]
  unfold GO
  positivity

lemma blockGF_O_eq (hk : 1 ≤ k) (hr1 : r < 1) :
    blockGF (k + 1) k (GO k) r =
      (r * (r / (1 - r)) * (r / (1 - r)) ^ (k - 1)) / (1 - GO k r) := by
  have h1 : 1 - r ≠ 0 := by linarith
  have h3 : r * (r / (1 - r)) * (r / (1 - r)) ^ (k - 1) = r ^ (k + 1) / (1 - r) ^ k := by
    rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hk, div_pow, pow_succ']
    ring
  rw [h3, blockGF, div_div]

lemma upper_O (hk : 1 ≤ k) (h : r ∈ dom (GO k)) (n j : ℕ) :
    (cnt (markO k) j n : ℝ) * r ^ (n + 1) ≤
      (1 + r / (1 - r)) ^ k * (n + 1) * blockGF (k + 1) k (GO k) r ^ j := by
  have hF := (blockGF_pos (s := k + 1) (α := k) h).le
  obtain ⟨hr, hr1, hG⟩ := h
  have h1 : 0 < 1 - r := by linarith
  have hW : 0 < r / (1 - r) := by positivity
  have hFeq : r * blockGF (k + 1) k (GO k) r * (r / (1 - r)) ^ (k - 1) +
      r * (r / (1 - r)) * (r / (1 - r)) ^ (k - 1) = blockGF (k + 1) k (GO k) r := by
    have h2 : 1 - GO k r ≠ 0 := by linarith
    have h3 : blockGF (k + 1) k (GO k) r * (1 - GO k r) =
        r * (r / (1 - r)) * (r / (1 - r)) ^ (k - 1) := by
      rw [blockGF_O_eq hk hr1, div_mul_cancel₀ _ h2]
    rw [← h3]
    unfold GO
    ring
  refine upper_of_V (fun i => by simp [markO]) hr hF (by positivity) (fun L j => ?_) n j
  have key : V (markO k) (.ofReal r) L j ≤
      .ofReal ((r / (1 - r)) ^ (L % k)) * .ofReal (blockGF (k + 1) k (GO k) r) ^ j := by
    have hstep : ∀ L, (k ∣ L + 1 ∧ L % k = k - 1 ∧ (L + 1) % k = 0) ∨
        (¬k ∣ L + 1 ∧ (L + 1) % k = L % k + 1) := by
      intro L
      have ht := Nat.mod_lt L hk
      have hL := Nat.div_add_mod L k
      have h2 : (L + 1) % k = (L % k + 1) % k := by
        conv_lhs => rw [← hL, add_assoc, Nat.mul_add_mod]
      rcases Nat.lt_or_ge (L % k + 1) k with h3 | h3
      · right
        rw [Nat.mod_eq_of_lt h3] at h2
        refine ⟨fun h4 => ?_, h2⟩
        have := Nat.mod_eq_zero_of_dvd h4
        omega
      · left
        have h4 : L % k + 1 = k := by omega
        rw [h4, Nat.mod_self] at h2
        exact ⟨Nat.dvd_of_mod_eq_zero h2, by omega, h2⟩
    refine V_le (E := fun L => .ofReal ((r / (1 - r)) ^ (L % k))) (by simp) (fun L => ?_)
      (fun L => ?_) L j
    · rcases hstep L with ⟨h2, h3, h4⟩ | ⟨h2, h3⟩
      · simp only [wt₀_O_dvd h2, h3, h4]
        rw [← ENNReal.ofReal_mul hr.le, pow_zero]
        exact ENNReal.ofReal_le_ofReal hG.le
      · simp only [wt₀_O_not hr hr1 h2, h3]
        rw [← ENNReal.ofReal_mul hW.le, pow_succ']
    · rcases hstep L with ⟨h2, h3, h4⟩ | ⟨h2, h3⟩
      · simp only [wt₀_O_dvd h2, wt₁_O_dvd hr hr1 h2, h3, h4]
        rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), add_mul,
          hFeq, pow_zero, one_mul]
      · simp only [wt₀_O_not hr hr1 h2, wt₁_O_not h2, h3]
        rw [add_zero, ← ENNReal.ofReal_mul hW.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  refine key.trans ?_
  gcongr
  calc (r / (1 - r)) ^ (L % k) ≤ (1 + r / (1 - r)) ^ (L % k) := by
        gcongr
        linarith
    _ ≤ (1 + r / (1 - r)) ^ k := pow_le_pow_right₀ (by linarith) (Nat.mod_lt L hk).le

lemma V_O_partial (hr : 0 < r) (hr1 : r < 1) (h j t : ℕ) (ht : t < k) :
    V (markO k) (.ofReal r) (k * h + t) j =
      .ofReal ((r / (1 - r)) ^ t) * V (markO k) (.ofReal r) (k * h) j := by
  have h1 : 0 < 1 - r := by linarith
  have hW : 0 < r / (1 - r) := by positivity
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    have h2 : ¬k ∣ k * h + t + 1 := by
      intro h3
      rw [add_assoc] at h3
      have := Nat.le_of_dvd (Nat.succ_pos t) ((Nat.dvd_add_right (Dvd.intro h rfl)).1 h3)
      omega
    rw [← add_assoc, pow_succ', ENNReal.ofReal_mul hW.le]
    cases j with
    | zero => rw [V_succ_zero, wt₀_O_not hr hr1 h2, ih _ (by omega), mul_assoc]
    | succ j =>
      rw [V_succ_succ, wt₀_O_not hr hr1 h2, wt₁_O_not h2, ih _ (by omega), zero_mul, add_zero,
        mul_assoc]

lemma lower_O (hk : 2 ≤ k) (h : r ∈ dom (GO k)) (j : ℕ)
    (hs : Summable fun n => (cnt (markO k) j n : ℝ) * r ^ (n + 1)) :
    r ^ 2 * blockGF (k + 1) k (GO k) r ^ j ≤ ∑' n, (cnt (markO k) j n : ℝ) * r ^ (n + 1) := by
  have hF := (blockGF_pos (s := k + 1) (α := k) h).le
  obtain ⟨hr, hr1, hG⟩ := h
  have h1 : 0 < 1 - r := by linarith
  refine lower_of_V (fun i => by simp [markO]) hr hF (ℓ := k) (by omega) (fun h => ?_)
    (fun j => ?_) j hs
  · rintro ⟨h2, _⟩
    have := Nat.le_of_dvd one_pos ((Nat.dvd_add_right (Dvd.intro h rfl)).1 h2)
    omega
  · have h2 := pow_le_tsum_V (mark := markO k) (r := .ofReal r) (G := .ofReal (GO k r))
      (T := .ofReal (r * (r / (1 - r)) * (r / (1 - r)) ^ (k - 1))) (ℓ := k)
      (by simpa using hG) (fun h j => ?_) j
    · rwa [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (GO_nonneg ⟨hr.le, hr1⟩),
        ← ENNReal.ofReal_div_of_pos (by linarith), ← blockGF_O_eq (by omega) hr1] at h2
    · have h3 : k * (h + 1) = k * h + (k - 1) + 1 := by
        rw [Nat.mul_succ]
        omega
      have h4 : k ∣ k * h + (k - 1) + 1 := by
        rw [← h3]
        exact Dvd.intro _ rfl
      rw [h3, V_succ_succ, wt₀_O_dvd h4, wt₁_O_dvd hr hr1 h4,
        V_O_partial hr hr1 h _ _ (by omega), V_O_partial hr hr1 h _ _ (by omega), ← mul_assoc,
        ← mul_assoc, ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity), GO]

end StatO

/-! ## Exponential growth along `j = ⌊x n⌋` -/

section Growth

/-- The function whose minimum over `r` is the growth rate at density `x`. -/
noncomputable def rate (F : ℝ → ℝ) (x r : ℝ) : ℝ := -Real.log r + x * Real.log (F r)

/-- What the growth argument needs to know about an array of counts. -/
structure Growth (N : ℕ → ℕ → ℝ) (A : Set ℝ) (F : ℝ → ℝ) : Prop where
  pos : ∀ r ∈ A, 0 < r ∧ r < 1
  down : ∀ r ∈ A, ∀ t, 0 < t → t < r → t ∈ A
  Fpos : ∀ r ∈ A, 0 < F r
  nonneg : ∀ n j, 0 ≤ N n j
  mono : ∀ n j, 1 ≤ j → N n j ≤ N (n + 1) j
  upper : ∀ r ∈ A, ∃ C ≥ 0, ∀ n j, N n j * r ^ (n + 1) ≤ C * (n + 1) * F r ^ j
  lower : ∀ r ∈ A, ∃ c > 0, ∀ j, Summable (fun n => N n j * r ^ (n + 1)) →
    c * F r ^ j ≤ ∑' n, N n j * r ^ (n + 1)

lemma succ_le_sq (n : ℕ) : (n : ℝ) + 1 ≤ ((n : ℝ) + 2) ^ 2 := by
  have : (0 : ℝ) ≤ (n : ℝ) ^ 2 + 3 * n := by positivity
  linarith

lemma poly_le_exp (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, C * ((n : ℝ) + 2) ^ 2 ≤ Real.exp (n * η) := by
  have h1 := isLittleO_pow_exp_pos_mul_atTop 2 hη
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hc : 0 < 1 / ((|C| + 1) * Real.exp (η * 2)) := by positivity
  filter_upwards [h2.eventually (h1.def hc)] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_nonneg _), mul_add,
    Real.exp_add, one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hn
  have h3 : ((n : ℝ) + 2) ^ 2 * (|C| + 1) ≤ Real.exp (n * η) := by
    refine le_of_mul_le_mul_right ?_ (Real.exp_pos (η * 2))
    calc _ = ((n : ℝ) + 2) ^ 2 * ((|C| + 1) * Real.exp (η * 2)) := by ring
      _ ≤ _ := hn
      _ = _ := by rw [mul_comm η (n : ℝ)]
  refine le_trans ?_ h3
  rw [mul_comm]
  gcongr
  linarith [le_abs_self C]

/-- An exponential gap absorbs the polynomial factor. -/
lemma absorb {C B c P u v : ℝ} {n : ℕ} (hC : 0 ≤ C) (hc : 0 < c) (hP : P ≤ B * Real.exp (n * u))
    (h : C * B / c * ((n : ℝ) + 2) ^ 2 ≤ Real.exp (n * (v - u))) :
    C * ((n : ℝ) + 2) ^ 2 * P ≤ c * Real.exp (n * v) := by
  have h1 : Real.exp (n * v) = Real.exp (n * (v - u)) * Real.exp (n * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc C * ((n : ℝ) + 2) ^ 2 * P ≤ C * ((n : ℝ) + 2) ^ 2 * (B * Real.exp (n * u)) := by gcongr
    _ = c * ((C * B / c * ((n : ℝ) + 2) ^ 2) * Real.exp (n * u)) := by
      field_simp
    _ ≤ c * (Real.exp (n * (v - u)) * Real.exp (n * u)) := by gcongr
    _ = c * Real.exp (n * v) := by rw [h1]

lemma pow_eq_exp_log {r : ℝ} (hr : 0 < r) (m : ℕ) : r ^ m = Real.exp (m * Real.log r) := by
  rw [Real.exp_nat_mul, Real.exp_log hr]

/-- The floor in the exponent costs at most a constant factor. -/
lemma floor_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (n : ℕ) :
    y ^ ⌊x * n⌋₊ ≤ Real.exp |Real.log y| * Real.exp (n * (x * Real.log y)) ∧
      Real.exp (n * (x * Real.log y)) ≤ Real.exp |Real.log y| * y ^ ⌊x * n⌋₊ := by
  have h1 : (⌊x * n⌋₊ : ℝ) ≤ x * n := Nat.floor_le (by positivity)
  have h2 : x * n < ⌊x * n⌋₊ + 1 := Nat.lt_floor_add_one _
  have h3 : |(⌊x * n⌋₊ : ℝ) * Real.log y - n * (x * Real.log y)| ≤ |Real.log y| := by
    have : (⌊x * n⌋₊ : ℝ) * Real.log y - n * (x * Real.log y) =
        ((⌊x * n⌋₊ : ℝ) - x * n) * Real.log y := by ring
    rw [this, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [abs_le]
    constructor <;> linarith
  rw [abs_le] at h3
  rw [pow_eq_exp_log hy, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
  constructor <;> linarith

variable {N : ℕ → ℕ → ℝ} {A : Set ℝ} {F : ℝ → ℝ}

lemma Growth.eventually_le (h : Growth N A F) {x ρ ε : ℝ} (hx : 0 < x) (hρ : ρ ∈ A) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, N n ⌊x * n⌋₊ ≤ Real.exp (n * (rate F x ρ + ε)) := by
  obtain ⟨C, hC0, hC⟩ := h.upper ρ hρ
  obtain ⟨hρ0, _⟩ := h.pos ρ hρ
  have hF := h.Fpos ρ hρ
  filter_upwards [poly_le_exp (C * Real.exp |Real.log (F ρ)| / ρ) hε] with n hn
  have h1 : N n ⌊x * n⌋₊ * ρ ^ (n + 1) ≤ C * ((n : ℝ) + 2) ^ 2 * F ρ ^ ⌊x * n⌋₊ := by
    refine (hC n _).trans ?_
    gcongr
    exact succ_le_sq n
  have h2 := absorb hC0 hρ0 (floor_pow hx.le hF n).1 (v := x * Real.log (F ρ) + ε)
    (by rwa [add_sub_cancel_left])
  refine le_of_mul_le_mul_right (h1.trans (h2.trans (le_of_eq ?_))) (pow_pos hρ0 (n + 1))
  rw [pow_succ, pow_eq_exp_log hρ0 n, ← mul_assoc, ← Real.exp_add, mul_comm]
  congr 2
  rw [rate]
  ring

/-- Splitting the generating function at `r` into short, relevant and long perimeters. -/
lemma Growth.window (h : Growth N A F) {r₂ r ρ : ℝ} (h2 : r₂ ∈ A) (hr : r ∈ A) (hρ : ρ ∈ A)
    (h2r : r₂ < r) (hrρ : r < ρ) :
    ∃ c > 0, ∃ C₂ ≥ 0, ∃ C₃ ≥ 0, ∀ n m j : ℕ, 1 ≤ j → m ≤ n →
      c * F r ^ j ≤ C₂ * ((n : ℝ) + 2) ^ 2 * (F r₂ ^ j * (r / r₂) ^ m) +
        C₃ * ((n : ℝ) + 2) ^ 2 * (F ρ ^ j * (r / ρ) ^ n) + (n + 1) * (N n j * r ^ m) := by
  obtain ⟨c, hc, hlow⟩ := h.lower r hr
  obtain ⟨C₂, hC20, hC₂⟩ := h.upper r₂ h2
  obtain ⟨C₃, hC30, hC₃⟩ := h.upper ρ hρ
  obtain ⟨h20, _⟩ := h.pos r₂ h2
  obtain ⟨hr0, hr1⟩ := h.pos r hr
  obtain ⟨hρ0, _⟩ := h.pos ρ hρ
  have hF2 := h.Fpos r₂ h2
  have hFρ := h.Fpos ρ hρ
  set θ := r / ρ with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := (div_lt_one hρ0).2 hrρ
  have hsum : Summable fun i : ℕ => ((i : ℝ) + 1) * θ ^ i := by
    have h3 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (r := θ) (by rwa [Real.norm_of_nonneg hθ0.le])
    refine (h3.add (summable_geometric_of_lt_one hθ0.le hθ1)).congr fun i => ?_
    ring
  set K := ∑' i : ℕ, ((i : ℝ) + 1) * θ ^ i with hK
  have hK0 : 0 ≤ K := tsum_nonneg fun i => by positivity
  -- termwise bound through the point `ρ`
  have hlong : ∀ i j : ℕ, N i j * r ^ (i + 1) ≤ C₃ * F ρ ^ j * (((i : ℝ) + 1) * θ ^ (i + 1)) := by
    intro i j
    have h3 : r ^ (i + 1) = ρ ^ (i + 1) * θ ^ (i + 1) := by
      rw [← mul_pow, hθ, mul_div_cancel₀ _ hρ0.ne']
    calc N i j * r ^ (i + 1) = (N i j * ρ ^ (i + 1)) * θ ^ (i + 1) := by rw [h3]; ring
      _ ≤ (C₃ * (i + 1) * F ρ ^ j) * θ ^ (i + 1) :=
          mul_le_mul_of_nonneg_right (hC₃ i j) (by positivity)
      _ = _ := by ring
  refine ⟨c, hc, C₂, hC20, C₃ * K, by positivity, fun n m j hj hmn => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hS : Summable fun i => N i j * r ^ (i + 1) := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (h.nonneg i j) (by positivity))
      (fun i => (hlong i j).trans ?_) (hsum.mul_left (C₃ * F ρ ^ j))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hθ0.le hθ1.le (Nat.le_succ i)) (by positivity)) (by positivity)
  have h5 := hlow j hS
  rw [← hS.sum_add_tsum_nat_add (n + 1)] at h5
  have hshort : ∑ i ∈ range (n + 1), N i j * r ^ (i + 1) ≤
      C₂ * ((n : ℝ) + 2) ^ 2 * (F r₂ ^ j * (r / r₂) ^ m) + (n + 1) * (N n j * r ^ m) := by
    have h6 : ∀ i ∈ range (n + 1), N i j * r ^ (i + 1) ≤
        C₂ * ((n : ℝ) + 1) * (F r₂ ^ j * (r / r₂) ^ m) + N n j * r ^ m := by
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hin' : (i : ℝ) ≤ n := by exact_mod_cast hin
      rcases Nat.lt_or_ge i m with him | him
      · have h7 : r ^ (i + 1) = r₂ ^ (i + 1) * (r / r₂) ^ (i + 1) := by
          rw [← mul_pow, mul_div_cancel₀ _ h20.ne']
        refine le_add_of_le_of_nonneg ?_ (mul_nonneg (h.nonneg n j) (pow_nonneg hr0.le m))
        calc N i j * r ^ (i + 1) = (N i j * r₂ ^ (i + 1)) * (r / r₂) ^ (i + 1) := by rw [h7]; ring
          _ ≤ (C₂ * (n + 1) * F r₂ ^ j) * (r / r₂) ^ m := by
              refine mul_le_mul ((hC₂ i j).trans ?_)
                (pow_le_pow_right₀ ((one_le_div h20).2 h2r.le) him) (by positivity)
                (by positivity)
              gcongr
          _ = _ := by ring
      · refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul ?_ ?_ (by positivity)
          (h.nonneg n j))
        · exact monotone_nat_of_le_succ (f := fun n => N n j) (fun n => h.mono n j hj) hin
        · exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    refine (Finset.sum_le_sum h6).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add]
    push_cast
    refine add_le_add ?_ le_rfl
    have h10 : ((n : ℝ) + 1) * (n + 1) ≤ (n + 2) ^ 2 := by linarith
    calc _ = (((n : ℝ) + 1) * (n + 1)) * (C₂ * (F r₂ ^ j * (r / r₂) ^ m)) := by ring
      _ ≤ (n + 2) ^ 2 * (C₂ * (F r₂ ^ j * (r / r₂) ^ m)) := by gcongr
      _ = _ := by ring
  have htail : ∑' i, N (i + (n + 1)) j * r ^ (i + (n + 1) + 1) ≤
      C₃ * K * ((n : ℝ) + 2) ^ 2 * (F ρ ^ j * θ ^ n) := by
    have h6 : ∀ i : ℕ, N (i + (n + 1)) j * r ^ (i + (n + 1) + 1) ≤
        (C₃ * F ρ ^ j * ((n + 2) * θ ^ n)) * (((i : ℝ) + 1) * θ ^ i) := by
      intro i
      refine (hlong (i + (n + 1)) j).trans ?_
      have h7 : θ ^ (i + (n + 1) + 1) ≤ θ ^ n * θ ^ i := by
        rw [← pow_add]
        exact pow_le_pow_of_le_one hθ0.le hθ1.le (by omega)
      have h8 : ((i + (n + 1) : ℕ) : ℝ) + 1 ≤ (n + 2) * (i + 1) := by
        push_cast
        have : (0 : ℝ) ≤ (n + 1) * i := by positivity
        linarith
      calc C₃ * F ρ ^ j * ((((i + (n + 1) : ℕ) : ℝ) + 1) * θ ^ (i + (n + 1) + 1))
          ≤ C₃ * F ρ ^ j * (((n + 2) * (i + 1)) * (θ ^ n * θ ^ i)) := by gcongr
        _ = _ := by ring
    have h9 := ((summable_nat_add_iff (n + 1)).2 hS).tsum_le_tsum h6 (hsum.mul_left _)
    rw [tsum_mul_left] at h9
    refine h9.trans ?_
    have h10 : (n : ℝ) + 2 ≤ (n + 2) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
    calc C₃ * F ρ ^ j * ((n + 2) * θ ^ n) * K = (n + 2) * (C₃ * K * (F ρ ^ j * θ ^ n)) := by ring
      _ ≤ (n + 2) ^ 2 * (C₃ * K * (F ρ ^ j * θ ^ n)) := by gcongr
      _ = _ := by ring
  linarith

/-- Two points just below the minimiser at which the rate function is almost stationary. -/
lemma Growth.exists_params (h : Growth N A F) {x ρ D ε : ℝ} (hρ : ρ ∈ A) (hA : A ∈ 𝓝 ρ)
    (hmin : ∀ r ∈ A, r ≠ ρ → rate F x ρ < rate F x r)
    (hd : HasDerivAt (fun r => Real.log (F r)) D ρ) (hε : 0 < ε) :
    ∃ δ r₂ r, 0 < δ ∧ δ ≤ 1 ∧ r₂ ∈ A ∧ r ∈ A ∧ r₂ < r ∧ r < ρ ∧ δ * (-Real.log r) ≤ ε / 2 ∧
      rate F x r₂ - rate F x r < δ * (Real.log r - Real.log r₂) := by
  obtain ⟨hρ0, hρ1⟩ := h.pos ρ hρ
  have hΛ : 0 < -Real.log (ρ / 2) := by
    have := Real.log_neg (half_pos hρ0) (by linarith)
    linarith
  set Λ := -Real.log (ρ / 2) with hΛdef
  set δ := min 1 (ε / (2 * Λ)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hder : HasDerivAt (rate F x) (-ρ⁻¹ + x * D) ρ :=
    (Real.hasDerivAt_log hρ0.ne').neg.add (hd.const_mul x)
  have hloc : IsLocalMin (rate F x) ρ := by
    filter_upwards [hA] with r hr
    rcases eq_or_ne r ρ with he | he
    · rw [he]
    · exact (hmin r hr he).le
  rw [hloc.hasDerivAt_eq_zero hder, hasDerivAt_iff_isLittleO] at hder
  have hc : 0 < δ / (4 * ρ) := by positivity
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (hder.def hc)
  set τ := min (η / 2) (ρ / 4) with hτ
  have hτ0 : 0 < τ := lt_min (by positivity) (by positivity)
  have hτ1 : τ ≤ η / 2 := min_le_left _ _
  have hτ2 : τ ≤ ρ / 4 := min_le_right _ _
  have hr0 : 0 < ρ - τ / 2 := by linarith
  have hr20 : 0 < ρ - τ := by linarith
  have hrA : ρ - τ / 2 ∈ A := h.down ρ hρ _ hr0 (by linarith)
  refine ⟨δ, ρ - τ, ρ - τ / 2, hδ0, min_le_left _ _, h.down ρ hρ _ hr20 (by linarith), hrA,
    by linarith, by linarith, ?_, ?_⟩
  · have h1 : -Real.log (ρ - τ / 2) ≤ Λ := by
      have := Real.log_le_log (half_pos hρ0) (by linarith : ρ / 2 ≤ ρ - τ / 2)
      linarith
    calc δ * (-Real.log (ρ - τ / 2)) ≤ δ * Λ := by gcongr
      _ ≤ ε / (2 * Λ) * Λ := by gcongr; exact min_le_right _ _
      _ = ε / 2 := by field_simp
  · have h1 : rate F x (ρ - τ) - rate F x ρ ≤ δ / (4 * ρ) * τ := by
      have h2 := hball (y := ρ - τ) (by
        rw [Real.dist_eq, show ρ - τ - ρ = -τ by ring, abs_neg, abs_of_pos hτ0]
        linarith)
      rw [smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
        show ρ - τ - ρ = -τ by ring, abs_neg, abs_of_pos hτ0] at h2
      exact (le_abs_self _).trans h2
    have h3 := hmin _ hrA (by linarith)
    have h4 : τ / (2 * ρ) ≤ Real.log (ρ - τ / 2) - Real.log (ρ - τ) := by
      have h5 := Real.log_le_sub_one_of_pos (div_pos hr20 hr0)
      rw [Real.log_div hr20.ne' hr0.ne'] at h5
      have h6 : (ρ - τ) / (ρ - τ / 2) - 1 = -(τ / 2 / (ρ - τ / 2)) := by
        rw [div_sub_one hr0.ne', ← neg_div]
        congr 1
        ring
      have h7 : τ / (2 * ρ) ≤ τ / 2 / (ρ - τ / 2) := by
        rw [div_div]
        gcongr
        linarith
      linarith
    have h8 : δ / (4 * ρ) * τ < δ * (τ / (2 * ρ)) := by
      have : 0 < δ * τ / ρ := by positivity
      calc δ / (4 * ρ) * τ = (δ * τ / ρ) / 4 := by field_simp
        _ < (δ * τ / ρ) / 2 := by linarith
        _ = δ * (τ / (2 * ρ)) := by field_simp
    have h9 := mul_le_mul_of_nonneg_left h4 hδ0.le
    linarith

lemma Growth.eventually_ge (h : Growth N A F) {x ρ D ε : ℝ} (hx : 0 < x) (hρ : ρ ∈ A)
    (hA : A ∈ 𝓝 ρ) (hmin : ∀ r ∈ A, r ≠ ρ → rate F x ρ < rate F x r)
    (hd : HasDerivAt (fun r => Real.log (F r)) D ρ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.exp (n * (rate F x ρ - ε)) ≤ N n ⌊x * n⌋₊ := by
  obtain ⟨δ, r₂, r, hδ0, hδ1, h2, hr, h2r, hrρ, hδr, hstat⟩ := h.exists_params hρ hA hmin hd hε
  obtain ⟨c, hc, C₂, hC₂, C₃, hC₃, hwin⟩ := h.window h2 hr hρ h2r hrρ
  obtain ⟨h20, _⟩ := h.pos r₂ h2
  obtain ⟨hr0, hr1⟩ := h.pos r hr
  obtain ⟨hρ0, _⟩ := h.pos ρ hρ
  have hF2 := h.Fpos r₂ h2
  have hF := h.Fpos r hr
  have hFρ := h.Fpos ρ hρ
  have hlogr : Real.log r < 0 := Real.log_neg hr0 hr1
  have hrate := hmin r hr hrρ.ne
  simp only [rate] at hstat hrate
  set b := c / Real.exp |Real.log (F r)| with hb
  have hb0 : 0 < b := by positivity
  have hη₁ : 0 < x * Real.log (F r) -
      (x * Real.log (F r₂) + (1 - δ) * (Real.log r - Real.log r₂)) := by linarith
  have hη₃ : 0 < x * Real.log (F r) -
      (x * Real.log (F ρ) + (Real.log r - Real.log ρ)) := by linarith
  have hjpos : ∀ᶠ n : ℕ in atTop, 1 ≤ ⌊x * n⌋₊ := by
    have h3 : Tendsto (fun n : ℕ => x * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hx
    filter_upwards [h3.eventually_ge_atTop 1] with n hn
    exact Nat.le_floor (by simpa using hn)
  filter_upwards [hjpos, poly_le_exp (C₂ * Real.exp |Real.log (F r₂)| / (b / 4)) hη₁,
    poly_le_exp (C₃ * Real.exp |Real.log (F ρ)| / (b / 4)) hη₃,
    poly_le_exp (1 * Real.exp (-Real.log r) / (b / 2)) (half_pos hε)]
    with n hj hn1 hn3 hn4
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm1 : (⌊(1 - δ) * n⌋₊ : ℝ) ≤ (1 - δ) * n :=
    Nat.floor_le (mul_nonneg (by linarith) hn0)
  have hm2 : (1 - δ) * n < ⌊(1 - δ) * n⌋₊ + 1 := Nat.lt_floor_add_one _
  have hmn : ⌊(1 - δ) * n⌋₊ ≤ n := by
    exact_mod_cast hm1.trans (mul_le_of_le_one_left hn0 (by linarith))
  have hw := hwin n _ _ hj hmn
  have hlow : b * Real.exp (n * (x * Real.log (F r))) ≤ c * F r ^ ⌊x * n⌋₊ := by
    have h3 := (floor_pow hx.le hF n).2
    rw [hb, div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
    calc c * Real.exp (n * (x * Real.log (F r)))
        ≤ c * (Real.exp |Real.log (F r)| * F r ^ ⌊x * n⌋₊) := by gcongr
      _ = _ := by ring
  have hT1 := absorb hC₂ (by positivity : 0 < b / 4)
    (P := F r₂ ^ ⌊x * n⌋₊ * (r / r₂) ^ ⌊(1 - δ) * n⌋₊) (by
      have h3 := (floor_pow hx.le hF2 n).1
      have h4 : (r / r₂) ^ ⌊(1 - δ) * n⌋₊ ≤
          Real.exp (n * ((1 - δ) * (Real.log r - Real.log r₂))) := by
        have h5 : 0 ≤ Real.log r - Real.log r₂ := sub_nonneg.2 (Real.log_le_log h20 h2r.le)
        rw [pow_eq_exp_log (div_pos hr0 h20), Real.exp_le_exp, Real.log_div hr0.ne' h20.ne']
        calc _ ≤ (1 - δ) * n * (Real.log r - Real.log r₂) := by gcongr
          _ = _ := by ring
      rw [mul_add, Real.exp_add, ← mul_assoc]
      exact mul_le_mul h3 h4 (by positivity) (by positivity)) hn1
  have hT3 := absorb hC₃ (by positivity : 0 < b / 4) (P := F ρ ^ ⌊x * n⌋₊ * (r / ρ) ^ n) (by
      have h3 := (floor_pow hx.le hFρ n).1
      rw [pow_eq_exp_log (div_pos hr0 hρ0), Real.log_div hr0.ne' hρ0.ne', mul_add, Real.exp_add,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)) hn3
  have hmain : b / 2 * Real.exp (n * (x * Real.log (F r))) ≤
      ((n : ℝ) + 1) * r ^ ⌊(1 - δ) * n⌋₊ * N n ⌊x * n⌋₊ := by
    have : ((n : ℝ) + 1) * (N n ⌊x * n⌋₊ * r ^ ⌊(1 - δ) * n⌋₊) =
        ((n : ℝ) + 1) * r ^ ⌊(1 - δ) * n⌋₊ * N n ⌊x * n⌋₊ := by ring
    linarith
  refine le_of_mul_le_mul_left (le_trans ?_ hmain)
    (by positivity : 0 < ((n : ℝ) + 1) * r ^ ⌊(1 - δ) * n⌋₊)
  -- the remaining comparison is again an exponential gap
  have hP : r ^ ⌊(1 - δ) * n⌋₊ * Real.exp (n * (rate F x ρ - ε)) ≤
      Real.exp (-Real.log r) * Real.exp (n * (x * Real.log (F r) - ε / 2)) := by
    rw [pow_eq_exp_log hr0, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, rate]
    have h3 : ((1 - δ) * n - 1 - ⌊(1 - δ) * n⌋₊) * (-Real.log r) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have h4 := mul_le_mul_of_nonneg_left hrate.le hn0
    have h5 := mul_le_mul_of_nonneg_left hδr hn0
    linarith
  have h6 := absorb zero_le_one (half_pos hb0) hP (v := x * Real.log (F r)) (by
    rwa [show x * Real.log (F r) - (x * Real.log (F r) - ε / 2) = ε / 2 by ring])
  refine le_trans ?_ h6
  rw [one_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (succ_le_sq n) (by positivity)

/-- If `rate F x` has a strict global minimum at `ρ`, then the counts along `j = ⌊x n⌋` grow at the
exponential rate `rate F x ρ`. -/
lemma Growth.tendsto_log (h : Growth N A F) {x ρ D : ℝ} (hx : 0 < x) (hρ : ρ ∈ A) (hA : A ∈ 𝓝 ρ)
    (hmin : ∀ r ∈ A, r ≠ ρ → rate F x ρ < rate F x r)
    (hd : HasDerivAt (fun r => Real.log (F r)) D ρ) :
    Tendsto (fun n : ℕ => Real.log (N n ⌊x * n⌋₊) / n) atTop (𝓝 (rate F x ρ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.eventually_ge hx hρ hA hmin hd (half_pos hε),
    h.eventually_le hx hρ (half_pos hε), eventually_gt_atTop 0] with n h1 h2 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN := (Real.exp_pos _).trans_le h1
  have h3 := (Real.le_log_iff_exp_le hN).2 h1
  have h4 := (Real.log_le_iff_le_exp hN).2 h2
  rw [mul_comm (n : ℝ), ← le_div_iff₀ hn'] at h3
  rw [mul_comm (n : ℝ), ← div_le_iff₀ hn'] at h4
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma eventually_lt_of_tendsto_log {u v : ℕ → ℕ} {a b : ℝ}
    (hu : Tendsto (fun n : ℕ => Real.log (u n) / n) atTop (𝓝 a))
    (hv : Tendsto (fun n : ℕ => Real.log (v n) / n) atTop (𝓝 b)) (hab : a < b) :
    ∀ᶠ n in atTop, u n < v n := by
  filter_upwards [hu.eventually_lt hv hab, eventually_gt_atTop 0] with n h1 hn
  by_contra h2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine absurd ((div_lt_div_iff_of_pos_right hn').1 h1) (not_lt.2 ?_)
  rcases Nat.eq_zero_or_pos (v n) with h3 | h3
  · rw [h3, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h3) (by exact_mod_cast not_lt.1 h2)

end Growth

/-! ## The rate functions -/

section Analysis

/-- What the analysis needs about `G`, with `P r = r G'(r)`. -/
structure Profile (G P : ℝ → ℝ) : Prop where
  G_zero : G 0 = 0
  P_zero : P 0 = 0
  G_cont : ContinuousOn G (Set.Ico 0 1)
  P_cont : ContinuousOn P (Set.Ico 0 1)
  P_mono : MonotoneOn P (Set.Ico 0 1)
  G_le : ∀ r ∈ Set.Ico (0 : ℝ) 1, G r ≤ P r
  deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (P r / r) r
  top : ∃ q ∈ Set.Ioo (0 : ℝ) 1, 1 ≤ G q

/-- The mean `r F'(r) / F(r)` of the block size at the weight `r`. -/
noncomputable def mean (s α : ℕ) (G P : ℝ → ℝ) (r : ℝ) : ℝ :=
  s + α * (r / (1 - r)) + P r / (1 - G r)

variable {G P : ℝ → ℝ} {s α : ℕ}

lemma Profile.P_nonneg (h : Profile G P) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) : 0 ≤ P r := by
  rw [← h.P_zero]
  exact h.P_mono ⟨le_rfl, one_pos⟩ hr hr.1

lemma Profile.G_mono (h : Profile G P) : MonotoneOn G (Set.Ico 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) h.G_cont ?_ ?_
  · rw [interior_Ico]
    exact fun r hr => (h.deriv r hr).differentiableAt.differentiableWithinAt
  · rw [interior_Ico]
    intro r hr
    rw [(h.deriv r hr).deriv]
    exact div_nonneg (h.P_nonneg ⟨hr.1.le, hr.2⟩) hr.1.le

lemma Profile.dom_down (h : Profile G P) {r t : ℝ} (hr : r ∈ dom G) (ht : 0 < t) (htr : t ≤ r) :
    t ∈ dom G :=
  ⟨ht, htr.trans_lt hr.2.1, (h.G_mono ⟨ht.le, htr.trans_lt hr.2.1⟩ ⟨hr.1.le, hr.2.1⟩ htr).trans_lt
    hr.2.2⟩

lemma Profile.dom_mem_nhds (h : Profile G P) {r : ℝ} (hr : r ∈ dom G) : dom G ∈ 𝓝 r := by
  filter_upwards [lt_mem_nhds hr.1, gt_mem_nhds hr.2.1,
    (h.deriv r ⟨hr.1, hr.2.1⟩).continuousAt.eventually_lt_const hr.2.2] with t h1 h2 h3
  exact ⟨h1, h2, h3⟩

lemma log_blockGF {r : ℝ} (hr : r ∈ dom G) :
    Real.log (blockGF s α G r) = s * Real.log r - α * Real.log (1 - r) - Real.log (1 - G r) := by
  obtain ⟨h1, h2, h3⟩ := hr
  have h4 : 0 < 1 - r := by linarith
  have h5 : 0 < 1 - G r := by linarith
  rw [blockGF, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_pow, Real.log_pow]
  ring

lemma Profile.hasDerivAt_log (h : Profile G P) {r : ℝ} (hr : r ∈ dom G) :
    HasDerivAt (fun r => Real.log (blockGF s α G r)) (mean s α G P r / r) r := by
  obtain ⟨h1, h2, h3⟩ := hr
  have h4 : 1 - r ≠ 0 := by linarith
  have h5 : 1 - G r ≠ 0 := by linarith
  have h6 := ((Real.hasDerivAt_log h1.ne').const_mul (s : ℝ)).sub
    ((((hasDerivAt_id r).const_sub 1).log h4).const_mul (α : ℝ))
  have h7 := h6.sub (((h.deriv r ⟨h1, h2⟩).const_sub 1).log h5)
  refine (h7.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [h.dom_mem_nhds ⟨h1, h2, h3⟩] with t ht
    exact log_blockGF ht
  · have h8 : r ≠ 0 := h1.ne'
    simp only [id, mean]
    field_simp
    ring

lemma Profile.mean_lt (h : Profile G P) (hα : 1 ≤ α) {r t : ℝ} (hr : 0 ≤ r) (hrt : r < t)
    (ht : t < 1) (hGt : G t < 1) : mean s α G P r < mean s α G P t := by
  have hα' : (1 : ℝ) ≤ α := by exact_mod_cast hα
  have hrI : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr, hrt.trans ht⟩
  have htI : t ∈ Set.Ico (0 : ℝ) 1 := ⟨hr.trans hrt.le, ht⟩
  have h1 : r / (1 - r) < t / (1 - t) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  have h2 : P r / (1 - G r) ≤ P t / (1 - G t) :=
    div_le_div₀ (h.P_nonneg htI) (h.P_mono hrI htI hrt.le) (by linarith)
      (by linarith [h.G_mono hrI htI hrt.le])
  have h3 : (α : ℝ) * (r / (1 - r)) < α * (t / (1 - t)) :=
    mul_lt_mul_of_pos_left h1 (by linarith)
  unfold mean
  linarith

lemma Profile.mean_pos (h : Profile G P) (hs : 1 ≤ s) {r : ℝ} (hr : r ∈ dom G) :
    0 < mean s α G P r := by
  obtain ⟨h1, h2, h3⟩ := hr
  have h4 : 0 < 1 - r := by linarith
  have h5 : 0 < 1 - G r := by linarith
  have h6 := h.P_nonneg ⟨h1.le, h2⟩
  have h7 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  unfold mean
  positivity

/-- Every value above `s` is the mean at some point of the domain. -/
lemma Profile.exists_mean (h : Profile G P) {y : ℝ} (hy : (s : ℝ) < y) :
    ∃ ρ ∈ dom G, mean s α G P ρ = y := by
  have hy0 : 0 < y := (Nat.cast_nonneg s).trans_lt hy
  obtain ⟨q, hq, hGq⟩ := h.top
  have ht0 : 0 < y / (1 + y) := by positivity
  have ht1 : y / (1 + y) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  obtain ⟨r₁, hr₁, hGr₁⟩ := intermediate_value_Icc hq.1.le
    (h.G_cont.mono fun u hu => ⟨hu.1, hu.2.trans_lt hq.2⟩)
    (show y / (1 + y) ∈ Set.Icc (G 0) (G q) by
      rw [h.G_zero]
      exact ⟨ht0.le, ht1.le.trans hGq⟩)
  have hr₁I : r₁ ∈ Set.Ico (0 : ℝ) 1 := ⟨hr₁.1, hr₁.2.trans_lt hq.2⟩
  have hsub : ∀ u ∈ Set.Icc 0 r₁, u ∈ Set.Ico (0 : ℝ) 1 ∧ G u < 1 := by
    intro u hu
    have hu' : u ∈ Set.Ico (0 : ℝ) 1 := ⟨hu.1, hu.2.trans_lt hr₁I.2⟩
    exact ⟨hu', (h.G_mono hu' hr₁I hu.2).trans_lt (hGr₁ ▸ ht1)⟩
  have hcont : ContinuousOn (mean s α G P) (Set.Icc 0 r₁) := by
    unfold mean
    exact ContinuousOn.add (ContinuousOn.add continuousOn_const (ContinuousOn.mul
      continuousOn_const (ContinuousOn.div continuousOn_id
        (continuousOn_const.sub continuousOn_id) fun u hu => (sub_pos.2 (hsub u hu).1.2).ne')))
      (ContinuousOn.div (h.P_cont.mono fun u hu => (hsub u hu).1)
        (continuousOn_const.sub (h.G_cont.mono fun u hu => (hsub u hu).1))
        fun u hu => (sub_pos.2 (hsub u hu).2).ne')
  have h0 : mean s α G P 0 = s := by simp [mean, h.P_zero]
  have h1 : y ≤ mean s α G P r₁ := by
    have h2 : y ≤ P r₁ / (1 - G r₁) := by
      rw [le_div_iff₀ (by rw [hGr₁]; linarith)]
      refine le_trans (le_of_eq ?_) (h.G_le r₁ hr₁I)
      rw [hGr₁]
      field_simp
      ring
    have h4 : 0 ≤ (α : ℝ) * (r₁ / (1 - r₁)) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg hr₁I.1 (by linarith [hr₁I.2]))
    have h5 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    unfold mean
    linarith
  obtain ⟨ρ, hρ, hmρ⟩ := intermediate_value_Icc hr₁.1 hcont
    (show y ∈ Set.Icc (mean s α G P 0) (mean s α G P r₁) from ⟨h0 ▸ hy.le, h1⟩)
  have hρ0 : 0 < ρ := by
    refine lt_of_le_of_ne hρ.1 fun he => ?_
    rw [← he, h0] at hmρ
    linarith
  exact ⟨ρ, ⟨hρ0, (hsub ρ hρ).1.2, (hsub ρ hρ).2⟩, hmρ⟩

lemma Profile.hasDerivAt_rate (h : Profile G P) (x : ℝ) {r : ℝ} (hr : r ∈ dom G) :
    HasDerivAt (rate (blockGF s α G) x) ((x * mean s α G P r - 1) / r) r := by
  refine ((Real.hasDerivAt_log hr.1.ne').neg.add
    ((h.hasDerivAt_log hr).const_mul x)).congr_deriv ?_
  have := hr.1.ne'
  field_simp
  ring

/-- The point with mean `1 / x` is the strict global minimiser of the rate function. -/
lemma Profile.rate_lt (h : Profile G P) (hα : 1 ≤ α) {x ρ r : ℝ} (hx : 0 < x) (hρ : ρ ∈ dom G)
    (hm : mean s α G P ρ = 1 / x) (hr : r ∈ dom G) (hne : r ≠ ρ) :
    rate (blockGF s α G) x ρ < rate (blockGF s α G) x r := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hsub : ∀ u ∈ Set.Icc r ρ, u ∈ dom G := fun u hu =>
      h.dom_down hρ (hr.1.trans_le hu.1) hu.2
    refine strictAntiOn_of_deriv_neg (convex_Icc r ρ) (fun u hu =>
      (h.hasDerivAt_rate x (hsub u hu)).continuousAt.continuousWithinAt) (fun u hu => ?_)
      (Set.left_mem_Icc.2 hlt.le) (Set.right_mem_Icc.2 hlt.le) hlt
    rw [interior_Icc] at hu
    have hu' := hsub u ⟨hu.1.le, hu.2.le⟩
    rw [(h.hasDerivAt_rate (s := s) (α := α) x hu').deriv]
    have h1 : mean s α G P u < 1 / x := hm ▸ h.mean_lt hα hu'.1.le hu.2 hρ.2.1 hρ.2.2
    rw [lt_div_iff₀ hx] at h1
    exact div_neg_of_neg_of_pos (by linarith) hu'.1
  · have hsub : ∀ u ∈ Set.Icc ρ r, u ∈ dom G := fun u hu =>
      h.dom_down hr (hρ.1.trans_le hu.1) hu.2
    refine strictMonoOn_of_deriv_pos (convex_Icc ρ r) (fun u hu =>
      (h.hasDerivAt_rate x (hsub u hu)).continuousAt.continuousWithinAt) (fun u hu => ?_)
      (Set.left_mem_Icc.2 hlt.le) (Set.right_mem_Icc.2 hlt.le) hlt
    rw [interior_Icc] at hu
    have hu' := hsub u ⟨hu.1.le, hu.2.le⟩
    rw [(h.hasDerivAt_rate (s := s) (α := α) x hu').deriv]
    have h1 : 1 / x < mean s α G P u := hm ▸ h.mean_lt hα hρ.1.le hu.1 hu'.2.1 hu'.2.2
    rw [div_lt_iff₀ hx] at h1
    exact div_pos (by linarith) hu'.1

lemma Profile.log_blockGF_mono (h : Profile G P) (hs : 1 ≤ s) {r t : ℝ} (hr : r ∈ dom G)
    (ht : t ∈ dom G) (hrt : r ≤ t) :
    Real.log (blockGF s α G r) ≤ Real.log (blockGF s α G t) := by
  have hsub : ∀ u ∈ Set.Icc r t, u ∈ dom G := fun u hu => h.dom_down ht (hr.1.trans_le hu.1) hu.2
  refine monotoneOn_of_deriv_nonneg (f := fun r => Real.log (blockGF s α G r)) (convex_Icc r t)
    (fun u hu => (h.hasDerivAt_log (hsub u hu)).continuousAt.continuousWithinAt)
    (fun u hu => (h.hasDerivAt_log (hsub u (interior_subset hu))).differentiableAt
      |>.differentiableWithinAt) (fun u hu => ?_)
    (Set.left_mem_Icc.2 hrt) (Set.right_mem_Icc.2 hrt) hrt
  have hu' := hsub u (interior_subset hu)
  rw [(h.hasDerivAt_log hu').deriv]
  exact (div_pos (h.mean_pos hs hu') hu'.1).le

/-- The growth rate as a function of the density `x`. It is continuous on `(0, 1 / s)`, increases
up to `x₀ = 1 / mean (1 / 2)`, where its value is `log 2`, and decreases afterwards. -/
lemma Profile.exists_rate (h : Profile G P) {N : ℕ → ℕ → ℝ}
    (hN : Growth N (dom G) (blockGF s α G)) (hs : 1 ≤ s) (hα : 1 ≤ α) (hhalf : 1 / 2 ∈ dom G)
    (hF : blockGF s α G (1 / 2) = 1) {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀s : x₀ < 1 / s)
    (hm₀ : mean s α G P (1 / 2) = 1 / x₀) :
    ∃ Φ : ℝ → ℝ,
      (∀ x ∈ Set.Ioo 0 (1 / (s : ℝ)),
        Tendsto (fun n : ℕ => Real.log (N n ⌊x * n⌋₊) / n) atTop (𝓝 (Φ x))) ∧
      ContinuousOn Φ (Set.Ioo 0 (1 / (s : ℝ))) ∧ Φ x₀ = Real.log 2 ∧
      StrictMonoOn Φ (Set.Ioc 0 x₀) ∧ StrictAntiOn Φ (Set.Ico x₀ (1 / (s : ℝ))) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hex : ∀ x : ℝ, ∃ ρ : ℝ, x ∈ Set.Ioo 0 (1 / (s : ℝ)) →
      ρ ∈ dom G ∧ mean s α G P ρ = 1 / x := by
    intro x
    by_cases hx : x ∈ Set.Ioo 0 (1 / (s : ℝ))
    · obtain ⟨ρ, h1, h2⟩ := h.exists_mean (s := s) (α := α) (y := 1 / x)
        ((lt_one_div hs' hx.1).2 hx.2)
      exact ⟨ρ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h1 => absurd h1 hx⟩
  choose ρ hρ using hex
  set F := blockGF s α G with hFdef
  have hmin : ∀ x ∈ Set.Ioo 0 (1 / (s : ℝ)), ∀ r ∈ dom G, r ≠ ρ x →
      rate F x (ρ x) < rate F x r := fun x hx r hr hne =>
    h.rate_lt hα hx.1 (hρ x hx).1 (hρ x hx).2 hr hne
  have hmin' : ∀ x ∈ Set.Ioo 0 (1 / (s : ℝ)), ∀ r ∈ dom G, rate F x (ρ x) ≤ rate F x r := by
    intro x hx r hr
    rcases eq_or_ne r (ρ x) with he | he
    · rw [he]
    · exact (hmin x hx r hr he).le
  have hinj : ∀ x ∈ Set.Ioo 0 (1 / (s : ℝ)), ∀ y ∈ Set.Ioo 0 (1 / (s : ℝ)), x ≠ y →
      ρ x ≠ ρ y := by
    intro x hx y hy hne he
    have h1 := (hρ x hx).2
    rw [he, (hρ y hy).2, one_div, one_div, inv_inj] at h1
    exact hne h1.symm
  -- comparison of the saddle point with `1 / 2`
  have hleft : ∀ x ∈ Set.Ioo 0 (1 / (s : ℝ)), x ≤ x₀ → 1 / 2 ≤ ρ x := by
    intro x hx hle
    by_contra hn
    have h1 := h.mean_lt (s := s) hα (hρ x hx).1.1.le (not_le.1 hn) (by norm_num) hhalf.2.2
    rw [(hρ x hx).2, hm₀] at h1
    exact absurd h1 (not_lt.2 (one_div_le_one_div_of_le hx.1 hle))
  have hright : ∀ x ∈ Set.Ioo 0 (1 / (s : ℝ)), x₀ ≤ x → ρ x ≤ 1 / 2 := by
    intro x hx hle
    by_contra hn
    have h1 := h.mean_lt (s := s) hα (by norm_num) (not_le.1 hn) (hρ x hx).1.2.1 (hρ x hx).1.2.2
    rw [(hρ x hx).2, hm₀] at h1
    exact absurd h1 (not_lt.2 (one_div_le_one_div_of_le hx₀ hle))
  have hlogF : Real.log (F (1 / 2)) = 0 := by rw [hF, Real.log_one]
  have haff : ∀ x y r, rate F y r = rate F x r + (y - x) * Real.log (F r) := by
    intro x y r
    simp only [rate]
    ring
  refine ⟨fun x => rate F x (ρ x), fun x hx => hN.tendsto_log hx.1 (hρ x hx).1
    (h.dom_mem_nhds (hρ x hx).1) (hmin x hx) (h.hasDerivAt_log (hρ x hx).1), ?_, ?_, ?_, ?_⟩
  · -- a minimum of affine functions is concave, hence continuous
    refine ConcaveOn.continuousOn isOpen_Ioo ⟨convex_Ioo _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    have hz := convex_Ioo 0 (1 / (s : ℝ)) hx hy ha hb hab
    have h1 := mul_le_mul_of_nonneg_left (hmin' x hx _ (hρ _ hz).1) ha
    have h2 := mul_le_mul_of_nonneg_left (hmin' y hy _ (hρ _ hz).1) hb
    simp only [smul_eq_mul] at h1 h2 ⊢
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    simp only [rate]
    linear_combination (-Real.log (ρ (a * x + b * y))) * hab
  · have h1 : ρ x₀ = 1 / 2 :=
      le_antisymm (hright x₀ ⟨hx₀, hx₀s⟩ le_rfl) (hleft x₀ ⟨hx₀, hx₀s⟩ le_rfl)
    simp only [rate]
    rw [h1, hlogF, mul_zero, add_zero, one_div, Real.log_inv, neg_neg]
  · intro x hx y hy hxy
    have hx' : x ∈ Set.Ioo 0 (1 / (s : ℝ)) := ⟨hx.1, hx.2.trans_lt hx₀s⟩
    have hy' : y ∈ Set.Ioo 0 (1 / (s : ℝ)) := ⟨hy.1, hy.2.trans_lt hx₀s⟩
    have h1 := hmin x hx' (ρ y) (hρ y hy').1 (hinj y hy' x hx' hxy.ne')
    rw [haff y x (ρ y)] at h1
    have h2 := h.log_blockGF_mono (s := s) (α := α) hs hhalf (hρ y hy').1 (hleft y hy' hy.2)
    rw [← hFdef, hlogF] at h2
    have h3 := mul_nonneg (sub_nonneg.2 hxy.le) h2
    change rate F x (ρ x) < rate F y (ρ y)
    linarith
  · intro x hx y hy hxy
    have hx' : x ∈ Set.Ioo 0 (1 / (s : ℝ)) := ⟨hx₀.trans_le hx.1, hx.2⟩
    have hy' : y ∈ Set.Ioo 0 (1 / (s : ℝ)) := ⟨hx₀.trans_le hy.1, hy.2⟩
    have h1 := hmin y hy' (ρ x) (hρ x hx').1 (hinj x hx' y hy' hxy.ne)
    rw [haff x y (ρ x)] at h1
    have h2 := h.log_blockGF_mono (s := s) (α := α) hs (hρ x hx').1 hhalf (hright x hx' hx.1)
    rw [← hFdef, hlogF] at h2
    have h3 := mul_nonneg (sub_nonneg.2 hxy.le) (neg_nonneg.2 h2)
    change rate F y (ρ y) < rate F x (ρ x)
    linarith

end Analysis

/-! ## The growth rates of `FD` and `FO` -/

section Profiles

variable {k : ℕ}

/-- `r S'(r)`. -/
noncomputable def PD (k : ℕ) (r : ℝ) : ℝ := ∑ i ∈ range k, ((i : ℝ) + 1) * r ^ (i + 1)

/-- `r g'(r)`. -/
noncomputable def PO (k : ℕ) (r : ℝ) : ℝ := GO k r * (1 + ((k : ℝ) - 1) / (1 - r))

lemma profile_D (hk : 3 ≤ k) : Profile (GD k) (PD k) where
  G_zero := by simp [GD]
  P_zero := by simp [PD]
  G_cont := by unfold GD; fun_prop
  P_cont := by unfold PD; fun_prop
  P_mono := by
    intro r hr t _ hrt
    have := hr.1
    unfold PD
    gcongr
  G_le := by
    intro r hr
    have := hr.1
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : (0 : ℝ) ≤ i * r ^ (i + 1) := by positivity
    linarith
  deriv := by
    intro r hr
    have h1 : HasDerivAt (GD k) (∑ i ∈ range k, ((i + 1 : ℕ) : ℝ) * r ^ i) r := by
      unfold GD
      refine HasDerivAt.fun_sum fun i _ => ?_
      simpa using hasDerivAt_pow (i + 1) r
    refine h1.congr_deriv ?_
    rw [PD, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hr.1.ne'
    push_cast
    field_simp
    ring
  top := by
    refine ⟨2 / 3, by norm_num, ?_⟩
    have h1 : ∑ i ∈ range 3, (2 / 3 : ℝ) ^ (i + 1) ≤ GD k (2 / 3) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun i _ _ => by positivity
    refine le_trans ?_ h1
    norm_num [Finset.sum_range_succ]

lemma GD_half (k : ℕ) : GD k (1 / 2) = 1 - (1 / 2) ^ k := by
  unfold GD
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

lemma PD_half (k : ℕ) : PD k (1 / 2) = 2 - ((k : ℝ) + 2) * (1 / 2) ^ k := by
  unfold PD
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma half_mem_dom_D : (1 / 2 : ℝ) ∈ dom (GD k) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [GD_half]
  have : (0 : ℝ) < (1 / 2) ^ k := by positivity
  linarith

lemma blockGF_D_half : blockGF (k + 1) 1 (GD k) (1 / 2) = 1 := by
  rw [blockGF, GD_half, pow_succ]
  have : ((1 : ℝ) / 2) ^ k ≠ 0 := by positivity
  field_simp
  ring

lemma mean_D_half : mean (k + 1) 1 (GD k) (PD k) (1 / 2) = 2 ^ (k + 1) := by
  rw [mean, GD_half, PD_half]
  have h1 : ((1 : ℝ) / 2) ^ k = (2 ^ k)⁻¹ := by rw [one_div, inv_pow]
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [h1, pow_succ]
  push_cast
  field_simp
  ring

lemma GO_mono (k : ℕ) : MonotoneOn (GO k) (Set.Ico 0 1) := by
  intro r hr t ht hrt
  have h1 := hr.1
  have h2 : 0 < 1 - t := by linarith [ht.2]
  have h3 : 0 < 1 - r := by linarith
  unfold GO
  have h4 : 0 ≤ t := hr.1.trans hrt
  gcongr

lemma GO_cont (k : ℕ) : ContinuousOn (GO k) (Set.Ico 0 1) := by
  unfold GO
  exact continuousOn_id.mul ((continuousOn_id.div (continuousOn_const.sub continuousOn_id)
    fun r hr => (sub_pos.2 hr.2).ne').pow _)

lemma profile_O (hk : 3 ≤ k) : Profile (GO k) (PO k) where
  G_zero := by simp [GO]
  P_zero := by simp [PO, GO]
  G_cont := GO_cont k
  P_cont := (GO_cont k).mul (continuousOn_const.add (continuousOn_const.div
    (continuousOn_const.sub continuousOn_id) fun r hr => (sub_pos.2 hr.2).ne'))
  P_mono := by
    intro r hr t ht hrt
    have h1 : 0 ≤ (k : ℝ) - 1 := by
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have h2 : 0 < 1 - t := by linarith [ht.2]
    have h3 : 0 < 1 - r := by linarith
    exact mul_le_mul (GO_mono k hr ht hrt) (by gcongr) (by positivity) (GO_nonneg ht)
  G_le := by
    intro r hr
    have h1 : 0 ≤ (k : ℝ) - 1 := by
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have h2 : 0 < 1 - r := by linarith [hr.2]
    exact le_mul_of_one_le_right (GO_nonneg hr) (le_add_of_nonneg_right (by positivity))
  deriv := by
    intro r hr
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have h1 : 1 - r ≠ 0 := by linarith [hr.2]
    have h2 : r ≠ 0 := hr.1.ne'
    have h3 : HasDerivAt (fun r : ℝ => r / (1 - r)) (1 / (1 - r) ^ 2) r := by
      refine ((hasDerivAt_id r).div ((hasDerivAt_id r).const_sub 1) h1).congr_deriv ?_
      simp only [id]
      field_simp
      ring
    refine ((hasDerivAt_id r).mul (h3.pow (m + 2 - 1))).congr_deriv ?_
    have h4 : m + 2 - 1 = m + 1 := by omega
    simp only [id, PO, GO, h4, Nat.add_sub_cancel, Pi.pow_apply]
    push_cast
    rw [div_pow, div_pow]
    field_simp
    ring
  top := by
    refine ⟨2 / 3, by norm_num, ?_⟩
    have h1 : (2 / 3 : ℝ) / (1 - 2 / 3) = 2 := by norm_num
    have h2 : (2 : ℝ) ^ 2 ≤ 2 ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [GO, h1]
    linarith

lemma GO_half (k : ℕ) : GO k (1 / 2) = 1 / 2 := by
  have h1 : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  rw [GO, h1, one_pow, mul_one]

lemma half_mem_dom_O : (1 / 2 : ℝ) ∈ dom (GO k) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [GO_half]
  norm_num

lemma blockGF_O_half : blockGF (k + 1) k (GO k) (1 / 2) = 1 := by
  rw [blockGF, GO_half, pow_succ]
  have : ((1 : ℝ) / 2) ^ k ≠ 0 := by positivity
  norm_num

lemma mean_O_half : mean (k + 1) k (GO k) (PO k) (1 / 2) = 4 * k := by
  rw [mean, PO, GO_half]
  push_cast
  ring

lemma growth_D (hk : 3 ≤ k) :
    Growth (fun n j => (FD j k n : ℝ)) (dom (GD k)) (blockGF (k + 1) 1 (GD k)) where
  pos r hr := ⟨hr.1, hr.2.1⟩
  down r hr t ht htr := (profile_D hk).dom_down hr ht htr.le
  Fpos r hr := blockGF_pos hr
  nonneg n j := Nat.cast_nonneg _
  mono n j hj := by
    simp only [FD_eq_cnt]
    exact_mod_cast cnt_mono (mark := markD k) (fun i m h => Nat.le_succ_of_le h) hj n
  upper r hr := ⟨1, zero_le_one, fun n j => by
    simp only [FD_eq_cnt]
    exact upper_D (by omega) hr n j⟩
  lower r hr := ⟨r ^ 2, pow_pos hr.1 2, fun j hs => by
    simp only [FD_eq_cnt] at hs ⊢
    exact lower_D (by omega) hr j hs⟩

lemma growth_O (hk : 3 ≤ k) :
    Growth (fun n j => (FO j k n : ℝ)) (dom (GO k)) (blockGF (k + 1) k (GO k)) where
  pos r hr := ⟨hr.1, hr.2.1⟩
  down r hr t ht htr := (profile_O hk).dom_down hr ht htr.le
  Fpos r hr := blockGF_pos hr
  nonneg n j := Nat.cast_nonneg _
  mono n j hj := by
    simp only [FO_eq_cnt]
    exact_mod_cast cnt_mono (mark := markO k) (fun i m h => ⟨h.1, Nat.succ_pos m⟩) hj n
  upper r hr := ⟨(1 + r / (1 - r)) ^ k,
    pow_nonneg (add_nonneg zero_le_one (div_nonneg hr.1.le (sub_nonneg.2 hr.2.1.le))) k,
    fun n j => by
      simp only [FO_eq_cnt]
      exact upper_O (by omega) hr n j⟩
  lower r hr := ⟨r ^ 2, pow_pos hr.1 2, fun j hs => by
    simp only [FO_eq_cnt] at hs ⊢
    exact lower_O (by omega) hr j hs⟩

/-- For every density `x` in `(0, 1 / (k + 1))` the count `FD ⌊x n⌋ k n` has an exponential growth
rate. The rate is continuous in `x`, and its only maximum is `log 2`, at `x = 1 / 2 ^ (k + 1)`. -/
theorem exists_rate_FD (hk : 3 ≤ k) : ∃ Φ : ℝ → ℝ,
    (∀ x ∈ Set.Ioo 0 (1 / ((k : ℝ) + 1)),
      Tendsto (fun n : ℕ => Real.log (FD ⌊x * n⌋₊ k n) / n) atTop (𝓝 (Φ x))) ∧
    ContinuousOn Φ (Set.Ioo 0 (1 / ((k : ℝ) + 1))) ∧ Φ (1 / 2 ^ (k + 1)) = Real.log 2 ∧
    StrictMonoOn Φ (Set.Ioc 0 (1 / 2 ^ (k + 1))) ∧
    StrictAntiOn Φ (Set.Ico (1 / 2 ^ (k + 1)) (1 / ((k : ℝ) + 1))) := by
  have hlt : ((k + 1 : ℕ) : ℝ) < 2 ^ (k + 1) := by exact_mod_cast Nat.lt_two_pow_self
  simpa using (profile_D hk).exists_rate (growth_D hk) (x₀ := 1 / 2 ^ (k + 1)) (by omega) le_rfl
    half_mem_dom_D blockGF_D_half (by positivity) (one_div_lt_one_div_of_lt (by positivity) hlt)
    (by rw [mean_D_half, one_div_one_div])

/-- For every density `x` in `(0, 1 / (k + 1))` the count `FO ⌊x n⌋ k n` has an exponential growth
rate. The rate is continuous in `x`, and its only maximum is `log 2`, at `x = 1 / (4 k)`. -/
theorem exists_rate_FO (hk : 3 ≤ k) : ∃ Φ : ℝ → ℝ,
    (∀ x ∈ Set.Ioo 0 (1 / ((k : ℝ) + 1)),
      Tendsto (fun n : ℕ => Real.log (FO ⌊x * n⌋₊ k n) / n) atTop (𝓝 (Φ x))) ∧
    ContinuousOn Φ (Set.Ioo 0 (1 / ((k : ℝ) + 1))) ∧ Φ (1 / (4 * k)) = Real.log 2 ∧
    StrictMonoOn Φ (Set.Ioc 0 (1 / (4 * k))) ∧
    StrictAntiOn Φ (Set.Ico (1 / (4 * k)) (1 / ((k : ℝ) + 1))) := by
  have hlt : ((k + 1 : ℕ) : ℝ) < 4 * k := by exact_mod_cast (by omega : k + 1 < 4 * k)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  simpa using (profile_O hk).exists_rate (growth_O hk) (x₀ := 1 / (4 * k)) (by omega) (by omega)
    half_mem_dom_O blockGF_O_half (by positivity) (one_div_lt_one_div_of_lt (by positivity) hlt)
    (by rw [mean_O_half, one_div_one_div])

end Profiles

/-! ## The crossover -/

/-- **McCrea's Conjecture 9.2** (arXiv:2609.12005v2). For every `k ≥ 3` there is exactly one
transition density `c` strictly between `1 / 2 ^ (k + 1)` and `1 / (4 k)`: at each fixed density
strictly between `1 / 2 ^ (k + 1)` and `c` the multiplicity statistic eventually has more partitions
of perimeter `n`, and at each fixed density strictly between `c` and `1 / (4 k)` the divisibility
statistic eventually has more. -/
theorem mccrea_single_crossover (k : ℕ) (hk : 3 ≤ k) :
    ∃! c : ℝ, 1 / (2 : ℝ) ^ (k + 1) < c ∧ c < 1 / (4 * (k : ℝ)) ∧
      (∀ x : ℝ, 1 / (2 : ℝ) ^ (k + 1) < x → x < c →
        ∀ᶠ n : ℕ in atTop, FO ⌊x * n⌋₊ k n < FD ⌊x * n⌋₊ k n) ∧
      (∀ x : ℝ, c < x → x < 1 / (4 * (k : ℝ)) →
        ∀ᶠ n : ℕ in atTop, FD ⌊x * n⌋₊ k n < FO ⌊x * n⌋₊ k n) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨Φ, hrateD, hcontD, hD, _, hanti⟩ := exists_rate_FD hk
  obtain ⟨Ψ, hrateO, hcontO, hO, hmono, _⟩ := exists_rate_FO hk
  set a : ℝ := 1 / 2 ^ (k + 1) with ha
  set b : ℝ := 1 / (4 * (k : ℝ)) with hb
  have ha0 : 0 < a := by positivity
  have hbs : b < 1 / ((k : ℝ) + 1) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hab : a < b := by
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have h1 : ∀ m : ℕ, 3 ≤ m → 4 * m < 2 ^ (m + 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [pow_succ]
        omega
    exact_mod_cast h1 k hk
  have hsub : Set.Icc a b ⊆ Set.Ioo 0 (1 / ((k : ℝ) + 1)) := fun x hx =>
    ⟨ha0.trans_le hx.1, hx.2.trans_lt hbs⟩
  -- the difference of the two rates decreases strictly from a positive to a negative value
  have hstrict : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x < y → Φ y - Ψ y < Φ x - Ψ x := by
    intro x hx y hy hxy
    have h1 := hanti ⟨hx.1, (hsub hx).2⟩ ⟨hy.1, (hsub hy).2⟩ hxy
    have h2 := hmono ⟨(hsub hx).1, hx.2⟩ ⟨(hsub hy).1, hy.2⟩ hxy
    linarith
  have hposa : 0 < Φ a - Ψ a := by
    have := hmono ⟨ha0, hab.le⟩ ⟨ha0.trans hab, le_rfl⟩ hab
    linarith
  have hnegb : Φ b - Ψ b < 0 := by
    have := hanti ⟨le_rfl, hab.trans hbs⟩ ⟨hab.le, hbs⟩ hab
    linarith
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hab.le
    ((hcontD.mono hsub).sub (hcontO.mono hsub)) ⟨hnegb.le, hposa.le⟩
  rw [Pi.sub_apply] at hc0
  have hac : a < c := lt_of_le_of_ne hc.1 fun he => by rw [← he] at hc0; linarith
  have hcb : c < b := lt_of_le_of_ne hc.2 fun he => by rw [he] at hc0; linarith
  have hbelow : ∀ x : ℝ, a < x → x < c →
      ∀ᶠ n : ℕ in atTop, FO ⌊x * n⌋₊ k n < FD ⌊x * n⌋₊ k n := by
    intro x hax hxc
    have hx : x ∈ Set.Icc a b := ⟨hax.le, (hxc.trans hcb).le⟩
    have h1 := hstrict x hx c hc hxc
    exact eventually_lt_of_tendsto_log (hrateO x (hsub hx)) (hrateD x (hsub hx)) (by linarith)
  have habove : ∀ x : ℝ, c < x → x < b →
      ∀ᶠ n : ℕ in atTop, FD ⌊x * n⌋₊ k n < FO ⌊x * n⌋₊ k n := by
    intro x hcx hxb
    have hx : x ∈ Set.Icc a b := ⟨(hac.trans hcx).le, hxb.le⟩
    have h1 := hstrict c hc x hx hcx
    exact eventually_lt_of_tendsto_log (hrateD x (hsub hx)) (hrateO x (hsub hx)) (by linarith)
  refine ⟨c, ⟨hac, hcb, hbelow, habove⟩, ?_⟩
  -- two transition densities would give opposite strict inequalities between them
  rintro c' ⟨hac', hcb', hbelow', habove'⟩
  rcases lt_trichotomy c' c with hlt | heq | hlt
  · obtain ⟨n, h1, h2⟩ := ((habove' ((c' + c) / 2) (by linarith) (by linarith)).and
      (hbelow ((c' + c) / 2) (by linarith) (by linarith))).exists
    exact absurd h1 h2.asymm
  · exact heq
  · obtain ⟨n, h1, h2⟩ := ((hbelow' ((c' + c) / 2) (by linarith) (by linarith)).and
      (habove ((c' + c) / 2) (by linarith) (by linarith))).exists
    exact absurd h1 h2.asymm

/-! ## The statement for multiplicity vectors -/

section MultiplicityVectors

/-- Multiplicity vectors: `p i` is the multiplicity of the part `i + 1`. -/
abbrev Multiplicities (n : ℕ) := Fin n → Fin (n+1)

/-- The perimeter of a multiplicity vector. -/
def perimeter {n : ℕ} (p : Multiplicities n) : ℕ :=
  let maxima := (Finset.univ : Finset (Fin n)).filter (fun i => 0 < (p i).val)
  maxima.sup (fun i => i.val+1) + (∑ i, (p i).val) - 1

/-- The count `FD` in terms of multiplicity vectors. -/
def countD (j k n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Multiplicities n)).filter (fun p =>
    (∃ i, 0 < (p i).val) ∧ perimeter p = n ∧
    ((Finset.univ : Finset (Fin n)).filter
      (fun i => 0 < (p i).val ∧ k ≤ (p i).val)).card = j)).card

/-- The count `FO` in terms of multiplicity vectors. -/
def countO (j k n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Multiplicities n)).filter (fun p =>
    (∃ i, 0 < (p i).val) ∧ perimeter p = n ∧
    ((Finset.univ : Finset (Fin n)).filter
      (fun i => 0 < (p i).val ∧ k ∣ (i.val+1))).card = j)).card

/-- The partition described by a multiplicity vector. -/
def toPartition {n : ℕ} (p : Multiplicities n) : Multiset ℕ := ofMult fun i => (p i).val

variable {n : ℕ}

lemma toPartition_injective : Function.Injective (toPartition : Multiplicities n → Multiset ℕ) := by
  intro p q h
  funext i
  exact Fin.ext (congrFun (ofMult_injective h) i)

lemma isPartition_toPartition (p : Multiplicities n) :
    IsPartition (toPartition p) ↔ ∃ i, 0 < (p i).val := by
  constructor
  · rintro ⟨h, _⟩
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h
    obtain ⟨i, hi, _⟩ := (mem_ofMult _ a).1 ha
    exact ⟨i, Nat.pos_of_ne_zero hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨fun h => ?_, fun a ha => (ofMult_bounds _ a ha).1⟩
    have : i.val + 1 ∈ toPartition p := (mem_ofMult _ _).2 ⟨i, hi.ne', rfl⟩
    rw [h] at this
    exact Multiset.notMem_zero _ this

lemma perimeter_toPartition (p : Multiplicities n) :
    partitionPerimeter (toPartition p) = perimeter p := by
  have h1 : (toPartition p).sup =
      ((Finset.univ : Finset (Fin n)).filter fun i => 0 < (p i).val).sup fun i => i.val + 1 := by
    refine le_antisymm (Multiset.sup_le.2 fun a ha => ?_) (Finset.sup_le fun i hi => ?_)
    · obtain ⟨i, hi, rfl⟩ := (mem_ofMult _ a).1 ha
      exact Finset.le_sup (f := fun i : Fin n => i.val + 1)
        (Finset.mem_filter.2 ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hi⟩)
    · exact Multiset.le_sup
        ((mem_ofMult _ _).2 ⟨i, (Finset.mem_filter.1 hi).2.ne', rfl⟩)
  rw [partitionPerimeter, perimeter, h1, toPartition, card_ofMult]

/-- Every partition of perimeter `n` comes from a multiplicity vector. -/
lemma exists_toPartition {s : Multiset ℕ} (hs : IsPartition s) (hn : partitionPerimeter s = n) :
    ∃ p : Multiplicities n, toPartition p = s := by
  have h1 := hs.perimeter_add_one
  have h2 := hs.sup_pos
  have h3 := hs.card_pos
  refine ⟨fun i => ⟨s.count (i.val + 1), ?_⟩, ?_⟩
  · have := Multiset.count_le_card (i.val + 1) s
    omega
  · refine ofMult_toMult fun a ha => ?_
    have := hs.bounds a ha
    omega

/-- A count of partitions of perimeter `n` is the same count of multiplicity vectors. -/
lemma ncard_eq_card_filter (Q : Multiset ℕ → Prop) (R : Multiplicities n → Prop)
    [DecidablePred R] (h : ∀ p, Q (toPartition p) ↔ R p) :
    {s : Multiset ℕ | IsPartition s ∧ partitionPerimeter s = n ∧ Q s}.ncard =
      ((Finset.univ : Finset (Multiplicities n)).filter fun p =>
        (∃ i, 0 < (p i).val) ∧ perimeter p = n ∧ R p).card := by
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ toPartition_injective]
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨p, rfl⟩ := exists_toPartition h1 h2
    exact ⟨p, ⟨(isPartition_toPartition p).1 h1, (perimeter_toPartition p).symm.trans h2,
      (h p).1 h3⟩, rfl⟩
  · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨(isPartition_toPartition p).2 h1, (perimeter_toPartition p).trans h2, (h p).2 h3⟩

theorem FD_eq_countD (j n : ℕ) {k : ℕ} (hk : 1 ≤ k) : FD j k n = countD j k n := by
  refine ncard_eq_card_filter _ _ fun p => ?_
  have h1 := card_marked_ofMult (mark := markD k) (fun i => by simp [markD]; omega)
    fun i => (p i).val
  have h2 : marks (markD k) (fun i => (p i).val) =
      ((Finset.univ : Finset (Fin n)).filter fun i => 0 < (p i).val ∧ k ≤ (p i).val).card := by
    rw [marks, ← Finset.card_filter]
    congr 1
    exact Finset.filter_congr fun i _ => ⟨fun h => ⟨hk.trans h, h⟩, fun h => h.2⟩
  rw [← h2, ← h1]
  rfl

theorem FO_eq_countO (j k n : ℕ) : FO j k n = countO j k n := by
  refine ncard_eq_card_filter _ _ fun p => ?_
  have h1 := card_marked_ofMult (mark := markO k) (fun i => by simp [markO]) fun i => (p i).val
  have h2 : marks (markO k) (fun i => (p i).val) =
      ((Finset.univ : Finset (Fin n)).filter
        fun i => 0 < (p i).val ∧ k ∣ (i.val + 1)).card := by
    rw [marks, ← Finset.card_filter]
    congr 1
    exact Finset.filter_congr fun i _ => and_comm
  rw [← h2, ← h1, marked_O]
  rfl

/-- The statement of `Prove2MeFixedPerimeter.unique_crossover` in `integrations/prove2me`, with the
definitions of `Def_Prove2MeFixedPerimeter` restated above. -/
theorem unique_crossover (k : ℕ) (hk : 3 ≤ k) :
    let a := 1 / (2 : ℝ)^(k+1)
    let b := 1 / (4 * (k : ℝ))
    ∃! c : ℝ, a < c ∧ c < b ∧
      (∀ x : ℝ, a < x → x < c → ∃ N : ℕ, ∀ n ≥ N,
        countO (Nat.floor (x*n)) k n < countD (Nat.floor (x*n)) k n) ∧
      (∀ x : ℝ, c < x → x < b → ∃ N : ℕ, ∀ n ≥ N,
        countD (Nat.floor (x*n)) k n < countO (Nat.floor (x*n)) k n) := by
  have h := mccrea_single_crossover k hk
  simp only [Filter.eventually_atTop, FD_eq_countD _ _ (show 1 ≤ k by omega), FO_eq_countO] at h
  exact h

end MultiplicityVectors

end McCreaSingleCrossover

theorem solution (k : ℕ) (hk : 3 ≤ k) :
    let a := 1 / (2 : ℝ)^(k+1)
    let b := 1 / (4 * (k : ℝ))
    ∃! c : ℝ, a < c ∧ c < b ∧
      (∀ x : ℝ, a < x → x < c → ∃ N : ℕ, ∀ n ≥ N,
        Prove2MeFixedPerimeter.countO (Nat.floor (x*n)) k n <
          Prove2MeFixedPerimeter.countD (Nat.floor (x*n)) k n) ∧
      (∀ x : ℝ, c < x → x < b → ∃ N : ℕ, ∀ n ≥ N,
        Prove2MeFixedPerimeter.countD (Nat.floor (x*n)) k n <
          Prove2MeFixedPerimeter.countO (Nat.floor (x*n)) k n) := by
  exact McCreaSingleCrossover.unique_crossover k hk
