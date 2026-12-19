import Conjectures.NonpowerWordPartsHits

/-! The finite cut and join formula agrees exactly with the infinite
transition on every padded finite partition of total mass one. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

def joinTest (F : RankTest) (s : Parts) (a b : ℝ) :=
  F (orderedParts (partsJoin s a b))

def partsRow (F : RankTest) (s : Parts) (a : ℝ) :=
  cutSum F s a + hit (s.erase a) (joinTest F s a)

def partsKernel (F : RankTest) (s : Parts) := hit s (partsRow F s)

variable {s : Parts} {i : ℕ}

theorem hit_prefix (x : RankSpace) (I : Finset ℕ) (f : ℝ → ℝ) :
    hit (I.val.map x) f = ∑ j ∈ I, x j * f (x j) := by
  rw [hit,Multiset.map_map]
  rfl

theorem partsRow_eq (F : RankTest) (hs : NonnegativeParts s) (hi : i < s.card) :
    partsRow F s (orderedParts s i) =
      ∑ j ∈ range s.card, orderedParts s j * limitMove F (orderedParts s) i j := by
  have h := congrArg (fun t : Parts => t.erase (orderedParts s i)) (ordered_data hs).2.2.2.1
  change s.erase (orderedParts s i) = (prefixParts (orderedParts s) s.card).erase (orderedParts s i) at h
  rw [partsRow,cutSum_rank F hs hi,h,prefix_erase _ hi,hit_prefix,
    ← add_sum_erase _ _ (mem_range.mpr hi)]
  apply congrArg₂ (· + ·)
  · simp [limitMove]
  refine sum_congr rfl (fun j hj => ?_)
  obtain ⟨hne,hj'⟩ := mem_erase.mp hj
  rw [joinTest,ordered_join hs hi (mem_range.mp hj') hne.symm,limitMove,ite_eq_right hne.symm]

theorem partsKernel_eq (F : RankTest) (hs : NonnegativeParts s) (hm : s.sum = 1) :
    partsKernel F s = splitMerge F (orderedParts s) := by
  let x := orderedParts s
  have hz := (ordered_data hs).2.2.1
  have h (n : ℕ) (hn : s.card ≤ n) (f : ℕ → ℝ) :
      (∑ i ∈ range s.card, x i * f i) = ∑ i ∈ range n, x i * f i := by
    refine sum_subset (range_mono hn) fun i _ hi => ?_
    rw [show x i = 0 from hz i (not_lt.mp (mt mem_range.mpr hi)),zero_mul]
  apply tendsto_nhds_unique _ (tendsto_squareTest F (ordered_unit hs hm))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop s.card] with n hn
  have hh : hit s (partsRow F s) = hit (prefixParts x s.card) (partsRow F s) :=
    congrArg (fun t => hit t (partsRow F s)) (ordered_data hs).2.2.2.1
  rw [partsKernel,hh,prefixParts,hit_prefix,squareTest,rankPairMean,← h n hn]
  apply sum_congr rfl
  intro i hi
  change orderedParts s i * partsRow F s (orderedParts s i) = _
  rw [partsRow_eq F hs (mem_range.mp hi)]
  exact congrArg (fun z => orderedParts s i * z) (h n hn _)


end
end FerayNonpower
